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
noncomputable abbrev gPool3p50_pool50Part0000 : BasePool := (.leaf ⟨((6669, -1980, -2508), (1980,
    -1995, 6840), (-2508, -6840, -1269)), 0, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0001 : BasePool := (.leaf ⟨((-1293, 4500, -5724), (5076,
    4725,
    2568), (5220, -3480, -3915)), 0, 2, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0002 : BasePool := (.node gPool3p50_pool50Part0000
    gPool3p50_pool50Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0003 : BasePool := (.leaf ⟨((-765, -4080, -6120), (-6672,
    -2205, 2304), (-3096, 5760, -3453)), 0, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0004 : BasePool := (.leaf ⟨((-5397, -4500, 2304), (5004,
    -4275,
    3372), (-720, 4020, 6165)), 0, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0005 : BasePool := (.node gPool3p50_pool50Part0003
    gPool3p50_pool50Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0006 : BasePool := (.node gPool3p50_pool50Part0002
    gPool3p50_pool50Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0007 : BasePool := (.leaf ⟨((1485, 3780, -6180), (1692,
    -6315, -3456), (-7044, -720, -2133)), 0, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0008 : BasePool := (.leaf ⟨((-4437, -5220, -2784),
    (-4284,
    435, 6012), (-4080, 5220, -3285)), 0, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0009 : BasePool := (.node gPool3p50_pool50Part0007
    gPool3p50_pool50Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0010 : BasePool := (.leaf ⟨((-5931, -1692, 4080),
    (-3708, 5619, -3060), (-2400, -4500, -5355)), 0, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0011 : BasePool := (.leaf ⟨((5517, -3156, -3780),
    (-4020, -6165, -720), (-2844, 2592, -6315)), 0, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0012 : BasePool := (.node gPool3p50_pool50Part0010
    gPool3p50_pool50Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0013 : BasePool := (.node gPool3p50_pool50Part0009
    gPool3p50_pool50Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0014 : BasePool := (.node gPool3p50_pool50Part0006
    gPool3p50_pool50Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0015 : BasePool := (.leaf ⟨((-4437, -2784, -5220), (4080,
    3285, -5220), (4284, -6012, -435)), 0, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0016 : BasePool := (.leaf ⟨((-6477, -3564, -180), (3060,
    -5355, -4080), (1836, -3648, 6165)), 0, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0017 : BasePool := (.node gPool3p50_pool50Part0015
    gPool3p50_pool50Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0018 : BasePool := (.leaf ⟨((-6385, -670, -3670), (-70,
    7295, -1210), (3730, -1010, -6305)), 1, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0019 : BasePool := (.leaf ⟨((5455, 4930, -790), (3130,
    -2465, 6230), (3890, -4930, -3905)), 2, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0020 : BasePool := (.node gPool3p50_pool50Part0018
    gPool3p50_pool50Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0021 : BasePool := (.node gPool3p50_pool50Part0017
    gPool3p50_pool50Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0022 : BasePool := (.leaf ⟨((6305, 2210, -3170), (3590,
    -1105, 6370), (1430, -6970, -2015)), 2, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0023 : BasePool := (.leaf ⟨((-6655, -2290, -2270),
    (-2890,
    6545, 1870), (1430, 2570, -6785)), 2, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0024 : BasePool := (.node gPool3p50_pool50Part0022
    gPool3p50_pool50Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0025 : BasePool := (.leaf ⟨((-1105, -6550, 3250), (5950,
    1105, 4250), (-4250, 3250, 5105)), 2, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0026 : BasePool := (.leaf ⟨((6335, -1670, -3430), (-2030,
    -7105, -290), (-3230, 1190, -6545)), 3, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0027 : BasePool := (.node gPool3p50_pool50Part0025
    gPool3p50_pool50Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0028 : BasePool := (.node gPool3p50_pool50Part0024
    gPool3p50_pool50Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0029 : BasePool := (.node gPool3p50_pool50Part0021
    gPool3p50_pool50Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0030 : BasePool := (.node gPool3p50_pool50Part0014
    gPool3p50_pool50Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0031 : BasePool := (.leaf ⟨((-2781, 5592, -3960), (-408,
    4131, 6120), (6840, 2520,
    -1245)), 0, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0032 : BasePool := (.leaf ⟨((7029, -2028, -1080), (1428,
    6579, -3060), (1800, 2700, 6645)),
    0, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0033 : BasePool := (.node gPool3p50_pool50Part0031
    gPool3p50_pool50Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0034 : BasePool := (.leaf ⟨((-2781, -3960, -5592),
    (-6840,
    1245, 2520), (-408, 6120,
    -4131)), 0, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0035 : BasePool := (.leaf ⟨((3789, 5748, 2700), (-6348,
    3339, 1800), (180, -3240, 6645)),
    0, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0036 : BasePool := (.node gPool3p50_pool50Part0034
    gPool3p50_pool50Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0037 : BasePool := (.node gPool3p50_pool50Part0033
    gPool3p50_pool50Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0038 : BasePool := (.leaf ⟨((-4913, 1666, -5270), (434,
    -6913, -2590), (-5510,
    -2030, 4495)), 1, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0039 : BasePool := (.leaf ⟨((7217, -994, -1270), (-706,
    -7183, 1610), (-1450, -1450,
    -7105)), 1, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0040 : BasePool := (.node gPool3p50_pool50Part0038
    gPool3p50_pool50Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0041 : BasePool := (.leaf ⟨((3487, -5234, -3890), (-2434,
    -5137, 4730), (-6050,
    -950, -4145)), 1, 1, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0042 : BasePool := (.leaf ⟨((5825, 4550, 230), (4522,
    -5729,
    -1190), (-554, 1078,
    -7295)), 1, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0043 : BasePool := (.node gPool3p50_pool50Part0041
    gPool3p50_pool50Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0044 : BasePool := (.node gPool3p50_pool50Part0040
    gPool3p50_pool50Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0045 : BasePool := (.node gPool3p50_pool50Part0037
    gPool3p50_pool50Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0046 : BasePool := (.leaf ⟨((4831, -1442, 5410), (-4690,
    -4945,
    2870), (3058, -5306, -4145)), 1, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0047 : BasePool := (.leaf ⟨((-4913, -5270, 1666), (5510,
    -4495,
    2030), (-434, 2590, 6913)), 1, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0048 : BasePool := (.node gPool3p50_pool50Part0046
    gPool3p50_pool50Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0049 : BasePool := (.leaf ⟨((3073, 3430, -5786), (6250,
    895,
    3850), (2486, -6490, -2527)), 1, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0050 : BasePool := (.leaf ⟨((5825, 230, 4550), (554,
    7295,
    -1078),
    (-4522, 1190, 5729)), 1, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0051 : BasePool := (.node gPool3p50_pool50Part0049
    gPool3p50_pool50Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0052 : BasePool := (.node gPool3p50_pool50Part0048
    gPool3p50_pool50Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0053 : BasePool := (.leaf ⟨((-6815, -2030, -2030), (1666,
    -7055, 1462), (-2338, 890, 6959)), 1, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0054 : BasePool := (.leaf ⟨((4463, -3850, 4466), (3850,
    6145,
    1450), (-4466, 1450, 5713)), 1, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0055 : BasePool := (.node gPool3p50_pool50Part0053
    gPool3p50_pool50Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0056 : BasePool := (.leaf ⟨((2975, 4250, 5270), (-6758,
    1519,
    2590), (406, -5858, 4495)), 1, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0057 : BasePool := (.leaf ⟨((2353, 6946, -950), (754,
    -1247,
    -7250),
    (-6970, 2210, -1105)), 1, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0058 : BasePool := (.node gPool3p50_pool50Part0056
    gPool3p50_pool50Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0059 : BasePool := (.node gPool3p50_pool50Part0055
    gPool3p50_pool50Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0060 : BasePool := (.node gPool3p50_pool50Part0052
    gPool3p50_pool50Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0061 : BasePool := (.node gPool3p50_pool50Part0045
    gPool3p50_pool50Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0062 : BasePool := (.node gPool3p50_pool50Part0030
    gPool3p50_pool50Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0063 : BasePool := (.leaf ⟨((4463,
    4466, -3850), (-4466, 5713, 1450), (3850, 1450, 6145)), 1, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0064 : BasePool := (.leaf ⟨((-6271, -1822,
    3470), (-3890, 2095, -5930), (478, -6854, -2735)), 1, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0065 : BasePool := (.node gPool3p50_pool50Part0063
    gPool3p50_pool50Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0066 : BasePool := (.leaf ⟨((-6463,
    1766, 3130), (166, -6287, 3890), (3590, 3470, 5455)), 2, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0067 : BasePool := (.leaf ⟨((769, 3142,
    6650), (1190, 6545, -3230), (-7258, 1406, 175)), 2, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0068 : BasePool := (.node gPool3p50_pool50Part0066
    gPool3p50_pool50Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0069 : BasePool := (.node gPool3p50_pool50Part0065
    gPool3p50_pool50Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0070 : BasePool := (.leaf ⟨((3425,
    3950, 5230), (-5378, -1679, 4790), (3746, -6022, 2095)), 2, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0071 : BasePool := (.leaf ⟨((1105, -2210,
    -6970), (-7198, 911, -1430), (1286, 6998, -2015)), 2, 1, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0072 : BasePool := (.node gPool3p50_pool50Part0070
    gPool3p50_pool50Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0073 : BasePool := (.leaf ⟨((-5711,
    2290, -4102), (-2002, 4655, 5386), (4250, 5270, -2975)), 2, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0074 : BasePool := (.leaf ⟨((-4913, -5270,
    -1666), (5510, -4495, -2030), (434, -2590, 6913)), 2, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0075 : BasePool := (.node gPool3p50_pool50Part0073
    gPool3p50_pool50Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0076 : BasePool := (.node gPool3p50_pool50Part0072
    gPool3p50_pool50Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0077 : BasePool := (.node gPool3p50_pool50Part0069
    gPool3p50_pool50Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0078 : BasePool := (.leaf ⟨((6991, 2350, -538), (-62,
    1825,
    7166), (2410, -6770, 1745)), 2, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0079 : BasePool := (.leaf ⟨((5551, -3170, -3718), (4718,
    2015, 5326), (-1270, -6370, 3535)), 2, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0080 : BasePool := (.node gPool3p50_pool50Part0078
    gPool3p50_pool50Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0081 : BasePool := (.leaf ⟨((-4193, 5974, 1190), (6026,
    3857, 1870), (890, 2030, -7055)), 2, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0082 : BasePool := (.leaf ⟨((6433, 2806, 2330), (-2506,
    6833, -1310), (-2650, 350, 6895)), 2, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0083 : BasePool := (.node gPool3p50_pool50Part0081
    gPool3p50_pool50Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0084 : BasePool := (.node gPool3p50_pool50Part0080
    gPool3p50_pool50Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0085 : BasePool := (.leaf ⟨((4831, -4690, 3058), (-1442,
    -4945, -5306), (5410, 2870, -4145)), 3, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0086 : BasePool := (.leaf ⟨((-2975, 5270, -4250), (-6374,
    -3745, -182), (-2282, 3590, 6049)), 3, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0087 : BasePool := (.node gPool3p50_pool50Part0085
    gPool3p50_pool50Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0088 : BasePool := (.leaf ⟨((-6463, 3130, 1766), (-3590,
    -5455, -3470), (-166, -3890, 6287)), 3, 2, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0089 : BasePool := (.leaf ⟨((1105, -6970, -2210), (-1286,
    2015, -6998), (7198, 1430, -911)), 3, 2, 9,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0090 : BasePool := (.node gPool3p50_pool50Part0088
    gPool3p50_pool50Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0091 : BasePool := (.node gPool3p50_pool50Part0087
    gPool3p50_pool50Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0092 : BasePool := (.node gPool3p50_pool50Part0084
    gPool3p50_pool50Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0093 : BasePool := (.node gPool3p50_pool50Part0077
    gPool3p50_pool50Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0094 : BasePool := (.leaf ⟨((-6463, 2410, 2666), (-950,
    4145, -6050),
    (-3466, -5630, -3313)), 3, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0095 : BasePool := (.leaf ⟨((-4193, 1190, 5974), (890,
    -7055, 2030), (6026,
    1870, 3857)), 3, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0096 : BasePool := (.node gPool3p50_pool50Part0094
    gPool3p50_pool50Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0097 : BasePool := (.leaf ⟨((5665, -1870, -4370), (-4066,
    1615, -5962), (2462,
    6970, 209)), 3, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0098 : BasePool := (.leaf ⟨((6433, 2330, 2806), (-2650,
    6895, 350), (-2506, -1310,
    6833)), 3, 3, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0099 : BasePool := (.node gPool3p50_pool50Part0097
    gPool3p50_pool50Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0100 : BasePool := (.node gPool3p50_pool50Part0096
    gPool3p50_pool50Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0101 : BasePool := (.leaf ⟨((-5711, -4102, 2290), (-4250,
    2975, -5270),
    (2002, -5386, -4655)), 3, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0102 : BasePool := (.leaf ⟨((-4031, 5858, -2030), (5950,
    2975, -3230),
    (-1742, -3394, -6335)), 3, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0103 : BasePool := (.node gPool3p50_pool50Part0101
    gPool3p50_pool50Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0104 : BasePool := (.leaf ⟨((-4913, -1666, -5270), (-434,
    -6913,
    2590), (-5510, 2030, 4495)), 3, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0105 : BasePool := (.leaf ⟨((-5983, 3694, -2290), (-4306,
    -5567,
    2270), (-590, 3170, 6655)), 3, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0106 : BasePool := (.node gPool3p50_pool50Part0104
    gPool3p50_pool50Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0107 : BasePool := (.node gPool3p50_pool50Part0103
    gPool3p50_pool50Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0108 : BasePool := (.node gPool3p50_pool50Part0100
    gPool3p50_pool50Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0109 : BasePool := (.leaf ⟨((-2575, 6550,
    2270), (-6778, -1871, -2290), (-1454, -2878, 6655)), 3, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0110 : BasePool := (.leaf ⟨((3887, 5434,
    3170), (-5066, 4913, -2210), (-3730, -1010, 6305)), 3, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0111 : BasePool := (.node gPool3p50_pool50Part0109
    gPool3p50_pool50Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0112 : BasePool := (.leaf ⟨((5087,
    3634, 3950), (3634, -6337, 1150), (3950, 1150, -6145)), 3, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0113 : BasePool := (.leaf ⟨((-3233, 4010,
    5306), (-6650, -1855, -2650), (-106, -5930, 4417)), 4, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0114 : BasePool := (.node gPool3p50_pool50Part0112
    gPool3p50_pool50Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0115 : BasePool := (.node gPool3p50_pool50Part0111
    gPool3p50_pool50Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0116 : BasePool := (.leaf ⟨((4801, 782, 5570), (-1090,
    -7055, 1930), (5518, -2074, -4465)), 4, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0117 : BasePool := (.leaf ⟨((-1105, -6550, -3250), (5950,
    1105, -4250), (4250, -3250, 5105)), 1, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0118 : BasePool := (.node gPool3p50_pool50Part0116
    gPool3p50_pool50Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0119 : BasePool := (.leaf ⟨((-3453, 2304, -6120), (-5760,
    2205, 4080), (3096, 6672, 765)), 0, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0120 : BasePool := (.leaf ⟨((-3339, -6348, 1800), (5748,
    -3789, -2700), (3240, 180, 6645)), 0, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0121 : BasePool := (.node gPool3p50_pool50Part0119
    gPool3p50_pool50Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0122 : BasePool := (.node gPool3p50_pool50Part0118
    gPool3p50_pool50Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0123 : BasePool := (.node gPool3p50_pool50Part0115
    gPool3p50_pool50Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0124 : BasePool := (.node gPool3p50_pool50Part0108
    gPool3p50_pool50Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0125 : BasePool := (.node gPool3p50_pool50Part0093
    gPool3p50_pool50Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0126 : BasePool := (.node gPool3p50_pool50Part0062
    gPool3p50_pool50Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0127 : BasePool := (.leaf ⟨((1793, -4970, -5174), (-70,
    -5345, 5110), (-7174,
    -1190, -1343)), 4, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0128 : BasePool := (.leaf ⟨((1793, -5174, -4970), (7174,
    1343, 1190), (70, -5110,
    5345)), 4, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0129 : BasePool := (.node gPool3p50_pool50Part0127
    gPool3p50_pool50Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0130 : BasePool := (.leaf ⟨((799, -7282, 1010), (-7310,
    -895, -670), (782, -926,
    -7295)), 4, 4, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0131 : BasePool := (.leaf ⟨((6315, -3780, 720), (3780,
    5835,
    -2520), (720, 2520, 6915)),
    0, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0132 : BasePool := (.node gPool3p50_pool50Part0130
    gPool3p50_pool50Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0133 : BasePool := (.node gPool3p50_pool50Part0129
    gPool3p50_pool50Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0134 : BasePool := (.leaf ⟨((2975, -5270, 4250), (-2822,
    -5185, -4454), (6154, 170,
    -4097)), 3, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0135 : BasePool := (.leaf ⟨((-5105, 4990, 1930), (4310,
    2255, 5570), (3170, 4970, -4465)),
    1, 0, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0136 : BasePool := (.node gPool3p50_pool50Part0134
    gPool3p50_pool50Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0137 : BasePool := (.leaf ⟨((4437, -5916, 0), (-5700,
    -4275,
    -1980), (1584, 1188, -7125)),
    0, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0138 : BasePool := (.leaf ⟨((3505, -5510, -3470), (-5710,
    -4495, 1370), (-3130, 2030, -6385)), 1, 0,
    8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0139 : BasePool := (.node gPool3p50_pool50Part0137
    gPool3p50_pool50Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0140 : BasePool := (.node gPool3p50_pool50Part0136
    gPool3p50_pool50Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0141 : BasePool := (.node gPool3p50_pool50Part0133
    gPool3p50_pool50Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0142 : BasePool := (.leaf ⟨((-6545, -3010, 1670), (1190,
    -5345, -4970), (3230,
    -4130, 5215)), 4, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0143 : BasePool := (.leaf ⟨((4063, -5950, -1666), (-1666,
    -2975, 6562), (-5950,
    -3230, -2975)), 4, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0144 : BasePool := (.node gPool3p50_pool50Part0142
    gPool3p50_pool50Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0145 : BasePool := (.leaf ⟨((6545, 2890, 1870), (-986,
    5423,
    -4930), (-3298,
    4114, 5185)), 4, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0146 : BasePool := (.leaf ⟨((-3425, 6550, -230), (-5230,
    -2575, 4550), (3950, 2270,
    5825)), 1, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0147 : BasePool := (.node gPool3p50_pool50Part0145
    gPool3p50_pool50Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0148 : BasePool := (.node gPool3p50_pool50Part0144
    gPool3p50_pool50Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0149 : BasePool := (.leaf ⟨((-4895, 2890, 4730), (-3410,
    -6545, 470),
    (4370, -1870, 5665)), 2, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0150 : BasePool := (.leaf ⟨((5185, -4730, 2330), (1870,
    4705, 5390), (-4930,
    -3190, 4495)), 2, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0151 : BasePool := (.node gPool3p50_pool50Part0149
    gPool3p50_pool50Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0152 : BasePool := (.leaf ⟨((-4895, 4730, 2890), (4370,
    5665, -1870),
    (-3410, 470, -6545)), 3, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0153 : BasePool := (.leaf ⟨((-4255, -1610, -5830),
    (-4510,
    -3905, 4370),
    (-4030, 6070, 1265)), 3, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0154 : BasePool := (.node gPool3p50_pool50Part0152
    gPool3p50_pool50Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0155 : BasePool := (.node gPool3p50_pool50Part0151
    gPool3p50_pool50Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0156 : BasePool := (.node gPool3p50_pool50Part0148
    gPool3p50_pool50Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0157 : BasePool := (.node gPool3p50_pool50Part0141
    gPool3p50_pool50Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0158 : BasePool := (.leaf ⟨((5185, 2330,
    -4730), (-4930, 4495, -3190), (1870, 5390, 4705)), 3, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0159 : BasePool := (.leaf ⟨((-6699, 0, -3132),
    (-2160, 5355, 4620), (2268, 5100, -4851)), 0, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0160 : BasePool := (.node gPool3p50_pool50Part0158
    gPool3p50_pool50Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0161 : BasePool := (.leaf ⟨((5235, 180, -5220),
    (-2988, 6165, -2784), (4284, 4080, 4437)), 0, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0162 : BasePool := (.leaf ⟨((-2805, 6120, -3060),
    (-2088, -3915, -5916), (-6516, -1380, 3213)), 0, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0163 : BasePool := (.node gPool3p50_pool50Part0161
    gPool3p50_pool50Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0164 : BasePool := (.node gPool3p50_pool50Part0160
    gPool3p50_pool50Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0165 : BasePool := (.leaf ⟨((4725,
    -2520, -5100), (1512, -5835, 4284), (-5484, -3780, -3213)), 0, 3, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0166 : BasePool := (.leaf ⟨((-2805,
    -3060, 6120), (-6516, 3213, -1380), (-2088, -5916, -3915)), 0, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0167 : BasePool := (.node gPool3p50_pool50Part0165
    gPool3p50_pool50Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0168 : BasePool := (.leaf ⟨((-1265, -4370, 5830), (418,
    -5951, -4370), (7274, -418, 1265)), 1, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0169 : BasePool := (.leaf ⟨((-1265, 5830, -4370), (-7274,
    -1265, 418), (-418, 4370, 5951)), 1, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0170 : BasePool := (.node gPool3p50_pool50Part0168
    gPool3p50_pool50Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0171 : BasePool := (.node gPool3p50_pool50Part0167
    gPool3p50_pool50Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0172 : BasePool := (.node gPool3p50_pool50Part0164
    gPool3p50_pool50Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0173 : BasePool := (.leaf ⟨((2017, 7030, -1094), (-2410,
    1745, 6770), (6694, -1490, 2767)), 1, 2,
    15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0174 : BasePool := (.leaf ⟨((-3775, -3730, 5150), (6334,
    -2735, 2662), (562, 5770, 4591)), 1, 2, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0175 : BasePool := (.node gPool3p50_pool50Part0173
    gPool3p50_pool50Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0176 : BasePool := (.leaf ⟨((-7153, -154, 1870), (154,
    7297,
    1190), (-1870, 1190, -7055)), 2, 1, 4,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0177 : BasePool := (.leaf ⟨((-6545, -470, 3410), (3434,
    -385, 6538), (-238, 7370, 559)), 2, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0178 : BasePool := (.node gPool3p50_pool50Part0176
    gPool3p50_pool50Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0179 : BasePool := (.node gPool3p50_pool50Part0175
    gPool3p50_pool50Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0180 : BasePool := (.leaf ⟨((-7153, 1870, -154), (1870,
    7055, -1190), (-154, -1190, -7297)), 3, 2,
    3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0181 : BasePool := (.leaf ⟨((-6545, 3410, -470), (238,
    -559,
    -7370), (-3434, -6538, 385)), 3, 4, 18,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0182 : BasePool := (.node gPool3p50_pool50Part0180
    gPool3p50_pool50Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0183 : BasePool := (.leaf ⟨((-527, 7286, -1150), (-986,
    1073, 7250), (7310, 670, 895)), 4, 4, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0184 : BasePool := (.leaf ⟨((-1105, -2210, 6970), (170,
    -7055, -2210), (7310, -170, 1105)), 4, 0, 0,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0185 : BasePool := (.node gPool3p50_pool50Part0183
    gPool3p50_pool50Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0186 : BasePool := (.node gPool3p50_pool50Part0182
    gPool3p50_pool50Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0187 : BasePool := (.node gPool3p50_pool50Part0179
    gPool3p50_pool50Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0188 : BasePool := (.node gPool3p50_pool50Part0172
    gPool3p50_pool50Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0189 : BasePool := (.node gPool3p50_pool50Part0157
    gPool3p50_pool50Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0190 : BasePool := (.leaf ⟨((-3285, 1380, 6480), (-5220,
    3915,
    -3480), (-4080, -6120, -765)), 0, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0191 : BasePool := (.leaf ⟨((-2465, -4930, -4930), (5474,
    -4607,
    1870), (-4318, -3026, 5185)), 4, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0192 : BasePool := (.node gPool3p50_pool50Part0190
    gPool3p50_pool50Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0193 : BasePool := (.leaf ⟨((3723, -1260, -6264), (-1836,
    -7155, 348), (-6120, 1380, -3915)), 0, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0194 : BasePool := (.leaf ⟨((-7105, 290, -2030), (-1610,
    3745,
    6170), (1270, 6370, -3535)), 2, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0195 : BasePool := (.node gPool3p50_pool50Part0193
    gPool3p50_pool50Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0196 : BasePool := (.node gPool3p50_pool50Part0192
    gPool3p50_pool50Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0197 : BasePool := (.leaf ⟨((-2255, -1870, 6790),
    (-6970, 1615, -1870), (-1010, -6970, -2255)), 3, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0198 : BasePool := (.leaf ⟨((-2763, -6840, -516),
    (3816, -1995, 6012), (-5700, 1980, 4275)), 0, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0199 : BasePool := (.node gPool3p50_pool50Part0197
    gPool3p50_pool50Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0200 : BasePool := (.leaf ⟨((7125, 0, 1980),
    (-1584, 4437, 5700), (-1188, -5916, 4275)), 0, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0201 : BasePool := (.leaf ⟨((7057, 874, 2030), (-826,
    7343, -290), (-2050, 50, 7105)), 2, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0202 : BasePool := (.node gPool3p50_pool50Part0200
    gPool3p50_pool50Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0203 : BasePool := (.node gPool3p50_pool50Part0199
    gPool3p50_pool50Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0204 : BasePool := (.node gPool3p50_pool50Part0196
    gPool3p50_pool50Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0205 : BasePool := (.leaf ⟨((-1441, -6862,
    2350), (-2350, -1825, -6770), (6862, -2066, -1825)), 2, 4, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0206 : BasePool := (.leaf ⟨((2465, 6670,
    2030), (4046, 385, -6178), (-5678, 3170, -3521)), 3, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0207 : BasePool := (.node gPool3p50_pool50Part0205
    gPool3p50_pool50Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0208 : BasePool := (.leaf ⟨((1615, 4930,
    -5270), (-2686, 5423, 4250), (6698, 986, 2975)), 1, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0209 : BasePool := (.leaf ⟨((-7105, -2030, 290),
    (-1270, 3535, -6370), (1610, -6170, -3745)), 3, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0210 : BasePool := (.node gPool3p50_pool50Part0208
    gPool3p50_pool50Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0211 : BasePool := (.node gPool3p50_pool50Part0207
    gPool3p50_pool50Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0212 : BasePool := (.leaf ⟨((7125,
    1980, 0), (-1188, 4275, -5916), (-1584, 5700, 4437)), 0, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0213 : BasePool := (.leaf ⟨((6699, -3132, 0),
    (3132, 6699, 0), (0, 0, 7395)), 0, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0214 : BasePool := (.node gPool3p50_pool50Part0212
    gPool3p50_pool50Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0215 : BasePool := (.leaf ⟨((4495, -406, 5858), (2030,
    -6815, -2030), (5510, 2842, -4031)), 4, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0216 : BasePool := (.leaf ⟨((-3789, -6348, -180), (-5748,
    3339, 3240), (-2700, 1800, -6645)), 0, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0217 : BasePool := (.node gPool3p50_pool50Part0215
    gPool3p50_pool50Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0218 : BasePool := (.node gPool3p50_pool50Part0214
    gPool3p50_pool50Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0219 : BasePool := (.node gPool3p50_pool50Part0211
    gPool3p50_pool50Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0220 : BasePool := (.node gPool3p50_pool50Part0204
    gPool3p50_pool50Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0221 : BasePool := (.leaf ⟨((-1855, 5930, 4010), (3730,
    -2735, 5770), (6110, 3470, -2305)), 1, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0222 : BasePool := (.leaf ⟨((7055,
    2030, 890), (170, 2465, -6970), (-2210, 6670, 2305)), 1, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0223 : BasePool := (.node gPool3p50_pool50Part0221
    gPool3p50_pool50Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0224 : BasePool := (.leaf ⟨((2975,
    5950, 3230), (-6230, 1025, 3850), (2650, -4270, 5425)), 3, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0225 : BasePool := (.leaf ⟨((6147, 1104,
    -3960), (4080, -765, 6120), (504, -7272, -1245)), 0, 4, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0226 : BasePool := (.node gPool3p50_pool50Part0224
    gPool3p50_pool50Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0227 : BasePool := (.node gPool3p50_pool50Part0223
    gPool3p50_pool50Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0228 : BasePool := (.leaf ⟨((4149, 4668, -3960), (132,
    -4851, -5580), (-6120, 3060, -2805)), 0, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0229 : BasePool := (.leaf ⟨((2805, 6120, -3060), (-6840,
    2421, -1428), (-180, 3372, 6579)), 0, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0230 : BasePool := (.node gPool3p50_pool50Part0228
    gPool3p50_pool50Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0231 : BasePool := (.leaf ⟨((1035, 5964, 4248), (-4020,
    -3123, 5364), (6120, -3060, 2805)), 0, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0232 : BasePool := (.leaf ⟨((-6785, -2270, 1870), (-1430,
    6655, 2890), (-2570, 2290, -6545)), 1, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0233 : BasePool := (.node gPool3p50_pool50Part0231
    gPool3p50_pool50Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0234 : BasePool := (.node gPool3p50_pool50Part0230
    gPool3p50_pool50Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0235 : BasePool := (.node gPool3p50_pool50Part0227
    gPool3p50_pool50Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0236 : BasePool := (.leaf ⟨((5375, 4730, -1850), (2750,
    -4975, -4730), (-4270, 2750, -5375)), 2, 0,
    15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0237 : BasePool := (.leaf ⟨((2975, -5950, -3230), (6230,
    1025, 3850), (-2650, -4270, 5425)), 2, 0, 15,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0238 : BasePool := (.node gPool3p50_pool50Part0236
    gPool3p50_pool50Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0239 : BasePool := (.leaf ⟨((4975, 2750, -4730), (4730,
    -5375, 1850), (-2750, -4270, -5375)), 3, 0,
    5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0240 : BasePool := (.leaf ⟨((-4465, -3170, 4970), (-1930,
    -5105, -4990), (5570, -4310, 2255)), 3, 0, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0241 : BasePool := (.node gPool3p50_pool50Part0239
    gPool3p50_pool50Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0242 : BasePool := (.node gPool3p50_pool50Part0238
    gPool3p50_pool50Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0243 : BasePool := (.leaf ⟨((-4415, -1870, 5630), (170,
    -7055, -2210), (5930, -1190, 4255)),
    4, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0244 : BasePool := (.leaf ⟨((-2205, -5760, 4080), (5760,
    -3939, -2448), (4080, 2448, 5661)), 0, 6,
    4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0245 : BasePool := (.node gPool3p50_pool50Part0243
    gPool3p50_pool50Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0246 : BasePool := (.leaf ⟨((1135, -5570, -4730), (6974,
    2255, -982), (2182, -4310, 5599)), 1, 3,
    15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0247 : BasePool := (.leaf ⟨((3775, 3730, -5150), (1234,
    -6305, -3662), (-6238, 1010, -3841)), 1, 3, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0248 : BasePool := (.node gPool3p50_pool50Part0246
    gPool3p50_pool50Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0249 : BasePool := (.node gPool3p50_pool50Part0245
    gPool3p50_pool50Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0250 : BasePool := (.node gPool3p50_pool50Part0242
    gPool3p50_pool50Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0251 : BasePool := (.node gPool3p50_pool50Part0235
    gPool3p50_pool50Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0252 : BasePool := (.node gPool3p50_pool50Part0220
    gPool3p50_pool50Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0253 : BasePool := (.node gPool3p50_pool50Part0189
    gPool3p50_pool50Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0254 : BasePool := (.node gPool3p50_pool50Part0126
    gPool3p50_pool50Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0255 : BasePool := (.leaf ⟨((6145, 1150, -3950),
    (1150, 6337, 3634), (3950, -3634, 5087)), 1, 6, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0256 : BasePool := (.leaf ⟨((-4319, -5390, 2642), (5858,
    -4495, 406), (1310, 2330, 6895)), 2, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0257 : BasePool := (.node gPool3p50_pool50Part0255
    gPool3p50_pool50Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0258 : BasePool := (.leaf ⟨((-2975, -5950, -3230),
    (4558, -4369, 3850), (-5006, -442, 5425)), 3, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0259 : BasePool := (.leaf ⟨((-6767, 2606, 1450), (-1406,
    383, -7250), (-2630, -6910, 145)), 3, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0260 : BasePool := (.node gPool3p50_pool50Part0258
    gPool3p50_pool50Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0261 : BasePool := (.node gPool3p50_pool50Part0257
    gPool3p50_pool50Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0262 : BasePool := (.leaf ⟨((785, -4730, 5630),
    (6358, 3281, 1870), (-3694, 4642, 4415)), 3, 4, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0263 : BasePool := (.leaf ⟨((-2095, -1310, -6970),
    (-6610, -2273, 2414), (-2570, 6914, -527)), 3, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0264 : BasePool := (.node gPool3p50_pool50Part0262
    gPool3p50_pool50Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0265 : BasePool := (.leaf ⟨((337, 7310, -1066),
    (3250, -1105, -6550), (-6634, -170, -3263)), 4, 3, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0266 : BasePool := (.leaf ⟨((2465, -6554, -2378),
    (-6970, -2255, -1010), (170, 2578, -6929)), 4, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0267 : BasePool := (.node gPool3p50_pool50Part0265
    gPool3p50_pool50Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0268 : BasePool := (.node gPool3p50_pool50Part0264
    gPool3p50_pool50Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0269 : BasePool := (.node gPool3p50_pool50Part0261
    gPool3p50_pool50Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0270 : BasePool := (.leaf ⟨((-5423, -1450, 4814), (4930,
    -145, 5510), (-986, 7250, 1073)), 4, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0271 : BasePool := (.leaf ⟨((-895,
    -6250, 3850), (7250, -145, 1450), (-1150, 3950, 6145)), 2, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0272 : BasePool := (.node gPool3p50_pool50Part0270
    gPool3p50_pool50Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0273 : BasePool := (.leaf ⟨((2805,
    -6120, 3060), (6840, 2421, -1428), (180, 3372, 6579)), 0, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0274 : BasePool := (.leaf ⟨((-1601, 5710,
    4418), (-6082, -3505, 2326), (3890, -3130, 5455)), 2, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0275 : BasePool := (.node gPool3p50_pool50Part0273
    gPool3p50_pool50Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0276 : BasePool := (.node gPool3p50_pool50Part0272
    gPool3p50_pool50Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0277 : BasePool := (.leaf ⟨((1729, -7190, -22), (-4522,
    -1105, 5746), (-5590, -1330, -4655)), 2, 3, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0278 : BasePool := (.leaf ⟨((-4625, 5770, 50), (-5626,
    -4495, -1682), (-1282, -1090, 7201)), 2, 3, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0279 : BasePool := (.node gPool3p50_pool50Part0277
    gPool3p50_pool50Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0280 : BasePool := (.leaf ⟨((3505, 3470, 5510), (-6446,
    2735, 2378), (-922, -5930, 4321)), 4, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0281 : BasePool := (.leaf ⟨((-5185, -1870, 4930), (4730,
    -4705, 3190), (2330, 5390, 4495)), 2, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0282 : BasePool := (.node gPool3p50_pool50Part0280
    gPool3p50_pool50Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0283 : BasePool := (.node gPool3p50_pool50Part0279
    gPool3p50_pool50Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0284 : BasePool := (.node gPool3p50_pool50Part0276
    gPool3p50_pool50Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0285 : BasePool := (.node gPool3p50_pool50Part0269
    gPool3p50_pool50Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0286 : BasePool := (.leaf ⟨((-7395, 0, 0), (0, 6525,
    -3480),
    (0, -3480, -6525)), 0, 0, 18,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0287 : BasePool := (.leaf ⟨((1615, 7174, -782), (6970,
    -1343, 2074), (1870, -1190, -7055)), 1, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0288 : BasePool := (.node gPool3p50_pool50Part0286
    gPool3p50_pool50Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0289 : BasePool := (.leaf ⟨((6525, 3480, 0), (408, -765,
    -7344), (-3456, 6480, -867)), 0, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0290 : BasePool := (.leaf ⟨((-5345, -4970, -1190),
    (-4130,
    5215, -3230), (3010, -1670, -6545)), 1, 0, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0291 : BasePool := (.node gPool3p50_pool50Part0289
    gPool3p50_pool50Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0292 : BasePool := (.node gPool3p50_pool50Part0288
    gPool3p50_pool50Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0293 : BasePool := (.leaf ⟨((-3775, 5150, -3730), (4730,
    -625, -5650), (-4250, -5270, -2975)), 1,
    0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0294 : BasePool := (.leaf ⟨((3905, 6230, 790), (4930,
    -2465,
    -4930), (-3890, 3130, -5455)), 2, 0, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0295 : BasePool := (.node gPool3p50_pool50Part0293
    gPool3p50_pool50Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0296 : BasePool := (.leaf ⟨((-1995, -2520, 6660), (-2520,
    -6219, -3108), (6660, -3108, 819)), 0, 6,
    5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0297 : BasePool := (.leaf ⟨((-1745, 7030, -1490), (-2410,
    -2017, -6694), (-6770, -1094, 2767)), 1, 6, 9,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0298 : BasePool := (.node gPool3p50_pool50Part0296
    gPool3p50_pool50Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0299 : BasePool := (.node gPool3p50_pool50Part0295
    gPool3p50_pool50Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0300 : BasePool := (.node gPool3p50_pool50Part0292
    gPool3p50_pool50Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0301 : BasePool := (.leaf ⟨((-6655, -2878, 1454), (-2290,
    1871, -6778), (2270, -6550,
    -2575)), 1, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0302 : BasePool := (.leaf ⟨((1825, -7166, -62), (6770,
    1745,
    -2410), (2350, 538, 6991)),
    1, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0303 : BasePool := (.node gPool3p50_pool50Part0301
    gPool3p50_pool50Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0304 : BasePool := (.leaf ⟨((-4415, 5930, 170), (-4874,
    -3505, -4318), (-3382, -2690,
    6001)), 4, 3, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0305 : BasePool := (.leaf ⟨((4193, -890, 6026), (-1190,
    7055, 1870), (-5974, -2030, 3857)),
    3, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0306 : BasePool := (.node gPool3p50_pool50Part0304
    gPool3p50_pool50Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0307 : BasePool := (.node gPool3p50_pool50Part0303
    gPool3p50_pool50Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0308 : BasePool := (.leaf ⟨((3915, -3480, 5220), (6120,
    765,
    -4080), (1380, 6480,
    3285)), 0, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0309 : BasePool := (.leaf ⟨((-4607, 3026, -4930), (1870,
    -5185, -4930), (-5474, -4318,
    2465)), 4, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0310 : BasePool := (.node gPool3p50_pool50Part0308
    gPool3p50_pool50Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0311 : BasePool := (.leaf ⟨((2421, -1428, 6840), (3372,
    6579, 180), (-6120, 3060,
    2805)), 0, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0312 : BasePool := (.leaf ⟨((2975, 3230, 5950), (2650,
    5425,
    -4270), (-6230, 3850, 1025)),
    2, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0313 : BasePool := (.node gPool3p50_pool50Part0311
    gPool3p50_pool50Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0314 : BasePool := (.node gPool3p50_pool50Part0310
    gPool3p50_pool50Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0315 : BasePool := (.node gPool3p50_pool50Part0307
    gPool3p50_pool50Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0316 : BasePool := (.node gPool3p50_pool50Part0300
    gPool3p50_pool50Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0317 : BasePool := (.node gPool3p50_pool50Part0285
    gPool3p50_pool50Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0318 : BasePool := (.leaf ⟨((-6785, 1870, -2270), (-2570,
    -6545, 2290), (-1430, 2890, 6655)), 1, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0319 : BasePool := (.leaf ⟨((4495, -5510, 2030), (-5710,
    -3505,
    3130), (-1370, -3470, -6385)), 2, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0320 : BasePool := (.node gPool3p50_pool50Part0318
    gPool3p50_pool50Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0321 : BasePool := (.leaf ⟨((5375, -1850, 4730), (-4270,
    -5375, 2750), (2750, -4730, -4975)), 3, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0322 : BasePool := (.leaf ⟨((2975, -3230, -5950), (-2650,
    5425, -4270), (6230, 3850, 1025)), 3, 0, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0323 : BasePool := (.node gPool3p50_pool50Part0321
    gPool3p50_pool50Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0324 : BasePool := (.node gPool3p50_pool50Part0320
    gPool3p50_pool50Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0325 : BasePool := (.leaf ⟨((-2997, 5796,
    3480), (-5220, 435, -5220), (-4296, -4572, 3915)), 0, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0326 : BasePool := (.leaf ⟨((6645, 2700, -1800),
    (3060, -6579, 1428), (-1080, -2028, -7029)), 0, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0327 : BasePool := (.node gPool3p50_pool50Part0325
    gPool3p50_pool50Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0328 : BasePool := (.leaf ⟨((-1995, 1980,
    6840), (-1980, 6669, -2508), (-6840, -2508, -1269)), 0, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0329 : BasePool := (.leaf ⟨((-3521, 5110,
    -4022), (4922, -895, -5446), (-4250, -5270, -2975)), 1, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0330 : BasePool := (.node gPool3p50_pool50Part0328
    gPool3p50_pool50Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0331 : BasePool := (.node gPool3p50_pool50Part0327
    gPool3p50_pool50Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0332 : BasePool := (.node gPool3p50_pool50Part0324
    gPool3p50_pool50Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0333 : BasePool := (.leaf ⟨((1727, -2686, -6670), (3886,
    -5423, 3190), (-6050, -4250, 145)), 1, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0334 : BasePool := (.leaf ⟨((1135, -4730, -5570), (2182,
    5599, -4310), (6974, -982, 2255)), 1, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0335 : BasePool := (.node gPool3p50_pool50Part0333
    gPool3p50_pool50Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0336 : BasePool := (.leaf ⟨((-6305, 3670, 1210), (1430,
    4367, -5794), (-3590, -4706, -4433)), 1, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0337 : BasePool := (.leaf ⟨((-4415, -5930, 170), (4874,
    -3505, 4318), (-3382, 2690, 6001)), 2, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0338 : BasePool := (.node gPool3p50_pool50Part0336
    gPool3p50_pool50Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0339 : BasePool := (.node gPool3p50_pool50Part0335
    gPool3p50_pool50Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0340 : BasePool := (.leaf ⟨((-6929, -2378, 1010), (170,
    2465, 6970), (-2578, 6554, -2255)), 2, 4,
    9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0341 : BasePool := (.leaf ⟨((-7199, -518, 1610), (-1610,
    4255, -5830), (-518, -6026, -4255)), 2, 4, 12,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0342 : BasePool := (.node gPool3p50_pool50Part0340
    gPool3p50_pool50Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0343 : BasePool := (.leaf ⟨((-895, 1946, 7078), (-3430,
    -6415, 1330), (6490, -3122, 1679)), 2, 5,
    15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0344 : BasePool := (.leaf ⟨((-4097, 5930, -1654), (-170,
    -2095, -7090), (-6154, -3890, 1297)), 4, 3, 17,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0345 : BasePool := (.node gPool3p50_pool50Part0343
    gPool3p50_pool50Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0346 : BasePool := (.node gPool3p50_pool50Part0342
    gPool3p50_pool50Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0347 : BasePool := (.node gPool3p50_pool50Part0339
    gPool3p50_pool50Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0348 : BasePool := (.node gPool3p50_pool50Part0332
    gPool3p50_pool50Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0349 : BasePool := (.leaf ⟨((337, -1066, 7310), (6634,
    3263,
    170), (-3250,
    6550, 1105)), 4, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0350 : BasePool := (.leaf ⟨((-1601, 4418, -5710), (-3890,
    -5455, -3130), (-6082,
    2326, 3505)), 4, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0351 : BasePool := (.node gPool3p50_pool50Part0349
    gPool3p50_pool50Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0352 : BasePool := (.leaf ⟨((-2975, -3394, 5858), (-3230,
    6335, 2030), (-5950,
    -1742, -4031)), 4, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0353 : BasePool := (.leaf ⟨((-1105, -7250, -950), (7310,
    -1073, -314), (170, -986,
    7327)), 4, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0354 : BasePool := (.node gPool3p50_pool50Part0352
    gPool3p50_pool50Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0355 : BasePool := (.node gPool3p50_pool50Part0351
    gPool3p50_pool50Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0356 : BasePool := (.leaf ⟨((2465, -2378, -6554), (-170,
    6929, -2578),
    (6970, 1010, 2255)), 4, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0357 : BasePool := (.leaf ⟨((2805, -3060, 6120), (-3060,
    -6477, -1836), (6120,
    -1836, -3723)), 0, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0358 : BasePool := (.node gPool3p50_pool50Part0356
    gPool3p50_pool50Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0359 : BasePool := (.leaf ⟨((-6645, 1800, -2700), (-1800,
    3075, 6480),
    (2700, 6480, -2325)), 0, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0360 : BasePool := (.leaf ⟨((765, -3816, -6288), (-6120,
    -3837, 1584),
    (-4080, 5040, -3555)), 0, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0361 : BasePool := (.node gPool3p50_pool50Part0359
    gPool3p50_pool50Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0362 : BasePool := (.node gPool3p50_pool50Part0358
    gPool3p50_pool50Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0363 : BasePool := (.node gPool3p50_pool50Part0355
    gPool3p50_pool50Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0364 : BasePool := (.leaf ⟨((-1601, 4418, 5710),
    (-3890, -5455, 3130), (6082, -2326, 3505)), 3, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0365 : BasePool := (.leaf ⟨((-4625, 50, 5770), (-1282,
    7201, -1090), (-5626, -1682, -4495)), 3, 4, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0366 : BasePool := (.node gPool3p50_pool50Part0364
    gPool3p50_pool50Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0367 : BasePool := (.leaf ⟨((3505, 5510, 3470),
    (922, -4321, 5930), (6446, -2378, -2735)), 4, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0368 : BasePool := (.leaf ⟨((4193, 6026, -890), (-5974,
    3857, -2030), (-1190, 1870, 7055)), 2, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0369 : BasePool := (.node gPool3p50_pool50Part0367
    gPool3p50_pool50Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0370 : BasePool := (.node gPool3p50_pool50Part0366
    gPool3p50_pool50Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0371 : BasePool := (.leaf ⟨((1615, -782, 7174),
    (1870, -7055, -1190), (6970, 2074, -1343)), 1, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0372 : BasePool := (.leaf ⟨((-3775, -3730, 5150),
    (-4250, -2975, -5270), (4730, -5650, -625)), 1, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0373 : BasePool := (.node gPool3p50_pool50Part0371
    gPool3p50_pool50Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0374 : BasePool := (.leaf ⟨((3905, 790,
    6230), (-3890, -5455, 3130), (4930, -4930, -2465)), 3, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0375 : BasePool := (.leaf ⟨((-6655, 1454,
    -2878), (2270, -2575, -6550), (-2290, -6778, 1871)), 1, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0376 : BasePool := (.node gPool3p50_pool50Part0374
    gPool3p50_pool50Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0377 : BasePool := (.node gPool3p50_pool50Part0373
    gPool3p50_pool50Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0378 : BasePool := (.node gPool3p50_pool50Part0370
    gPool3p50_pool50Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0379 : BasePool := (.node gPool3p50_pool50Part0363
    gPool3p50_pool50Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0380 : BasePool := (.node gPool3p50_pool50Part0348
    gPool3p50_pool50Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0381 : BasePool := (.node gPool3p50_pool50Part0317
    gPool3p50_pool50Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0382 : BasePool := (.leaf ⟨((-4415, 170, 5930), (3382,
    -6001, 2690), (4874, 4318, 3505)), 4,
    4, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0383 : BasePool := (.leaf ⟨((-5133, 1044, -5220), (5220,
    -435, -5220), (-1044, -7308, -435)), 0, 4,
    16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0384 : BasePool := (.node gPool3p50_pool50Part0382
    gPool3p50_pool50Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0385 : BasePool := (.leaf ⟨((3213, -5100, -4284), (3060,
    5355, -4080), (5916, 0, 4437)), 0, 3, 0,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0386 : BasePool := (.leaf ⟨((-6815, -406, -2842), (-2030,
    -4495, 5510), (-2030, 5858, 4031)), 4, 6, 12,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0387 : BasePool := (.node gPool3p50_pool50Part0385
    gPool3p50_pool50Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0388 : BasePool := (.node gPool3p50_pool50Part0384
    gPool3p50_pool50Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0389 : BasePool := (.leaf ⟨((-3103, 1450, 6554), (-6670,
    145, -3190), (-754, -7250, 1247)),
    3, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0390 : BasePool := (.leaf ⟨((-6545, 2890, -1870), (2890,
    2431, -6358), (-1870, -6358, -3281)), 2,
    6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0391 : BasePool := (.node gPool3p50_pool50Part0389
    gPool3p50_pool50Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0392 : BasePool := (.leaf ⟨((5423, -4250, -2686), (986,
    -2975, 6698), (-4930, -5270, -1615)),
    3, 2, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0393 : BasePool := (.leaf ⟨((-7327, 986, -170), (-170,
    -2465, -6970), (-986, -6902, 2465)), 2, 4,
    0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0394 : BasePool := (.node gPool3p50_pool50Part0392
    gPool3p50_pool50Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0395 : BasePool := (.node gPool3p50_pool50Part0391
    gPool3p50_pool50Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0396 : BasePool := (.node gPool3p50_pool50Part0388
    gPool3p50_pool50Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0397 : BasePool := (.leaf ⟨((545, -2410, -6970), (-7090,
    -2095, 170), (-2030,
    6670, -2465)), 1, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0398 : BasePool := (.leaf ⟨((-2255, 6970, 1010), (1870,
    1615, -6970), (-6790, -1870,
    -2255)), 2, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0399 : BasePool := (.node gPool3p50_pool50Part0397
    gPool3p50_pool50Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0400 : BasePool := (.leaf ⟨((6815, 2870, 70), (-2030,
    4945,
    -5110), (-2030, 4690,
    5345)), 2, 0, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0401 : BasePool := (.leaf ⟨((-2255, 1010, 6970), (-6790,
    -2255, -1870), (1870, -6970,
    1615)), 3, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0402 : BasePool := (.node gPool3p50_pool50Part0400
    gPool3p50_pool50Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0403 : BasePool := (.node gPool3p50_pool50Part0399
    gPool3p50_pool50Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0404 : BasePool := (.leaf ⟨((1745, -1490, -7030), (-5990,
    3695, -2270),
    (3970, 6230, -335)), 3, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0405 : BasePool := (.leaf ⟨((-4705, -4730, 3190), (1870,
    -5185, -4930),
    (5390, -2330, 4495)), 4, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0406 : BasePool := (.node gPool3p50_pool50Part0404
    gPool3p50_pool50Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0407 : BasePool := (.leaf ⟨((-2325, 2700, 6480), (-2700,
    -6645,
    1800), (6480, -1800, 3075)), 0, 0, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0408 : BasePool := (.leaf ⟨((-5665, 470, 4730), (-1870,
    6545, -2890),
    (-4370, -3410, -4895)), 1, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0409 : BasePool := (.node gPool3p50_pool50Part0407
    gPool3p50_pool50Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0410 : BasePool := (.node gPool3p50_pool50Part0406
    gPool3p50_pool50Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0411 : BasePool := (.node gPool3p50_pool50Part0403
    gPool3p50_pool50Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0412 : BasePool := (.node gPool3p50_pool50Part0396
    gPool3p50_pool50Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0413 : BasePool := (.leaf ⟨((-5825, -2270,
    -3950), (-4550, 2575, 5230), (-230, 6550, -3425)), 1, 0, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0414 : BasePool := (.leaf ⟨((-5825, 2270,
    -3950), (4550, 2575, -5230), (-230, -6550, -3425)), 3, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0415 : BasePool := (.node gPool3p50_pool50Part0413
    gPool3p50_pool50Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0416 : BasePool := (.leaf ⟨((6895,
    350, -2650), (-2650, 1855, -6650), (350, 7150, 1855)), 4, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0417 : BasePool := (.leaf ⟨((-3789, 6348,
    -180), (5748, 3339, -3240), (-2700, -1800, -6645)), 0, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0418 : BasePool := (.node gPool3p50_pool50Part0416
    gPool3p50_pool50Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0419 : BasePool := (.node gPool3p50_pool50Part0415
    gPool3p50_pool50Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0420 : BasePool := (.leaf ⟨((-3915, -3480, 5220), (-5592,
    4725, -1044), (-2844, -4500, -5133)), 0, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0421 : BasePool := (.leaf ⟨((-5643, -3276, -3480), (180,
    5235, -5220), (4776, -4068, -3915)), 0, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0422 : BasePool := (.node gPool3p50_pool50Part0420
    gPool3p50_pool50Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0423 : BasePool := (.leaf ⟨((-7155, -1836, 348), (-1260,
    3723, -6264), (1380, -6120, -3915)), 0, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0424 : BasePool := (.leaf ⟨((2805, 1224, -6732), (3960,
    5643, 2676), (5580, -4620, 1485)), 0, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0425 : BasePool := (.node gPool3p50_pool50Part0423
    gPool3p50_pool50Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0426 : BasePool := (.node gPool3p50_pool50Part0422
    gPool3p50_pool50Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0427 : BasePool := (.node gPool3p50_pool50Part0419
    gPool3p50_pool50Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0428 : BasePool := (.leaf ⟨((-5615, 2630, -4030), (4130,
    -545, -6110), (-2470, -6890, -1055)), 4,
    0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0429 : BasePool := (.leaf ⟨((6435, 1080, 3480), (1224,
    -7293, 0), (3432, 576, -6525)), 0, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0430 : BasePool := (.node gPool3p50_pool50Part0428
    gPool3p50_pool50Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0431 : BasePool := (.leaf ⟨((-5661, -4080, -2448), (240,
    3555, -6480), (4752, -5040, -2589)), 0, 2, 12,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0432 : BasePool := (.leaf ⟨((4275, 4500, -4020), (5004,
    -5397, -720), (-3372, -2304, -6165)), 0, 4, 10,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0433 : BasePool := (.node gPool3p50_pool50Part0431
    gPool3p50_pool50Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0434 : BasePool := (.node gPool3p50_pool50Part0430
    gPool3p50_pool50Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0435 : BasePool := (.leaf ⟨((3573, -5964, -2520), (-4620,
    -4365, 3780), (-4536, -252,
    -5835)), 0, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0436 : BasePool := (.leaf ⟨((-3915, 5592, -2844), (3480,
    4725, 4500), (5220, 1044,
    -5133)), 0, 5, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0437 : BasePool := (.node gPool3p50_pool50Part0435
    gPool3p50_pool50Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0438 : BasePool := (.leaf ⟨((3285, 1728, -6396), (-6480,
    2325, -2700), (1380,
    6804, 2547)), 0, 5, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0439 : BasePool := (.leaf ⟨((-1995, 4284, 5688), (6660,
    3213, -84), (-2520, 5100,
    -4725)), 0, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0440 : BasePool := (.node gPool3p50_pool50Part0438
    gPool3p50_pool50Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0441 : BasePool := (.node gPool3p50_pool50Part0437
    gPool3p50_pool50Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0442 : BasePool := (.node gPool3p50_pool50Part0434
    gPool3p50_pool50Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0443 : BasePool := (.node gPool3p50_pool50Part0427
    gPool3p50_pool50Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0444 : BasePool := (.node gPool3p50_pool50Part0412
    gPool3p50_pool50Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0445 : BasePool := (.leaf ⟨((-7155, 1860, -180),
    (1380, 4779, -5472), (-1260, -5328, -4971)), 0, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0446 : BasePool := (.leaf ⟨((-3915, -2844, 5592),
    (-5220, 5133, -1044), (-3480, -4500, -4725)), 0, 6, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0447 : BasePool := (.node gPool3p50_pool50Part0445
    gPool3p50_pool50Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0448 : BasePool := (.leaf ⟨((1245, 504,
    -7272), (3960, 6147, 1104), (6120, -4080, 765)), 0, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0449 : BasePool := (.leaf ⟨((5397, -5004, -720),
    (-4500, -4275, -4020), (2304, 3372, -6165)), 0, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0450 : BasePool := (.node gPool3p50_pool50Part0448
    gPool3p50_pool50Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0451 : BasePool := (.node gPool3p50_pool50Part0447
    gPool3p50_pool50Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0452 : BasePool := (.leaf ⟨((4725,
    -4500, 3480), (-5076, -1293, 5220), (-2568, -5724, -3915)), 0, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0453 : BasePool := (.leaf ⟨((-2595,
    6840, -1080), (6264, 1827, -3480), (-2952, -2136, -6435)), 0, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0454 : BasePool := (.node gPool3p50_pool50Part0452
    gPool3p50_pool50Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0455 : BasePool := (.leaf ⟨((-3339, 6348, 1800), (-5748,
    -3789, 2700), (3240, -180, 6645)), 0, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0456 : BasePool := (.leaf ⟨((5397, -720, -5004), (-2304,
    6165, -3372), (4500, 4020, 4275)), 0, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0457 : BasePool := (.node gPool3p50_pool50Part0455
    gPool3p50_pool50Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0458 : BasePool := (.node gPool3p50_pool50Part0454
    gPool3p50_pool50Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0459 : BasePool := (.node gPool3p50_pool50Part0451
    gPool3p50_pool50Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0460 : BasePool := (.leaf ⟨((387, -2400, -6984), (2784,
    6525, -2088), (6840, -2520, 1245)), 0, 2,
    7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0461 : BasePool := (.leaf ⟨((-1941, 6480, -2988), (5760,
    -405, -4620), (-4212, -3540, -4941)), 0, 2, 13,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0462 : BasePool := (.node gPool3p50_pool50Part0460
    gPool3p50_pool50Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0463 : BasePool := (.leaf ⟨((-5427, -2700, 4236), (3564,
    2325, 6048), (-3540, 6480, -405)), 0, 3, 5,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0464 : BasePool := (.leaf ⟨((693, -6840, -2724), (1224,
    2805, -6732), (7260, 180, 1395)), 0, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0465 : BasePool := (.node gPool3p50_pool50Part0463
    gPool3p50_pool50Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0466 : BasePool := (.node gPool3p50_pool50Part0462
    gPool3p50_pool50Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0467 : BasePool := (.leaf ⟨((2421, -1428, -6840), (3372,
    6579, -180), (6120, -3060, 2805)), 0, 4,
    3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0468 : BasePool := (.leaf ⟨((6645, -2700, 1800), (-3060,
    -6579, 1428), (1080, -2028, -7029)), 0, 5, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0469 : BasePool := (.node gPool3p50_pool50Part0467
    gPool3p50_pool50Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0470 : BasePool := (.leaf ⟨((1485, 684, -7212), (5580,
    4587,
    1584), (4620, -5760, 405)), 0, 6, 6,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0471 : BasePool := (.leaf ⟨((1035, -7308, -456), (-180,
    435,
    -7380), (7320, 1044, -117)), 0, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0472 : BasePool := (.node gPool3p50_pool50Part0470
    gPool3p50_pool50Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0473 : BasePool := (.node gPool3p50_pool50Part0469
    gPool3p50_pool50Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0474 : BasePool := (.node gPool3p50_pool50Part0466
    gPool3p50_pool50Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0475 : BasePool := (.node gPool3p50_pool50Part0459
    gPool3p50_pool50Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0476 : BasePool := (.leaf ⟨((6165, -720, 4020), (-2592,
    -6315, 2844), (3156, -3780,
    -5517)), 0, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0477 : BasePool := (.leaf ⟨((-6315, -2844, 2592), (-3780,
    5517, -3156), (-720, -4020,
    -6165)), 0, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0478 : BasePool := (.node gPool3p50_pool50Part0476
    gPool3p50_pool50Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0479 : BasePool := (.leaf ⟨((1265, -4030, -6070), (-2,
    -6161, 4090), (-7286, -698,
    -1055)), 1, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0480 : BasePool := (.leaf ⟨((7313, 134, -1090), (-1034,
    3313, -6530), (370, 6610, 3295)),
    1, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0481 : BasePool := (.node gPool3p50_pool50Part0479
    gPool3p50_pool50Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0482 : BasePool := (.node gPool3p50_pool50Part0478
    gPool3p50_pool50Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0483 : BasePool := (.leaf ⟨((-3631, 2042, 6110), (6070,
    -1265, 4030), (2158, 6994,
    -1055)), 1, 1, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0484 : BasePool := (.leaf ⟨((-6001, 782, 4250), (3890,
    4145,
    4730), (-1882, 6074, -3775)),
    1, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0485 : BasePool := (.node gPool3p50_pool50Part0483
    gPool3p50_pool50Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0486 : BasePool := (.leaf ⟨((-3905, 4510, -4370), (5822,
    671, -4510), (-2354, -5822,
    -3905)), 1, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0487 : BasePool := (.leaf ⟨((-4927, 4814, 2690), (-4286,
    -1073, -5930), (-3470, -5510,
    3505)), 1, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0488 : BasePool := (.node gPool3p50_pool50Part0486
    gPool3p50_pool50Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0489 : BasePool := (.node gPool3p50_pool50Part0485
    gPool3p50_pool50Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0490 : BasePool := (.node gPool3p50_pool50Part0482
    gPool3p50_pool50Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0491 : BasePool := (.leaf ⟨((7295, -1090, 530), (898,
    2689,
    -6830),
    (814, 6802, 2785)), 1, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0492 : BasePool := (.leaf ⟨((7313, -1090, 134), (-370,
    -3295, -6610), (1034,
    6530, -3313)), 1, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0493 : BasePool := (.node gPool3p50_pool50Part0491
    gPool3p50_pool50Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0494 : BasePool := (.leaf ⟨((-6001, 4250, 782), (1882,
    3775,
    -6074), (-3890,
    -4730, -4145)), 1, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0495 : BasePool := (.leaf ⟨((-3905, -4370, 4510), (2354,
    3905, 5822), (-5822, 4510,
    -671)), 1, 2, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0496 : BasePool := (.node gPool3p50_pool50Part0494
    gPool3p50_pool50Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0497 : BasePool := (.node gPool3p50_pool50Part0493
    gPool3p50_pool50Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0498 : BasePool := (.leaf ⟨((-3631, 6110, 2042), (-2158,
    1055, -6994),
    (-6070, -4030, 1265)), 1, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0499 : BasePool := (.leaf ⟨((1135, -4730, -5570), (7306,
    625, 958), (-142,
    -5650, 4769)), 1, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0500 : BasePool := (.node gPool3p50_pool50Part0498
    gPool3p50_pool50Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0501 : BasePool := (.leaf ⟨((3841, -5150, -3662), (6238,
    3775, 1234),
    (1010, -3730, 6305)), 1, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0502 : BasePool := (.leaf ⟨((-4927, 2690, 4814), (3470,
    -3505, 5510), (4286,
    5930, 1073)), 1, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0503 : BasePool := (.node gPool3p50_pool50Part0501
    gPool3p50_pool50Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0504 : BasePool := (.node gPool3p50_pool50Part0500
    gPool3p50_pool50Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0505 : BasePool := (.node gPool3p50_pool50Part0497
    gPool3p50_pool50Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0506 : BasePool := (.node gPool3p50_pool50Part0490
    gPool3p50_pool50Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0507 : BasePool := (.node gPool3p50_pool50Part0475
    gPool3p50_pool50Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0508 : BasePool := (.node gPool3p50_pool50Part0444
    gPool3p50_pool50Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0509 : BasePool := (.node gPool3p50_pool50Part0381
    gPool3p50_pool50Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50Part0510 : BasePool := (.node gPool3p50_pool50Part0254
    gPool3p50_pool50Part0509)

/-- Generated certificate root. -/
noncomputable def pool50 : BasePool := gPool3p50_pool50Part0510

theorem pool50_ok : poolValid 17 29 dirs17 dirs29 pool50 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
