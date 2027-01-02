/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p59 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool59` for the quad geo pool3p59 case. -/
noncomputable abbrev gPool3p59_pool59Part0000 : BasePool := (.leaf ⟨((1025, -6818, 2674), (5950,
    -799, -4318), (4270, 2750, 5375)), 4, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0001 : BasePool := (.leaf ⟨((3051, -468, -6720), (6732,
    -51,
    3060), (-240, -7380, 405)), 0, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0002 : BasePool := (.node gPool3p59_pool59Part0000
    gPool3p59_pool59Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0003 : BasePool := (.leaf ⟨((-1135, 5930, -4270), (7126,
    1855,
    682), (1618, -4010, -5999)), 1, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0004 : BasePool := (.leaf ⟨((-2575, -6550, 2270), (502,
    2239, 7030),
    (-6914, 2602, -335)), 1, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0005 : BasePool := (.node gPool3p59_pool59Part0003
    gPool3p59_pool59Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0006 : BasePool := (.node gPool3p59_pool59Part0002
    gPool3p59_pool59Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0007 : BasePool := (.leaf ⟨((-3843, 3240, -5424), (4824,
    -2595, -4968), (-4080, -6120, -765)), 0, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0008 : BasePool := (.leaf ⟨((1073, 5510, -4814), (-4570,
    -3295, -4790), (-5714, 3670, 2927)), 2, 3, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0009 : BasePool := (.node gPool3p59_pool59Part0007
    gPool3p59_pool59Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0010 : BasePool := (.leaf ⟨((-3185, -5198, -4186),
    (6670, -2639, -1798), (-230, -4550, 5825)), 2, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0011 : BasePool := (.leaf ⟨((7105, -50, -2050), (1450,
    -5105, 5150), (-1450, -5350, -4895)), 2, 0, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0012 : BasePool := (.node gPool3p59_pool59Part0010
    gPool3p59_pool59Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0013 : BasePool := (.node gPool3p59_pool59Part0009
    gPool3p59_pool59Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0014 : BasePool := (.node gPool3p59_pool59Part0006
    gPool3p59_pool59Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0015 : BasePool := (.leaf ⟨((5249,
    3190, -4118), (4618, -145, 5774), (2410, -6670, -2095)), 4, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0016 : BasePool := (.leaf ⟨((4495, 5510,
    2030), (-5858, 4031, 2030), (406, -2842, 6815)), 4, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0017 : BasePool := (.node gPool3p59_pool59Part0015
    gPool3p59_pool59Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0018 : BasePool := (.leaf ⟨((2431, 2890,
    -6358), (2890, -6545, -1870), (-6358, -1870, -3281)), 2, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0019 : BasePool := (.leaf ⟨((5185, -2822,
    4454), (-5270, -2975, 4250), (170, -6154, -4097)), 2, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0020 : BasePool := (.node gPool3p59_pool59Part0018
    gPool3p59_pool59Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0021 : BasePool := (.node gPool3p59_pool59Part0017
    gPool3p59_pool59Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0022 : BasePool := (.leaf ⟨((-4097, 4454, 4250), (-170,
    -5185, 5270), (6154, 2822, 2975)), 4, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0023 : BasePool := (.leaf ⟨((-1105, 170, 7310), (4250,
    -6001, 782), (5950, 4318, 799)), 1, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0024 : BasePool := (.node gPool3p59_pool59Part0022
    gPool3p59_pool59Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0025 : BasePool := (.leaf ⟨((-5455, 3470, -3590), (170,
    -5185, -5270), (-4990, -3970, 3745)), 2, 0, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0026 : BasePool := (.leaf ⟨((-145, 3190, -6670), (590,
    6655,
    3170), (7370, -470, -385)), 3, 0, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0027 : BasePool := (.node gPool3p59_pool59Part0025
    gPool3p59_pool59Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0028 : BasePool := (.node gPool3p59_pool59Part0024
    gPool3p59_pool59Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0029 : BasePool := (.node gPool3p59_pool59Part0021
    gPool3p59_pool59Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0030 : BasePool := (.node gPool3p59_pool59Part0014
    gPool3p59_pool59Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0031 : BasePool := (.leaf ⟨((2095, 1310, -6970), (1910,
    6895, 1870), (6830, -2330, 1615)), 4, 0, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0032 : BasePool := (.leaf ⟨((145, -4930, 5510), (2630,
    5185,
    4570), (-6910, 1870, 1855)), 4, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0033 : BasePool := (.node gPool3p59_pool59Part0031
    gPool3p59_pool59Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0034 : BasePool := (.leaf ⟨((4851, 5580, 132), (-3060,
    2805,
    -6120), (-4668, 3960, 4149)), 0, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0035 : BasePool := (.leaf ⟨((3189, 1260, -6552), (1260,
    -7245, -780), (-6552, -780, -3339)), 0, 3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0036 : BasePool := (.node gPool3p59_pool59Part0034
    gPool3p59_pool59Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0037 : BasePool := (.node gPool3p59_pool59Part0033
    gPool3p59_pool59Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0038 : BasePool := (.leaf ⟨((2325, -1728, -6804), (6480,
    3285, 1380), (2700, -6396, 2547)), 0, 5,
    15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0039 : BasePool := (.leaf ⟨((-3695, -6230, -1490),
    (-2270,
    -335, 7030), (-5990, 3970, -1745)), 1, 0, 16,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0040 : BasePool := (.node gPool3p59_pool59Part0038
    gPool3p59_pool59Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0041 : BasePool := (.leaf ⟨((-4495, 1370, 5710), (2030,
    -6385, 3130), (5510, 3470, 3505)), 2, 0, 11,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0042 : BasePool := (.leaf ⟨((-4437, -5616, -1860), (0,
    -2325, 7020), (-5916, 4212, 1395)), 0, 1, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0043 : BasePool := (.node gPool3p59_pool59Part0041
    gPool3p59_pool59Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0044 : BasePool := (.node gPool3p59_pool59Part0040
    gPool3p59_pool59Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0045 : BasePool := (.node gPool3p59_pool59Part0037
    gPool3p59_pool59Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0046 : BasePool := (.leaf ⟨((2763, 5700, -3816), (-516,
    4275, 6012), (6840, -1980, 1995)),
    0, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0047 : BasePool := (.leaf ⟨((-483, -7056, 2160), (-2160,
    2205, 6720), (-7056, -192, -2205)), 0, 4,
    7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0048 : BasePool := (.node gPool3p59_pool59Part0046
    gPool3p59_pool59Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0049 : BasePool := (.leaf ⟨((-6915, 936, 2448), (2520,
    477,
    6936), (720, 7320, -765)), 0, 5, 1,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0050 : BasePool := (.leaf ⟨((3535, -2030, -6170), (1270,
    7105, -1610), (6370, -290, 3745)), 1, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0051 : BasePool := (.node gPool3p59_pool59Part0049
    gPool3p59_pool59Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0052 : BasePool := (.node gPool3p59_pool59Part0048
    gPool3p59_pool59Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0053 : BasePool := (.leaf ⟨((-6545, 2290, -2570), (2890,
    6655, -1430), (1870, -2270, -6785)), 1, 0,
    18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0054 : BasePool := (.leaf ⟨((1105, 5230, -5110), (170,
    -5185, -5270), (-7310, 670, -895)), 2, 0, 17,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0055 : BasePool := (.node gPool3p59_pool59Part0053
    gPool3p59_pool59Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0056 : BasePool := (.leaf ⟨((-4779, -1860, 5328), (-1380,
    7155, 1260), (-5472, -180, -4971)), 0, 2,
    6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0057 : BasePool := (.leaf ⟨((-3243, -6480, -1476),
    (-6624,
    3285, 132), (540, 1380, -7245)), 0, 3, 6,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0058 : BasePool := (.node gPool3p59_pool59Part0056
    gPool3p59_pool59Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0059 : BasePool := (.node gPool3p59_pool59Part0055
    gPool3p59_pool59Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0060 : BasePool := (.node gPool3p59_pool59Part0052
    gPool3p59_pool59Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0061 : BasePool := (.node gPool3p59_pool59Part0045
    gPool3p59_pool59Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0062 : BasePool := (.node gPool3p59_pool59Part0030
    gPool3p59_pool59Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0063 : BasePool := (.leaf ⟨((3213, 5916, -3060), (1380,
    -3915,
    -6120), (-6516, 2088, -2805)), 0, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0064 : BasePool := (.leaf ⟨((5451, -4968, -540), (-4968,
    -5301,
    -1380), (540, 1380, -7245)), 0, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0065 : BasePool := (.node gPool3p59_pool59Part0063
    gPool3p59_pool59Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0066 : BasePool := (.leaf ⟨((-6915, 2520, -720), (936,
    477,
    -7320), (-2448, -6936, -765)), 0, 4, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0067 : BasePool := (.leaf ⟨((6165, -3156, 2592), (4020,
    5517,
    -2844), (-720, 3780, 6315)), 0, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0068 : BasePool := (.node gPool3p59_pool59Part0066
    gPool3p59_pool59Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0069 : BasePool := (.node gPool3p59_pool59Part0065
    gPool3p59_pool59Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0070 : BasePool := (.leaf ⟨((6147, 1104, 3960),
    (4080, -765, -6120), (-504, 7272, -1245)), 0, 4, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0071 : BasePool := (.leaf ⟨((4847, -2254, -5110), (4046,
    -3247, 5270), (-3850, -6250, -895)), 1, 1, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0072 : BasePool := (.node gPool3p59_pool59Part0070
    gPool3p59_pool59Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0073 : BasePool := (.leaf ⟨((6287, 1766, 3470), (166,
    6463, -3590), (-3890, 3130, 5455)), 1, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0074 : BasePool := (.leaf ⟨((-5983, -3694, -2290), (4306,
    -5567,
    -2270), (-590, -3170, 6655)), 1, 1, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0075 : BasePool := (.node gPool3p59_pool59Part0073
    gPool3p59_pool59Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0076 : BasePool := (.node gPool3p59_pool59Part0072
    gPool3p59_pool59Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0077 : BasePool := (.node gPool3p59_pool59Part0069
    gPool3p59_pool59Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0078 : BasePool := (.leaf ⟨((5633, 4394,
    1910), (106, 2833, -6830), (-4790, 5230, 2095)), 1, 1, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0079 : BasePool := (.leaf ⟨((-3631, -6070,
    -2158), (-2042, -1265, 6994), (-6110, 4030, -1055)), 1, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0080 : BasePool := (.node gPool3p59_pool59Part0078
    gPool3p59_pool59Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0081 : BasePool := (.leaf ⟨((4561,
    -3290, -4802), (4102, 6145, -314), (4130, -2470, 5615)), 1, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0082 : BasePool := (.leaf ⟨((-2737, -5950,
    3434), (5410, -4145, -2870), (4234, 1450, 5887)), 1, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0083 : BasePool := (.node gPool3p59_pool59Part0081
    gPool3p59_pool59Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0084 : BasePool := (.node gPool3p59_pool59Part0080
    gPool3p59_pool59Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0085 : BasePool := (.leaf ⟨((2129, 3950, -5878), (-3778,
    5825, 2546), (5990, 2270, 3695)), 1, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0086 : BasePool := (.leaf ⟨((4369,
    5950, 442), (658, -1025, 7294), (5930, -4270, -1135)), 1, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0087 : BasePool := (.node gPool3p59_pool59Part0085
    gPool3p59_pool59Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0088 : BasePool := (.leaf ⟨((6271,
    -3890, 478), (-1822, -2095, 6854), (-3470, -5930, -2735)), 1, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0089 : BasePool := (.leaf ⟨((-5185,
    -3970, 3470), (-3026, -1745, -6518), (4318, -5990, -401)), 1, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0090 : BasePool := (.node gPool3p59_pool59Part0088
    gPool3p59_pool59Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0091 : BasePool := (.node gPool3p59_pool59Part0087
    gPool3p59_pool59Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0092 : BasePool := (.node gPool3p59_pool59Part0084
    gPool3p59_pool59Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0093 : BasePool := (.node gPool3p59_pool59Part0077
    gPool3p59_pool59Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0094 : BasePool := (.leaf ⟨((-3953, 1090, 6154), (2210,
    7055, 170), (-5846, 1930, -4097)), 1, 3, 1,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0095 : BasePool := (.leaf ⟨((-4223, -5150, 3214), (-2050,
    4895, 5150), (-5714, 2050, -4223)), 1, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0096 : BasePool := (.node gPool3p59_pool59Part0094
    gPool3p59_pool59Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0097 : BasePool := (.leaf ⟨((3281, -1870, -6358), (-4642,
    4415, -3694), (4730, 5630, 785)), 1, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0098 : BasePool := (.leaf ⟨((-4465, 4970, 3170), (-1798,
    2639, -6670), (-5614, -4798, -385)), 1, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0099 : BasePool := (.node gPool3p59_pool59Part0097
    gPool3p59_pool59Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0100 : BasePool := (.node gPool3p59_pool59Part0096
    gPool3p59_pool59Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0101 : BasePool := (.leaf ⟨((-4607, -5474, 1870), (-5774,
    4207, -1910), (350, -2650, -6895)), 1, 4,
    16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0102 : BasePool := (.leaf ⟨((-4465, -1930, 5570), (-5878,
    929, -4390), (446, -7078, -2095)), 1, 4, 16,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0103 : BasePool := (.node gPool3p59_pool59Part0101
    gPool3p59_pool59Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0104 : BasePool := (.leaf ⟨((4625, 4586, -3502), (5270,
    -5185, 170), (-2350, -2602, -6511)), 1, 5,
    1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0105 : BasePool := (.leaf ⟨((-3745, -6034, -2062),
    (-3970,
    335, 6230), (-4990, 4262, -3409)), 1, 5, 9,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0106 : BasePool := (.node gPool3p59_pool59Part0104
    gPool3p59_pool59Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0107 : BasePool := (.node gPool3p59_pool59Part0103
    gPool3p59_pool59Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0108 : BasePool := (.node gPool3p59_pool59Part0100
    gPool3p59_pool59Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0109 : BasePool := (.leaf ⟨((1055, 7286, 698), (-6070,
    1265,
    -4030), (-4090, 2,
    6161)), 1, 5, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0110 : BasePool := (.leaf ⟨((-1025, -7322, 154), (-3850,
    671, 6278), (-6230, 790, -3905)),
    1, 5, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0111 : BasePool := (.node gPool3p59_pool59Part0109
    gPool3p59_pool59Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0112 : BasePool := (.leaf ⟨((-3679, -4522, -4550), (5110,
    1105, -5230), (3878, -5746,
    2575)), 2, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0113 : BasePool := (.leaf ⟨((3905, 3890, 4930), (5458,
    769,
    -4930), (-3106, 6242, -2465)),
    2, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0114 : BasePool := (.node gPool3p59_pool59Part0112
    gPool3p59_pool59Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0115 : BasePool := (.node gPool3p59_pool59Part0111
    gPool3p59_pool59Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0116 : BasePool := (.leaf ⟨((97, -1454, 7250), (-254,
    -7247,
    -1450), (7390, -230,
    -145)), 2, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0117 : BasePool := (.leaf ⟨((959, 3962, -6170), (5510,
    -4495, -2030), (-4838, -4334,
    -3535)), 2, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0118 : BasePool := (.node gPool3p59_pool59Part0116
    gPool3p59_pool59Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0119 : BasePool := (.leaf ⟨((7343, -826, -290), (874,
    7057,
    2030), (50, -2050,
    7105)), 2, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0120 : BasePool := (.leaf ⟨((2591, -3262, -6110), (-3010,
    5345, -4130), (6238, 3934, 545)),
    2, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0121 : BasePool := (.node gPool3p59_pool59Part0119
    gPool3p59_pool59Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0122 : BasePool := (.node gPool3p59_pool59Part0118
    gPool3p59_pool59Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0123 : BasePool := (.node gPool3p59_pool59Part0115
    gPool3p59_pool59Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0124 : BasePool := (.node gPool3p59_pool59Part0108
    gPool3p59_pool59Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0125 : BasePool := (.node gPool3p59_pool59Part0093
    gPool3p59_pool59Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0126 : BasePool := (.node gPool3p59_pool59Part0062
    gPool3p59_pool59Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0127 : BasePool := (.leaf ⟨((4321, 5878, -1210),
    (5510, -3295, 3670), (2378, -3046, -6305)), 2, 1, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0128 : BasePool := (.leaf ⟨((-7201, -418, 1630),
    (1490, 1745, 7030), (-782, 7174, -1615)), 2, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0129 : BasePool := (.node gPool3p59_pool59Part0127
    gPool3p59_pool59Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0130 : BasePool := (.leaf ⟨((6833, -2506,
    -1310), (2806, 6433, 2330), (350, -2650, 6895)), 2, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0131 : BasePool := (.leaf ⟨((2431, 6358, -2890),
    (6970, -2015, 1430), (442, -3194, -6655)), 2, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0132 : BasePool := (.node gPool3p59_pool59Part0130
    gPool3p59_pool59Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0133 : BasePool := (.node gPool3p59_pool59Part0129
    gPool3p59_pool59Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0134 : BasePool := (.leaf ⟨((4097,
    -754, -6110), (-5746, -3103, -3470), (-2210, 6670, -2305)), 2, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0135 : BasePool := (.leaf ⟨((-3281,
    4642, 4730), (1870, -4415, 5630), (6358, 3694, 785)), 2, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0136 : BasePool := (.node gPool3p59_pool59Part0134
    gPool3p59_pool59Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0137 : BasePool := (.leaf ⟨((-5423,
    4486, 2270), (-986, -4223, 5990), (4930, 4090, 3695)), 2, 1, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0138 : BasePool := (.leaf ⟨((1855, 1870,
    -6910), (1666, -7055, -1462), (-6962, -1190, -2191)), 2, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0139 : BasePool := (.node gPool3p59_pool59Part0137
    gPool3p59_pool59Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0140 : BasePool := (.node gPool3p59_pool59Part0136
    gPool3p59_pool59Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0141 : BasePool := (.node gPool3p59_pool59Part0133
    gPool3p59_pool59Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0142 : BasePool := (.leaf ⟨((-2623, -4990, 4786), (-50,
    -5105, -5350), (6914, -1930, 1777)), 2, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0143 : BasePool := (.leaf ⟨((-4591, 5150, 2662), (-562,
    -3775, 6334), (5770, 3730, 2735)), 2, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0144 : BasePool := (.node gPool3p59_pool59Part0142
    gPool3p59_pool59Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0145 : BasePool := (.leaf ⟨((6785, 2270, 1870), (-2914,
    5825, 3502), (-398, -3950, 6239)), 2, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0146 : BasePool := (.leaf ⟨((3151,
    5110, -4318), (-518, 4945, 5474), (6670, -2030, 2465)), 2, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0147 : BasePool := (.node gPool3p59_pool59Part0145
    gPool3p59_pool59Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0148 : BasePool := (.node gPool3p59_pool59Part0144
    gPool3p59_pool59Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0149 : BasePool := (.leaf ⟨((5441, 4790, 1462), (-4262,
    3295, 5066), (2630, -4570, 5185)), 2, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0150 : BasePool := (.leaf ⟨((1073,
    5510, -4814), (-5930, 3505, 2690), (4286, 3470, 4927)), 2, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0151 : BasePool := (.node gPool3p59_pool59Part0149
    gPool3p59_pool59Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0152 : BasePool := (.leaf ⟨((145,
    -4250, 6050), (5510, 4097, 2746), (-4930, 4454, 3247)), 2, 5, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0153 : BasePool := (.leaf ⟨((-1855, -6910,
    1870), (350, -2017, -7106), (7150, -1694, 833)), 2, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0154 : BasePool := (.node gPool3p59_pool59Part0152
    gPool3p59_pool59Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0155 : BasePool := (.node gPool3p59_pool59Part0151
    gPool3p59_pool59Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0156 : BasePool := (.node gPool3p59_pool59Part0148
    gPool3p59_pool59Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0157 : BasePool := (.node gPool3p59_pool59Part0141
    gPool3p59_pool59Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0158 : BasePool := (.leaf ⟨((7055, -286, -2198), (-1870,
    -4705, -5390), (-1190, 5698, -4561)), 2, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0159 : BasePool := (.leaf ⟨((625, 5150, -5270), (-1682,
    5249, 4930), (7174, 782, 1615)), 3, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0160 : BasePool := (.node gPool3p59_pool59Part0158
    gPool3p59_pool59Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0161 : BasePool := (.leaf ⟨((-5249, -5182, -530), (-4930,
    5185, -1870), (1682, -974, -7135)), 3, 1, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0162 : BasePool := (.leaf ⟨((3313, 1034, -6530), (-134,
    7313, 1090), (6610, -370, 3295)), 3, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0163 : BasePool := (.node gPool3p59_pool59Part0161
    gPool3p59_pool59Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0164 : BasePool := (.node gPool3p59_pool59Part0160
    gPool3p59_pool59Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0165 : BasePool := (.leaf ⟨((5839, 2402, 3850), (-3970,
    -335, 6230), (2198, -6986, 1025)), 3, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0166 : BasePool := (.leaf ⟨((3505, 2690, -5930), (4318,
    -6001, -170), (-4874, -3382, -4415)), 3, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0167 : BasePool := (.node gPool3p59_pool59Part0165
    gPool3p59_pool59Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0168 : BasePool := (.leaf ⟨((-5567, -4306, -2270), (3694,
    -5983, 2290), (-3170, 590, 6655)), 3, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0169 : BasePool := (.leaf ⟨((799, 782, -7310), (-1010,
    7295,
    670), (7282, 926, 895)), 3, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0170 : BasePool := (.node gPool3p59_pool59Part0168
    gPool3p59_pool59Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0171 : BasePool := (.node gPool3p59_pool59Part0167
    gPool3p59_pool59Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0172 : BasePool := (.node gPool3p59_pool59Part0164
    gPool3p59_pool59Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0173 : BasePool := (.leaf ⟨((-3247, -6446, 1610), (4046,
    -497, 6170), (-5270, 3590, 3745)), 3, 1,
    17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0174 : BasePool := (.leaf ⟨((-6335, -3430, -1670), (314,
    -3695, 6398), (-3802, 5410, 3311)), 3, 3, 6,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0175 : BasePool := (.node gPool3p59_pool59Part0173
    gPool3p59_pool59Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0176 : BasePool := (.leaf ⟨((3281, 1870, -6358), (4642,
    4415, 3694), (4730, -5630, 785)), 3, 3, 6,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0177 : BasePool := (.leaf ⟨((-2465, 170, 6970), (-5626,
    -4415, -1882), (4118, -5930, 1601)), 3, 3, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0178 : BasePool := (.node gPool3p59_pool59Part0176
    gPool3p59_pool59Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0179 : BasePool := (.node gPool3p59_pool59Part0175
    gPool3p59_pool59Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0180 : BasePool := (.leaf ⟨((-4495, -2030, 5510), (-3746,
    6335, -722), (-4522, -3230, -4879)), 3,
    3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0181 : BasePool := (.leaf ⟨((1343, -1190, -7174), (5110,
    5345, 70), (5174, -4970, 1793)), 3, 3, 14,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0182 : BasePool := (.node gPool3p59_pool59Part0180
    gPool3p59_pool59Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0183 : BasePool := (.leaf ⟨((4591, -5110, -2738), (4438,
    5345, -2534), (3730, -70, 6385)), 3, 3, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0184 : BasePool := (.leaf ⟨((6481, 3542, 370), (-3430,
    6415,
    -1330), (-958, 994, 7265)), 3, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0185 : BasePool := (.node gPool3p59_pool59Part0183
    gPool3p59_pool59Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0186 : BasePool := (.node gPool3p59_pool59Part0182
    gPool3p59_pool59Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0187 : BasePool := (.node gPool3p59_pool59Part0179
    gPool3p59_pool59Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0188 : BasePool := (.node gPool3p59_pool59Part0172
    gPool3p59_pool59Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0189 : BasePool := (.node gPool3p59_pool59Part0157
    gPool3p59_pool59Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0190 : BasePool := (.leaf ⟨((-4607, 3026, 4930), (-4226,
    2543, -5510), (-3950,
    -6250, 145)), 3, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0191 : BasePool := (.leaf ⟨((4223, 4486, -4090), (986,
    -5423, -4930), (-5990, 2270,
    -3695)), 3, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0192 : BasePool := (.node gPool3p59_pool59Part0190
    gPool3p59_pool59Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0193 : BasePool := (.leaf ⟨((-833, 1694, 7150), (7106,
    2017,
    350), (-1870, 6910,
    -1855)), 3, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0194 : BasePool := (.leaf ⟨((1055, 7306, -442), (-2470,
    -65,
    -6970), (-6890, 1142,
    2431)), 3, 5, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0195 : BasePool := (.node gPool3p59_pool59Part0193
    gPool3p59_pool59Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0196 : BasePool := (.node gPool3p59_pool59Part0192
    gPool3p59_pool59Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0197 : BasePool := (.leaf ⟨((5615, 4522, 1646), (-2470,
    4879, -4978),
    (-4130, 3230, 5215)), 3, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0198 : BasePool := (.leaf ⟨((-145, -7106, 2042), (-4930,
    1615, 5270), (-5510,
    -1258, -4769)), 3, 5, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0199 : BasePool := (.node gPool3p59_pool59Part0197
    gPool3p59_pool59Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0200 : BasePool := (.leaf ⟨((785, 1666, -7162), (-6770,
    2975, -50), (2870,
    6562, 1841)), 3, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0201 : BasePool := (.leaf ⟨((4255, 5630, -2210), (4510,
    -1153, 5746), (4030, -4654,
    -4097)), 3, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0202 : BasePool := (.node gPool3p59_pool59Part0200
    gPool3p59_pool59Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0203 : BasePool := (.node gPool3p59_pool59Part0199
    gPool3p59_pool59Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0204 : BasePool := (.node gPool3p59_pool59Part0196
    gPool3p59_pool59Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0205 : BasePool := (.leaf ⟨((6305, 1234, 3662), (3730,
    -3775,
    -5150), (1010, 6238, -3841)), 3, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0206 : BasePool := (.leaf ⟨((-385, 5614, -4798), (-3170,
    -4465,
    -4970), (-6670, 1798, 2639)), 3, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0207 : BasePool := (.node gPool3p59_pool59Part0205
    gPool3p59_pool59Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0208 : BasePool := (.leaf ⟨((-7105, -50, -2050), (-2030,
    1217, 7006), (290, 7294, -1183)), 3, 5, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0209 : BasePool := (.leaf ⟨((7295, 814, -898), (-530,
    -2785,
    -6830), (-1090, 6802, -2689)), 3, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0210 : BasePool := (.node gPool3p59_pool59Part0208
    gPool3p59_pool59Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0211 : BasePool := (.node gPool3p59_pool59Part0207
    gPool3p59_pool59Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0212 : BasePool := (.leaf ⟨((6145, -3850, 1450),
    (3850, 4463, -4466), (1450, 4466, 5713)), 3, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0213 : BasePool := (.leaf ⟨((-3745, -1610, 6170), (5270,
    3247, 4046), (-3590, 6446, -497)), 3, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0214 : BasePool := (.node gPool3p59_pool59Part0212
    gPool3p59_pool59Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0215 : BasePool := (.leaf ⟨((-4495, -1370, -5710),
    (-3190, 6607, 926), (4930, 3026, -4607)), 3, 5, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0216 : BasePool := (.leaf ⟨((-5455, 2326, 4418), (3130,
    -3505, 5710), (3890, 6082, 1601)), 3, 5, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0217 : BasePool := (.node gPool3p59_pool59Part0215
    gPool3p59_pool59Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0218 : BasePool := (.node gPool3p59_pool59Part0214
    gPool3p59_pool59Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0219 : BasePool := (.node gPool3p59_pool59Part0211
    gPool3p59_pool59Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0220 : BasePool := (.node gPool3p59_pool59Part0204
    gPool3p59_pool59Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0221 : BasePool := (.leaf ⟨((-2591, -6238, -3010),
    (-6110,
    545, 4130), (-3262, 3934, -5345)), 4, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0222 : BasePool := (.leaf ⟨((6415, -3430, -1330), (3542,
    6481, 370), (994, -958, 7265)), 4, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0223 : BasePool := (.node gPool3p59_pool59Part0221
    gPool3p59_pool59Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0224 : BasePool := (.leaf ⟨((3281, 6358, 1870), (6490,
    -3505, 530), (1342, 1406, -7135)), 4, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0225 : BasePool := (.leaf ⟨((-3857,
    1574, 6110), (-5974, 1393, -4130), (-2030, -7090, 545)), 4, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0226 : BasePool := (.node gPool3p59_pool59Part0224
    gPool3p59_pool59Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0227 : BasePool := (.node gPool3p59_pool59Part0223
    gPool3p59_pool59Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0228 : BasePool := (.leaf ⟨((1681, 7058, 1430), (6610,
    -2095, 2570), (2858, 694, -6785)), 4, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0229 : BasePool := (.leaf ⟨((2111,
    -1610, -6902), (-6202, -3905, -986), (-3430, 6070, -2465)), 4, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0230 : BasePool := (.node gPool3p59_pool59Part0228
    gPool3p59_pool59Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0231 : BasePool := (.leaf ⟨((-2015, -6970, 1430), (-1286,
    -1105, -7198), (6998, -2210, -911)), 4, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0232 : BasePool := (.leaf ⟨((-6463, -950, 3466), (-2410,
    -4145, -5630), (2666, -6050, 3313)), 4, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0233 : BasePool := (.node gPool3p59_pool59Part0231
    gPool3p59_pool59Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0234 : BasePool := (.node gPool3p59_pool59Part0230
    gPool3p59_pool59Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0235 : BasePool := (.node gPool3p59_pool59Part0227
    gPool3p59_pool59Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0236 : BasePool := (.leaf ⟨((2689, 6830, -898), (-6802,
    2785, 814), (1090, 530, 7295)), 4, 2, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0237 : BasePool := (.leaf ⟨((-4159, 5650, 2338), (-238,
    -2975, 6766), (6110, 3730, 1855)), 4, 2, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0238 : BasePool := (.node gPool3p59_pool59Part0236
    gPool3p59_pool59Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0239 : BasePool := (.leaf ⟨((-5951, 4370, -418), (418,
    1265,
    7274), (4370, 5830, -1265)), 4, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0240 : BasePool := (.leaf ⟨((-6161, -4090, 2), (698,
    -1055,
    -7286), (4030, -6070, 1265)), 4, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0241 : BasePool := (.node gPool3p59_pool59Part0239
    gPool3p59_pool59Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0242 : BasePool := (.node gPool3p59_pool59Part0238
    gPool3p59_pool59Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0243 : BasePool := (.leaf ⟨((4769, -5270, -2042), (1258,
    -1615, 7106), (-5510, -4930, -145)), 4, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0244 : BasePool := (.leaf ⟨((-7153, 1870, 154), (1870,
    7055,
    1190), (154, 1190, -7297)), 4, 3, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0245 : BasePool := (.node gPool3p59_pool59Part0243
    gPool3p59_pool59Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0246 : BasePool := (.leaf ⟨((-6641, -1870, -2662), (638,
    5185, -5234), (3190, -4930, -4495)), 4, 3, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0247 : BasePool := (.leaf ⟨((-7217, 1610, -94), (790,
    3905,
    6230), (1406, 6070, -3983)), 4, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0248 : BasePool := (.node gPool3p59_pool59Part0246
    gPool3p59_pool59Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0249 : BasePool := (.node gPool3p59_pool59Part0245
    gPool3p59_pool59Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0250 : BasePool := (.node gPool3p59_pool59Part0242
    gPool3p59_pool59Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0251 : BasePool := (.node gPool3p59_pool59Part0235
    gPool3p59_pool59Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0252 : BasePool := (.node gPool3p59_pool59Part0220
    gPool3p59_pool59Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0253 : BasePool := (.node gPool3p59_pool59Part0189
    gPool3p59_pool59Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0254 : BasePool := (.node gPool3p59_pool59Part0126
    gPool3p59_pool59Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0255 : BasePool := (.leaf ⟨((5713, 4466, -1450), (-1666,
    4063,
    5950), (4390, -4270, 4145)), 4, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0256 : BasePool := (.leaf ⟨((6719, -1142, -2870), (-1210,
    -7295, 70),
    (-2842, 406, -6815)), 4, 4, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0257 : BasePool := (.node gPool3p59_pool59Part0255
    gPool3p59_pool59Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0258 : BasePool := (.leaf ⟨((6641, -638, 3190), (1870,
    -5185, -4930),
    (2662, 5234, -4495)), 4, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0259 : BasePool := (.leaf ⟨((6481, 3542, -370), (-3430,
    6415, 1330), (958,
    -994, 7265)), 4, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0260 : BasePool := (.node gPool3p59_pool59Part0258
    gPool3p59_pool59Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0261 : BasePool := (.node gPool3p59_pool59Part0257
    gPool3p59_pool59Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0262 : BasePool := (.leaf ⟨((4255, 5930, 1190), (-1610,
    2513, -6766),
    (-5830, 3634, 2737)), 4, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0263 : BasePool := (.leaf ⟨((6145, 3470, 2210), (-1150,
    5263, -5066), (-3950,
    3866, 4913)), 4, 5, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0264 : BasePool := (.node gPool3p59_pool59Part0262
    gPool3p59_pool59Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0265 : BasePool := (.leaf ⟨((-3745, -6170, -1610), (3590,
    -497, -6446),
    (5270, -4046, 3247)), 4, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0266 : BasePool := (.leaf ⟨((-4975, 5038, 2134), (-2750,
    191, -6862),
    (-4730, -5410, 1745)), 4, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0267 : BasePool := (.node gPool3p59_pool59Part0265
    gPool3p59_pool59Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0268 : BasePool := (.node gPool3p59_pool59Part0264
    gPool3p59_pool59Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0269 : BasePool := (.node gPool3p59_pool59Part0261
    gPool3p59_pool59Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0270 : BasePool := (.leaf ⟨((2305, 5042, -4894),
    (2210, 4369, 5542), (6670, -3190, -145)), 4, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0271 : BasePool := (.leaf ⟨((2737, 6766, 1190), (-5950,
    2975, -3230), (-3434, 238, 6545)), 2, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0272 : BasePool := (.node gPool3p59_pool59Part0270
    gPool3p59_pool59Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0273 : BasePool := (.leaf ⟨((-799, 5950, -4318), (7310,
    1105, 170), (782, -4250, -6001)), 3, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0274 : BasePool := (.leaf ⟨((-6239, -3298, 2210), (-3502,
    6511,
    -170), (-1870, -1190, -7055)), 4, 4, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0275 : BasePool := (.node gPool3p59_pool59Part0273
    gPool3p59_pool59Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0276 : BasePool := (.node gPool3p59_pool59Part0272
    gPool3p59_pool59Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0277 : BasePool := (.leaf ⟨((981, 5700, -4608),
    (-7260, 1395, 180), (1008, 4500, 5781)), 0, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0278 : BasePool := (.leaf ⟨((-6579, 180, 3372), (-3060,
    2805, -6120), (-1428, -6840, -2421)), 0, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0279 : BasePool := (.node gPool3p59_pool59Part0277
    gPool3p59_pool59Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0280 : BasePool := (.leaf ⟨((1105, 7310, -170),
    (-7190, 1055, -1370), (-1330, 370, 7265)), 3, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0281 : BasePool := (.leaf ⟨((-625, 5650, -4730), (5270,
    -2975, -4250), (-5150, -3730, -3775)), 4, 0, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0282 : BasePool := (.node gPool3p59_pool59Part0280
    gPool3p59_pool59Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0283 : BasePool := (.node gPool3p59_pool59Part0279
    gPool3p59_pool59Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0284 : BasePool := (.node gPool3p59_pool59Part0276
    gPool3p59_pool59Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0285 : BasePool := (.node gPool3p59_pool59Part0269
    gPool3p59_pool59Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0286 : BasePool := (.leaf ⟨((-2465, 4930, 4930), (-3130,
    -5455, 3890), (6230, -790, 3905)), 1, 0, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0287 : BasePool := (.leaf ⟨((1855, -3730, -6110), (-5930,
    2735, -3470), (4010, 5770, -2305)), 3, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0288 : BasePool := (.node gPool3p59_pool59Part0286
    gPool3p59_pool59Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0289 : BasePool := (.leaf ⟨((-6645, -180, 3240), (-972,
    7155, -1596), (-3096, -1860, -6453)), 0, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0290 : BasePool := (.leaf ⟨((477, -2520, -6936), (-936,
    -6915, 2448), (-7320, 720, -765)), 0, 3, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0291 : BasePool := (.node gPool3p59_pool59Part0289
    gPool3p59_pool59Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0292 : BasePool := (.node gPool3p59_pool59Part0288
    gPool3p59_pool59Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0293 : BasePool := (.leaf ⟨((405, -3060, 6720), (-7380,
    51,
    468), (-240, -6732, -3051)), 0, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0294 : BasePool := (.leaf ⟨((-2017, 1694, -6910), (7106,
    833, -1870), (350, -7150, -1855)), 1, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0295 : BasePool := (.node gPool3p59_pool59Part0293
    gPool3p59_pool59Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0296 : BasePool := (.leaf ⟨((2465, -4930, -4930), (898,
    -4961, 5410), (-6914, -2402, -1055)), 1, 1, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0297 : BasePool := (.leaf ⟨((385, -470, -7370), (-3434,
    -6545, 238), (-6538, 3410, -559)), 1, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0298 : BasePool := (.node gPool3p59_pool59Part0296
    gPool3p59_pool59Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0299 : BasePool := (.node gPool3p59_pool59Part0295
    gPool3p59_pool59Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0300 : BasePool := (.node gPool3p59_pool59Part0292
    gPool3p59_pool59Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0301 : BasePool := (.leaf ⟨((-3247, 5270, 4046), (-6250,
    -895, -3850), (-2254, -5110,
    4847)), 1, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0302 : BasePool := (.leaf ⟨((-1951, 782, 7090), (-2210,
    -7055, 170), (6782, -2074, 2095)),
    2, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0303 : BasePool := (.node gPool3p59_pool59Part0301
    gPool3p59_pool59Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0304 : BasePool := (.leaf ⟨((7217, -994, 1270), (-706,
    -7183, -1610), (1450, 1450, -7105)),
    2, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0305 : BasePool := (.leaf ⟨((-5825, -2270, 3950), (-2914,
    6785, -398), (-3502, -1870, -6239)), 2,
    3, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0306 : BasePool := (.node gPool3p59_pool59Part0304
    gPool3p59_pool59Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0307 : BasePool := (.node gPool3p59_pool59Part0303
    gPool3p59_pool59Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0308 : BasePool := (.leaf ⟨((-5887, -4466, 290), (-4066,
    5137, -3430), (1870, -2890,
    -6545)), 3, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0309 : BasePool := (.leaf ⟨((-4625, 5270, 2350), (4646,
    1615, 5522), (3422, 4930,
    -4321)), 3, 3, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0310 : BasePool := (.node gPool3p59_pool59Part0308
    gPool3p59_pool59Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0311 : BasePool := (.leaf ⟨((-6815, 2030, -2030), (2254,
    545, -7022), (-1778,
    -7090, -1121)), 3, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0312 : BasePool := (.leaf ⟨((-2591, -3010, 6238), (-3262,
    -5345, -3934), (6110,
    -4130, 545)), 3, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0313 : BasePool := (.node gPool3p59_pool59Part0311
    gPool3p59_pool59Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0314 : BasePool := (.node gPool3p59_pool59Part0310
    gPool3p59_pool59Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0315 : BasePool := (.node gPool3p59_pool59Part0307
    gPool3p59_pool59Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0316 : BasePool := (.node gPool3p59_pool59Part0300
    gPool3p59_pool59Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0317 : BasePool := (.node gPool3p59_pool59Part0285
    gPool3p59_pool59Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0318 : BasePool := (.leaf ⟨((5375, -4730,
    1850), (-1766, 785, 7138), (-4762, -5630, -559)), 3, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0319 : BasePool := (.leaf ⟨((3377, 5614, -3430),
    (2114, -4577, -5410), (-6230, 1490, -3695)), 3, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0320 : BasePool := (.node gPool3p59_pool59Part0318
    gPool3p59_pool59Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0321 : BasePool := (.leaf ⟨((3695, 4090,
    -4930), (-5990, 4223, -986), (2270, 4486, 5423)), 3, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0322 : BasePool := (.leaf ⟨((-337, 3250, 6634),
    (7310, 1105, -170), (-1066, 6550, -3263)), 4, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0323 : BasePool := (.node gPool3p59_pool59Part0321
    gPool3p59_pool59Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0324 : BasePool := (.node gPool3p59_pool59Part0320
    gPool3p59_pool59Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0325 : BasePool := (.leaf ⟨((1007,
    4570, -5726), (-6650, -1855, -2650), (-3074, 5510, 3857)), 4, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0326 : BasePool := (.leaf ⟨((5809, 4310,
    1538), (-4538, 5105, 2834), (590, -3170, 6655)), 4, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0327 : BasePool := (.node gPool3p59_pool59Part0325
    gPool3p59_pool59Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0328 : BasePool := (.leaf ⟨((271, 2822,
    6830), (-4730, -5185, 2330), (5678, -4454, 1615)), 4, 4, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0329 : BasePool := (.leaf ⟨((7217, -1406, 790),
    (-94, -3983, -6230), (1610, 6070, -3905)), 4, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0330 : BasePool := (.node gPool3p59_pool59Part0328
    gPool3p59_pool59Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0331 : BasePool := (.node gPool3p59_pool59Part0327
    gPool3p59_pool59Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0332 : BasePool := (.node gPool3p59_pool59Part0324
    gPool3p59_pool59Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0333 : BasePool := (.leaf ⟨((1105, 2210, -6970), (7198,
    911,
    1430), (1286, -6998, -2015)), 4, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0334 : BasePool := (.leaf ⟨((6545, 2290, -2570), (-238,
    5809, 4570), (3434, -3962, 5215)), 4, 4, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0335 : BasePool := (.node gPool3p59_pool59Part0333
    gPool3p59_pool59Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0336 : BasePool := (.leaf ⟨((4705, -286, -5698), (-1870,
    -7055, -1190), (-5390, 2198, -4561)), 4, 5, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0337 : BasePool := (.leaf ⟨((-2465, -4930, -4930), (4118,
    -5249, 3190), (-5626, -1682, 4495)), 4, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0338 : BasePool := (.node gPool3p59_pool59Part0336
    gPool3p59_pool59Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0339 : BasePool := (.node gPool3p59_pool59Part0335
    gPool3p59_pool59Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0340 : BasePool := (.leaf ⟨((1105, 5950, 4250), (7310,
    -799,
    -782), (-170, 4318, -6001)), 2, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0341 : BasePool := (.leaf ⟨((895, 5270, 5110), (-670,
    5185,
    -5230), (-7310, 170, 1105)), 3, 0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0342 : BasePool := (.node gPool3p59_pool59Part0340
    gPool3p59_pool59Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0343 : BasePool := (.leaf ⟨((-6785, 1430, -2570), (-2270,
    -6655, 2290), (-1870, 2890, 6545)), 3, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0344 : BasePool := (.leaf ⟨((-6335, 3394, 1742), (3230,
    2975, 5950), (2030, 5858, -4031)), 2, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0345 : BasePool := (.node gPool3p59_pool59Part0343
    gPool3p59_pool59Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0346 : BasePool := (.node gPool3p59_pool59Part0342
    gPool3p59_pool59Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0347 : BasePool := (.node gPool3p59_pool59Part0339
    gPool3p59_pool59Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0348 : BasePool := (.node gPool3p59_pool59Part0332
    gPool3p59_pool59Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0349 : BasePool := (.leaf ⟨((6545, 2918, -1826), (1190,
    -5599, -4682), (-3230, 3850,
    -5425)), 2, 5, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0350 : BasePool := (.leaf ⟨((5825, -4550, 230), (-4522,
    -5729, 1190), (-554, -1078,
    -7295)), 3, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0351 : BasePool := (.node gPool3p59_pool59Part0349
    gPool3p59_pool59Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0352 : BasePool := (.leaf ⟨((191, 6862, 2750), (5410,
    1745,
    -4730), (-5038, 2134,
    -4975)), 3, 4, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0353 : BasePool := (.leaf ⟨((3295, -5878, 3046), (5510,
    4321, 2378), (-3670, 1210,
    6305)), 3, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0354 : BasePool := (.node gPool3p59_pool59Part0352
    gPool3p59_pool59Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0355 : BasePool := (.node gPool3p59_pool59Part0351
    gPool3p59_pool59Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0356 : BasePool := (.leaf ⟨((3281, 1342, 6490), (1870,
    -7135, 530), (6358,
    1406, -3505)), 4, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0357 : BasePool := (.leaf ⟨((5423, -4930, 986), (-3190,
    -4495, -4930), (3886, 3190,
    -5423)), 1, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0358 : BasePool := (.node gPool3p59_pool59Part0356
    gPool3p59_pool59Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0359 : BasePool := (.leaf ⟨((4625, 5270, 2350), (-50,
    -2975,
    6770), (5770, -4250,
    -1825)), 2, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0360 : BasePool := (.leaf ⟨((-3555, 5040, -4080), (1584,
    -3837, -6120), (-6288, -3816,
    765)), 0, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0361 : BasePool := (.node gPool3p59_pool59Part0359
    gPool3p59_pool59Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0362 : BasePool := (.node gPool3p59_pool59Part0358
    gPool3p59_pool59Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0363 : BasePool := (.node gPool3p59_pool59Part0355
    gPool3p59_pool59Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0364 : BasePool := (.leaf ⟨((6433, -3410, 1294), (3230,
    6545, 1190),
    (-1694, -470, 7183)), 1, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0365 : BasePool := (.leaf ⟨((-4625, 2806, -5042), (5770,
    2305, -4010), (50,
    -6442, -3631)), 1, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0366 : BasePool := (.node gPool3p59_pool59Part0364
    gPool3p59_pool59Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0367 : BasePool := (.leaf ⟨((-1969, 3590, -6158), (2858,
    -5455, -4094),
    (-6530, -3470, 65)), 2, 3, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0368 : BasePool := (.leaf ⟨((-4607, 5474, 1870), (5774,
    4207, 1910), (350,
    2650, -6895)), 3, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0369 : BasePool := (.node gPool3p59_pool59Part0367
    gPool3p59_pool59Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0370 : BasePool := (.node gPool3p59_pool59Part0366
    gPool3p59_pool59Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0371 : BasePool := (.leaf ⟨((-671, 7322, 790), (3850,
    1025,
    -6230),
    (-6278, -154, -3905)), 3, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0372 : BasePool := (.leaf ⟨((335, 7030, 2270), (-7366,
    145,
    638), (562,
    -2290, 7009)), 3, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0373 : BasePool := (.node gPool3p59_pool59Part0371
    gPool3p59_pool59Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0374 : BasePool := (.leaf ⟨((-2431, -6890, -1142), (-442,
    -1055, 7306),
    (-6970, 2470, -65)), 4, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0375 : BasePool := (.leaf ⟨((-2801, -3382, 5950), (6650,
    175, 3230), (-1618,
    6574, 2975)), 3, 4, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0376 : BasePool := (.node gPool3p59_pool59Part0374
    gPool3p59_pool59Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0377 : BasePool := (.node gPool3p59_pool59Part0373
    gPool3p59_pool59Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0378 : BasePool := (.node gPool3p59_pool59Part0370
    gPool3p59_pool59Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0379 : BasePool := (.node gPool3p59_pool59Part0363
    gPool3p59_pool59Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0380 : BasePool := (.node gPool3p59_pool59Part0348
    gPool3p59_pool59Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0381 : BasePool := (.node gPool3p59_pool59Part0317
    gPool3p59_pool59Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0382 : BasePool := (.leaf ⟨((-4945,
    -1442, -5306), (-4690, 4831, 3058), (2870, 5410, -4145)), 4, 5, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0383 : BasePool := (.leaf ⟨((2133,
    -6180, 3456), (-7044, -1485, 1692), (-720, -3780, -6315)), 0, 3, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0384 : BasePool := (.node gPool3p59_pool59Part0382
    gPool3p59_pool59Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0385 : BasePool := (.leaf ⟨((765, -7320, -720), (-6936,
    -477, -2520), (2448, 936, -6915)), 0, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0386 : BasePool := (.leaf ⟨((3915, 6180, -1080), (-5220,
    3915, 3480), (3480, -1080, 6435)), 0, 0, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0387 : BasePool := (.node gPool3p59_pool59Part0385
    gPool3p59_pool59Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0388 : BasePool := (.node gPool3p59_pool59Part0384
    gPool3p59_pool59Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0389 : BasePool := (.leaf ⟨((-6145, -3470, 2210), (-2470,
    -65, -6970), (3290, -6530, -1105)), 3, 0, 1,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0390 : BasePool := (.leaf ⟨((-4149, 5832, -1860), (-2232,
    651, 7020), (5700, 4500, 1395)), 0, 4, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0391 : BasePool := (.node gPool3p59_pool59Part0389
    gPool3p59_pool59Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0392 : BasePool := (.leaf ⟨((1073, 5510, 4814), (-5930,
    3505, -2690), (-4286, -3470, 4927)), 1, 2, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0393 : BasePool := (.leaf ⟨((7247, 230, 1454), (-1450,
    -145,
    7250), (254, -7390, -97)), 1, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0394 : BasePool := (.node gPool3p59_pool59Part0392
    gPool3p59_pool59Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0395 : BasePool := (.node gPool3p59_pool59Part0391
    gPool3p59_pool59Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0396 : BasePool := (.node gPool3p59_pool59Part0388
    gPool3p59_pool59Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0397 : BasePool := (.leaf ⟨((-625, 4730, -5650), (-7306,
    -1135, -142), (-958, 5570, 4769)),
    1, 3, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0398 : BasePool := (.leaf ⟨((-3857, -3074, -5510), (5726,
    1007, -4570), (2650, -6650, 1855)), 1,
    4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0399 : BasePool := (.node gPool3p59_pool59Part0397
    gPool3p59_pool59Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0400 : BasePool := (.leaf ⟨((-1615, 6698, -2686), (-2330,
    -3089, -6302), (-6830, -530, 2785)),
    1, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0401 : BasePool := (.leaf ⟨((6415, -3122, -1946), (-1330,
    1679, -7078), (3430, 6490, 895)), 1, 5,
    11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0402 : BasePool := (.node gPool3p59_pool59Part0400
    gPool3p59_pool59Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0403 : BasePool := (.node gPool3p59_pool59Part0399
    gPool3p59_pool59Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0404 : BasePool := (.leaf ⟨((-5425, -3850, -3230),
    (-4682,
    5599, 1190), (1826, 2918,
    -6545)), 2, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0405 : BasePool := (.leaf ⟨((2513, 5930, 3634), (-1610,
    4255, -5830), (-6766, 1190,
    2737)), 2, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0406 : BasePool := (.node gPool3p59_pool59Part0404
    gPool3p59_pool59Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0407 : BasePool := (.leaf ⟨((4145, 2870, 5410), (1450,
    5887,
    -4234), (-5950, 3434,
    2737)), 2, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0408 : BasePool := (.leaf ⟨((7297, -154, -1190), (154,
    -7153, 1870), (-1190, -1870,
    -7055)), 3, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0409 : BasePool := (.node gPool3p59_pool59Part0407
    gPool3p59_pool59Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0410 : BasePool := (.node gPool3p59_pool59Part0406
    gPool3p59_pool59Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0411 : BasePool := (.node gPool3p59_pool59Part0403
    gPool3p59_pool59Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0412 : BasePool := (.node gPool3p59_pool59Part0396
    gPool3p59_pool59Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0413 : BasePool := (.leaf ⟨((-673, -6986, 2330), (4886,
    1327, 5390), (-5510, 2030, 4495)), 3, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0414 : BasePool := (.leaf ⟨((-895, -670, -7310), (926,
    7295,
    -782), (7282, -1010, -799)), 2, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0415 : BasePool := (.node gPool3p59_pool59Part0413
    gPool3p59_pool59Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0416 : BasePool := (.leaf ⟨((-4415, 5930, -170), (1882,
    1601,
    6970), (5626, 4118, -2465)), 3, 1, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0417 : BasePool := (.leaf ⟨((3915, -4068, 4776), (5220,
    5235, 180),
    (-3480, 3276, 5643)), 0, 5, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0418 : BasePool := (.node gPool3p59_pool59Part0416
    gPool3p59_pool59Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0419 : BasePool := (.node gPool3p59_pool59Part0415
    gPool3p59_pool59Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0420 : BasePool := (.leaf ⟨((1519, 5858, -4250), (2590,
    -4495, -5270), (-6758, -406, -2975)), 3, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0421 : BasePool := (.leaf ⟨((-145, -5510, -4930), (3422,
    4321,
    -4930), (6554, -2378, 2465)), 3, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0422 : BasePool := (.node gPool3p59_pool59Part0420
    gPool3p59_pool59Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0423 : BasePool := (.leaf ⟨((2975, 238, -6766), (-50,
    7391,
    238), (6770, -50, 2975)), 3, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0424 : BasePool := (.leaf ⟨((5615, -2470, -4130), (4030,
    -1055, 6110),
    (-2630, -6890, 545)), 2, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0425 : BasePool := (.node gPool3p59_pool59Part0423
    gPool3p59_pool59Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0426 : BasePool := (.node gPool3p59_pool59Part0422
    gPool3p59_pool59Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0427 : BasePool := (.node gPool3p59_pool59Part0419
    gPool3p59_pool59Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0428 : BasePool := (.leaf ⟨((3213, 84, -6660),
    (-5100, -4725, -2520), (-4284, 5688, -1995)), 0, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0429 : BasePool := (.leaf ⟨((6915, 2520, 720), (2088,
    -6525, 2784), (1584, -2400, -6813)), 0, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0430 : BasePool := (.node gPool3p59_pool59Part0428
    gPool3p59_pool59Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0431 : BasePool := (.leaf ⟨((-6239, 3298, -2210),
    (-2210, -6305, -3170), (-3298, -2014, 6305)), 1, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0432 : BasePool := (.leaf ⟨((5263, 4690, -2234),
    (3010, -5345, -4130), (-4234, 2030, -5713)), 1, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0433 : BasePool := (.node gPool3p59_pool59Part0431
    gPool3p59_pool59Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0434 : BasePool := (.node gPool3p59_pool59Part0430
    gPool3p59_pool59Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0435 : BasePool := (.leaf ⟨((-5999,
    -3818, -2030), (230, 3185, -6670), (4318, -5474, -2465)), 1, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0436 : BasePool := (.leaf ⟨((1727, 86,
    -7190), (-5914, 4223, -1370), (4090, 6070, 1055)), 2, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0437 : BasePool := (.node gPool3p59_pool59Part0435
    gPool3p59_pool59Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0438 : BasePool := (.leaf ⟨((1777, 4786,
    -5350), (6914, -2623, -50), (-1930, -4990, -5105)), 2, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0439 : BasePool := (.leaf ⟨((5423, -2686,
    -4250), (-3886, 1727, -6050), (3190, 6670, -145)), 2, 1, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0440 : BasePool := (.node gPool3p59_pool59Part0438
    gPool3p59_pool59Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0441 : BasePool := (.node gPool3p59_pool59Part0437
    gPool3p59_pool59Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0442 : BasePool := (.node gPool3p59_pool59Part0434
    gPool3p59_pool59Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0443 : BasePool := (.node gPool3p59_pool59Part0427
    gPool3p59_pool59Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0444 : BasePool := (.node gPool3p59_pool59Part0412
    gPool3p59_pool59Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0445 : BasePool := (.leaf ⟨((5537, 4610, 1666), (-2290,
    4655, -5270), (-4334, 3430, 4913)), 2, 2,
    1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0446 : BasePool := (.leaf ⟨((5345, -3262, 3934), (-3010,
    2591, 6238), (-4130, -6110, 545)), 2, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0447 : BasePool := (.node gPool3p59_pool59Part0445
    gPool3p59_pool59Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0448 : BasePool := (.leaf ⟨((6545, 2890, -1870), (-682,
    -2849, -6790), (-3374, 6182, -2255)), 3, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0449 : BasePool := (.leaf ⟨((-4097, -5746, 2210), (4654,
    -1153, 5630), (-4030, 4510, 4255)), 4, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0450 : BasePool := (.node gPool3p59_pool59Part0448
    gPool3p59_pool59Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0451 : BasePool := (.node gPool3p59_pool59Part0447
    gPool3p59_pool59Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0452 : BasePool := (.leaf ⟨((2689, 6650, -1798), (-6698,
    2975, 986), (1610, 1270, 7105)), 4, 2, 12,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0453 : BasePool := (.leaf ⟨((-881, -7342, -70), (-6770,
    785,
    2870), (-2842, 406, -6815)), 4, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0454 : BasePool := (.node gPool3p59_pool59Part0452
    gPool3p59_pool59Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0455 : BasePool := (.leaf ⟨((-7183, 994, 1450), (706,
    7217,
    -1450), (-1610, -1270, -7105)), 4, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0456 : BasePool := (.leaf ⟨((-1105, 5950, -4250), (-1330,
    4063, 6034), (7190, 1666, 463)), 4, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0457 : BasePool := (.node gPool3p59_pool59Part0455
    gPool3p59_pool59Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0458 : BasePool := (.node gPool3p59_pool59Part0454
    gPool3p59_pool59Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0459 : BasePool := (.node gPool3p59_pool59Part0451
    gPool3p59_pool59Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0460 : BasePool := (.leaf ⟨((-1855, 1870, 6910), (7150,
    833,
    1694), (-350, 7106, -2017)), 4, 5, 2,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0461 : BasePool := (.leaf ⟨((2975, 6766, 238), (-6770,
    2975,
    50), (-50, -238, 7391)), 4, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0462 : BasePool := (.node gPool3p59_pool59Part0460
    gPool3p59_pool59Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0463 : BasePool := (.leaf ⟨((-3745, -6374, -182), (5270,
    -2975, -4250), (3590, -2282, 6049)), 4, 5, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0464 : BasePool := (.leaf ⟨((-5185, -170, -5270), (-3470,
    -5455, 3590), (-3970, 4990, 3745)), 4, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0465 : BasePool := (.node gPool3p59_pool59Part0463
    gPool3p59_pool59Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0466 : BasePool := (.node gPool3p59_pool59Part0462
    gPool3p59_pool59Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0467 : BasePool := (.leaf ⟨((-6579, 2028, 2700), (-1428,
    -7029, 1800), (3060, 1080, 6645)), 0, 1,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0468 : BasePool := (.leaf ⟨((1035, -5748, 4536), (-4020,
    -4275, -4500), (6120, -1836, -3723)), 0, 5, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0469 : BasePool := (.node gPool3p59_pool59Part0467
    gPool3p59_pool59Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0470 : BasePool := (.leaf ⟨((3051, -6720, -468), (-240,
    405,
    -7380), (6732, 3060, -51)), 0, 3, 9,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0471 : BasePool := (.leaf ⟨((6645, 972, 3096), (-180,
    7155,
    -1860), (-3240, 1596, 6453)), 0, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0472 : BasePool := (.node gPool3p59_pool59Part0470
    gPool3p59_pool59Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0473 : BasePool := (.node gPool3p59_pool59Part0469
    gPool3p59_pool59Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0474 : BasePool := (.node gPool3p59_pool59Part0466
    gPool3p59_pool59Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0475 : BasePool := (.node gPool3p59_pool59Part0459
    gPool3p59_pool59Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0476 : BasePool := (.leaf ⟨((-145, -1450, 7250), (2630,
    6767, 1406), (-6910, 2606,
    383)), 1, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0477 : BasePool := (.leaf ⟨((6895, -350, -2650), (-1870,
    4607, -5474), (1910, 5774, 4207)),
    2, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0478 : BasePool := (.node gPool3p59_pool59Part0476
    gPool3p59_pool59Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0479 : BasePool := (.leaf ⟨((7105, -2050, -50), (-1450,
    -4895, -5350), (1450, 5150,
    -5105)), 3, 0, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0480 : BasePool := (.leaf ⟨((1135, -5570, 4730), (142,
    -4769, -5650), (7306, 958, -625)),
    2, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0481 : BasePool := (.node gPool3p59_pool59Part0479
    gPool3p59_pool59Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0482 : BasePool := (.node gPool3p59_pool59Part0478
    gPool3p59_pool59Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0483 : BasePool := (.leaf ⟨((-3185, -4186, -5198), (230,
    -5825, 4550), (-6670,
    1798, 2639)), 3, 5, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0484 : BasePool := (.leaf ⟨((-7265, -994, 958), (1330,
    -6415, 3430), (370, 3542,
    6481)), 3, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0485 : BasePool := (.node gPool3p59_pool59Part0483
    gPool3p59_pool59Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0486 : BasePool := (.leaf ⟨((-6463, -2666, 2410), (-3466,
    3313, -5630), (950,
    -6050, -4145)), 4, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0487 : BasePool := (.leaf ⟨((-145, 3190, -6670), (638,
    -6641, -3190), (-7366, -638,
    -145)), 3, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0488 : BasePool := (.node gPool3p59_pool59Part0486
    gPool3p59_pool59Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0489 : BasePool := (.node gPool3p59_pool59Part0485
    gPool3p59_pool59Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0490 : BasePool := (.node gPool3p59_pool59Part0482
    gPool3p59_pool59Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0491 : BasePool := (.leaf ⟨((1395, 7260, 180), (-5700,
    981,
    4608),
    (4500, -1008, 5781)), 0, 5, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0492 : BasePool := (.leaf ⟨((-2273, 7030, -314), (-1450,
    -145, 7250), (6886,
    2290, 1423)), 1, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0493 : BasePool := (.node gPool3p59_pool59Part0491
    gPool3p59_pool59Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0494 : BasePool := (.leaf ⟨((4223, 4090, 4486), (-5990,
    3695, 2270), (-986,
    -4930, 5423)), 4, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0495 : BasePool := (.leaf ⟨((-2095, 6830, -1910), (6970,
    1615, -1870), (-1310,
    -2330, -6895)), 2, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0496 : BasePool := (.node gPool3p59_pool59Part0494
    gPool3p59_pool59Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0497 : BasePool := (.node gPool3p59_pool59Part0493
    gPool3p59_pool59Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0498 : BasePool := (.leaf ⟨((-463, 7190, -1666), (-4250,
    1105,
    5950), (6034, 1330, 4063)), 1, 3, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0499 : BasePool := (.leaf ⟨((1903, -4370, 5654), (-5150,
    -4895, -2050),
    (4954, -3410, -4303)), 2, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0500 : BasePool := (.node gPool3p59_pool59Part0498
    gPool3p59_pool59Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0501 : BasePool := (.leaf ⟨((-2639, -1798, 6670), (4970,
    4465,
    3170), (-4798, 5614, -385)), 3, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0502 : BasePool := (.leaf ⟨((145, -1450, -7250), (230,
    -7247, 1454),
    (-7390, -254, -97)), 3, 5, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0503 : BasePool := (.node gPool3p59_pool59Part0501
    gPool3p59_pool59Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0504 : BasePool := (.node gPool3p59_pool59Part0500
    gPool3p59_pool59Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0505 : BasePool := (.node gPool3p59_pool59Part0497
    gPool3p59_pool59Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0506 : BasePool := (.node gPool3p59_pool59Part0490
    gPool3p59_pool59Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0507 : BasePool := (.node gPool3p59_pool59Part0475
    gPool3p59_pool59Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0508 : BasePool := (.node gPool3p59_pool59Part0444
    gPool3p59_pool59Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0509 : BasePool := (.node gPool3p59_pool59Part0381
    gPool3p59_pool59Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p59_pool59Part0510 : BasePool := (.node gPool3p59_pool59Part0254
    gPool3p59_pool59Part0509)

/-- Generated certificate root. -/
noncomputable def pool59 : BasePool := gPool3p59_pool59Part0510

theorem pool59_ok : poolValid 17 29 dirs17 dirs29 pool59 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
