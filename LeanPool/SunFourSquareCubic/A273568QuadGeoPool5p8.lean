/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p8 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool8` for the quad geo pool5p8 case. -/
noncomputable abbrev gPool5p8_pool8_part_0000 : BasePool := (.leaf ⟨((-855, -1710, 6270), (-5130,
    -3705, -1710), (3990, -5130, -855)), 0, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0001 : BasePool := (.leaf ⟨((2185, 4370, -4370), (874,
    -4807,
    -4370), (-6118, 874, -2185)), 3, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0002 : BasePool := (.node gPool5p8_pool8_part_0000
    gPool5p8_pool8_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0003 : BasePool := (.leaf ⟨((-1219, 4508, -4600), (-92,
    4669,
    4600), (6440, 920, -805)), 1, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0004 : BasePool := (.leaf ⟨((475, -5320, 3800), (1976,
    -3515,
    -5168),
    (6232, 1520, 1349)), 4, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0005 : BasePool := (.node gPool5p8_pool8_part_0003
    gPool5p8_pool8_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0006 : BasePool := (.node gPool5p8_pool8_part_0002
    gPool5p8_pool8_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0007 : BasePool := (.leaf ⟨((-5465, -3470, 1030), (-2330,
    1945, -5810), (2770, -5210, -2855)), 1, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0008 : BasePool := (.leaf ⟨((-405, 4380, -4860), (6540,
    405,
    -180), (180, -4860, -4395)), 0, 0, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0009 : BasePool := (.node gPool5p8_pool8_part_0007
    gPool5p8_pool8_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0010 : BasePool := (.leaf ⟨((-5909, -988, 2660), (-380,
    6365,
    1520), (-2812, 1216, -5795)), 4, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0011 : BasePool := (.leaf ⟨((1945, 3470, -5210), (-2330,
    5465,
    2770),
    (5810, 1030, 2855)), 3, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0012 : BasePool := (.node gPool5p8_pool8_part_0010
    gPool5p8_pool8_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0013 : BasePool := (.node gPool5p8_pool8_part_0009
    gPool5p8_pool8_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0014 : BasePool := (.node gPool5p8_pool8_part_0006
    gPool5p8_pool8_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0015 : BasePool := (.leaf ⟨((5815, 2330, -1930), (1070,
    -5495, -3410), (-2830, 2710, -5255)), 4, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0016 : BasePool := (.leaf ⟨((3435, 180, -5580), (1980,
    -6165, 1020), (-5220, -2220, -3285)), 0, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0017 : BasePool := (.node gPool5p8_pool8_part_0015
    gPool5p8_pool8_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0018 : BasePool := (.leaf ⟨((2645, -2116, 5612),
    (-460, -6187, -2116), (5980, 460, -2645)), 1, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0019 : BasePool := (.leaf ⟨((805, -3128, 5704), (920,
    -5635, -3220), (6440, 1196, -253)), 1, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0020 : BasePool := (.node gPool5p8_pool8_part_0018
    gPool5p8_pool8_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0021 : BasePool := (.node gPool5p8_pool8_part_0017
    gPool5p8_pool8_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0022 : BasePool := (.leaf ⟨((4345, -4790,
    -1070), (-610, -1945, 6230), (-4870, -4030, -1735)), 1, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0023 : BasePool := (.leaf ⟨((3095, -310,
    -5770), (5410, 2455, 2770), (2030, -6070, 1415)), 1, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0024 : BasePool := (.node gPool5p8_pool8_part_0022
    gPool5p8_pool8_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0025 : BasePool := (.leaf ⟨((3305, -590,
    -5630), (1210, -6295, 1370), (-5530, -1730, -3065)), 4, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0026 : BasePool := (.leaf ⟨((2105, 5770,
    2290), (4670, -3065, 3430), (4090, 530, -5095)), 4, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0027 : BasePool := (.node gPool5p8_pool8_part_0025
    gPool5p8_pool8_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0028 : BasePool := (.node gPool5p8_pool8_part_0024
    gPool5p8_pool8_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0029 : BasePool := (.node gPool5p8_pool8_part_0021
    gPool5p8_pool8_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0030 : BasePool := (.node gPool5p8_pool8_part_0014
    gPool5p8_pool8_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0031 : BasePool := (.leaf ⟨((-6025, -2150, -1430), (1070,
    1225, -6350), (2350, -6070, -775)), 4, 0, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0032 : BasePool := (.leaf ⟨((-1557, 5124, -3780), (6300,
    675,
    -1680), (-924, -4032, -5085)), 0, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0033 : BasePool := (.node gPool5p8_pool8_part_0031
    gPool5p8_pool8_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0034 : BasePool := (.leaf ⟨((-5931, -708, -2700), (-1692,
    -4131, 4800), (-2220, 5040, 3555)), 0, 1, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0035 : BasePool := (.leaf ⟨((1437, -4716, -4320), (-3060,
    -4395, 3780), (-5616, 1188, -3165)), 0, 4, 5,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0036 : BasePool := (.node gPool5p8_pool8_part_0034
    gPool5p8_pool8_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0037 : BasePool := (.node gPool5p8_pool8_part_0033
    gPool5p8_pool8_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0038 : BasePool := (.leaf ⟨((-5691, -1512, 2880), (-1512,
    -3909, -5040), (2880, -5040,
    3045)), 0, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0039 : BasePool := (.leaf ⟨((-2855, 1030, -5810), (5830,
    -503,
    -2954), (-910, -6454,
    -697)), 1, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0040 : BasePool := (.node gPool5p8_pool8_part_0038
    gPool5p8_pool8_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0041 : BasePool := (.leaf ⟨((-3095, -4430, -3710), (-5410,
    743, 3626), (-2030,
    4774, -4007)), 1, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0042 : BasePool := (.leaf ⟨((3271, -4810, 3022), (-2522,
    1895,
    5746), (-5090,
    -4030, -905)), 3, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0043 : BasePool := (.node gPool5p8_pool8_part_0041
    gPool5p8_pool8_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0044 : BasePool := (.node gPool5p8_pool8_part_0040
    gPool5p8_pool8_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0045 : BasePool := (.node gPool5p8_pool8_part_0037
    gPool5p8_pool8_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0046 : BasePool := (.leaf ⟨((1625, -6050, 1930), (-5038,
    -2441, -3410), (3866, -638, -5255)), 4, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0047 : BasePool := (.leaf ⟨((5795, -380, -3040), (-380,
    6365,
    -1520), (3040, 1520, 5605)), 3, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0048 : BasePool := (.node gPool5p8_pool8_part_0046
    gPool5p8_pool8_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0049 : BasePool := (.leaf ⟨((855, -1710, 6270), (114, 6327,
    1710), (-6498, -114, 855)), 0, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0050 : BasePool := (.leaf ⟨((-453, -5760, 3096), (-2304,
    3045,
    5328),
    (-6120, -720, -2235)), 0, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0051 : BasePool := (.node gPool5p8_pool8_part_0049
    gPool5p8_pool8_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0052 : BasePool := (.node gPool5p8_pool8_part_0048
    gPool5p8_pool8_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0053 : BasePool := (.leaf ⟨((2645, -3956, 4508), (-5060,
    -4117, -644), (3220, -3220, -4715)), 3, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0054 : BasePool := (.leaf ⟨((-425, 1570, -6350), (-6250,
    -1975,
    -70), (-1930, 6050, 1625)), 1, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0055 : BasePool := (.node gPool5p8_pool8_part_0053
    gPool5p8_pool8_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0056 : BasePool := (.leaf ⟨((4825, -1570, -4150), (-250,
    6025,
    -2570), (4430, 2050, 4375)), 4, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0057 : BasePool := (.leaf ⟨((-789, 5580, -3348), (5580,
    -1155,
    -3240),
    (-3348, -3240, -4611)), 0, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0058 : BasePool := (.node gPool5p8_pool8_part_0056
    gPool5p8_pool8_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0059 : BasePool := (.node gPool5p8_pool8_part_0055
    gPool5p8_pool8_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0060 : BasePool := (.node gPool5p8_pool8_part_0052
    gPool5p8_pool8_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0061 : BasePool := (.node gPool5p8_pool8_part_0045
    gPool5p8_pool8_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0062 : BasePool := (.node gPool5p8_pool8_part_0030
    gPool5p8_pool8_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0063 : BasePool := (.leaf ⟨((-315,
    5880, -2880), (-4920, -2115, -3780), (-4320, 1980, 4515)), 0, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0064 : BasePool := (.leaf ⟨((5085,
    -1680, -3780), (1680, -4635, 4320), (-3780, -4320, -3165)), 0, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0065 : BasePool := (.node gPool5p8_pool8_part_0063
    gPool5p8_pool8_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0066 : BasePool := (.leaf ⟨((-2115, 1980, 5880), (-1668,
    -6165, 1476), (5976, -1020, 2493)), 0, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0067 : BasePool := (.leaf ⟨((5787, 1584, -2640), (2640,
    -5445,
    2520), (-1584, -3288, -5445)), 0, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0068 : BasePool := (.node gPool5p8_pool8_part_0066
    gPool5p8_pool8_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0069 : BasePool := (.node gPool5p8_pool8_part_0065
    gPool5p8_pool8_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0070 : BasePool := (.leaf ⟨((-765, -2988, 5784), (2220,
    5355,
    3060), (-6120, 2316, 387)), 0, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0071 : BasePool := (.leaf ⟨((-405, 6540, 180), (1260, -99,
    6432), (6420, 432, -1251)), 0, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0072 : BasePool := (.node gPool5p8_pool8_part_0070
    gPool5p8_pool8_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0073 : BasePool := (.leaf ⟨((-3305, -4310, 3670), (-278,
    -4121, -5090), (5654, -2722, 1895)), 1, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0074 : BasePool := (.leaf ⟨((1703, -1654, 6110), (-2854,
    5447,
    2270), (-5650, -3250, 695)), 1, 4, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0075 : BasePool := (.node gPool5p8_pool8_part_0073
    gPool5p8_pool8_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0076 : BasePool := (.node gPool5p8_pool8_part_0072
    gPool5p8_pool8_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0077 : BasePool := (.node gPool5p8_pool8_part_0069
    gPool5p8_pool8_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0078 : BasePool := (.leaf ⟨((5305, 3850, -50), (3850,
    -5303,
    154), (50, -154, -6553)), 1, 6,
    10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0079 : BasePool := (.leaf ⟨((2057, 5950, 1826), (5230,
    -2695,
    2890), (3374, 550, -5593)), 3, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0080 : BasePool := (.node gPool5p8_pool8_part_0078
    gPool5p8_pool8_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0081 : BasePool := (.leaf ⟨((1945, 5810, -2330), (-350,
    2537,
    6034), (6250, -1666, 1063)), 3, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0082 : BasePool := (.leaf ⟨((1175, -4550, 4570), (742,
    -4519,
    -4690), (6406, 1358, -295)), 4, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0083 : BasePool := (.node gPool5p8_pool8_part_0081
    gPool5p8_pool8_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0084 : BasePool := (.node gPool5p8_pool8_part_0080
    gPool5p8_pool8_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0085 : BasePool := (.leaf ⟨((2777, 4486, -3890), (5914,
    -2473,
    1370), (-530, -4090, -5095)), 4, 1, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0086 : BasePool := (.leaf ⟨((4535, -4670, -770), (-3886,
    -3065, -4298), (2702, 3430, -4889)), 4, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0087 : BasePool := (.node gPool5p8_pool8_part_0085
    gPool5p8_pool8_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0088 : BasePool := (.leaf ⟨((-1045, -380, -6460), (4180,
    -5035, -380), (-4940, -4180, 1045)), 3, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0089 : BasePool := (.leaf ⟨((-2115, -1980, 5880), (3780,
    4515,
    2880), (-4920, 4320, -315)), 0, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0090 : BasePool := (.node gPool5p8_pool8_part_0088
    gPool5p8_pool8_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0091 : BasePool := (.node gPool5p8_pool8_part_0087
    gPool5p8_pool8_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0092 : BasePool := (.node gPool5p8_pool8_part_0084
    gPool5p8_pool8_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0093 : BasePool := (.node gPool5p8_pool8_part_0077
    gPool5p8_pool8_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0094 : BasePool := (.leaf ⟨((-5795, 1520, 2660), (3040,
    2147,
    5396), (380, 6004,
    -2603)), 4, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0095 : BasePool := (.leaf ⟨((195, 5220, 3960), (2340, 3645,
    -4920), (-6120, 1560, -1755)),
    0, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0096 : BasePool := (.node gPool5p8_pool8_part_0094
    gPool5p8_pool8_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0097 : BasePool := (.leaf ⟨((1155, 5580, -3240), (5940,
    -2205,
    -1680), (-2520, -2640,
    -5445)), 0, 0, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0098 : BasePool := (.leaf ⟨((-253, -1196, -6440), (3220,
    -5635, 920), (-5704, -3128,
    805)), 4, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0099 : BasePool := (.node gPool5p8_pool8_part_0097
    gPool5p8_pool8_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0100 : BasePool := (.node gPool5p8_pool8_part_0096
    gPool5p8_pool8_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0101 : BasePool := (.leaf ⟨((-3325, 4180, -3800), (3116,
    5035,
    2812), (4712,
    -380, -4541)), 4, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0102 : BasePool := (.leaf ⟨((405, 3780, -5340), (-1260,
    -5205,
    -3780), (-6420, 1260,
    405)), 0, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0103 : BasePool := (.node gPool5p8_pool8_part_0101
    gPool5p8_pool8_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0104 : BasePool := (.leaf ⟨((-3045, -720, -5760), (-5040,
    3555, 2220), (2880, 5460,
    -2205)), 0, 0, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0105 : BasePool := (.leaf ⟨((1955, -92, 6256), (-5980,
    -1955,
    1840), (1840, -6256, -667)),
    4, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0106 : BasePool := (.node gPool5p8_pool8_part_0104
    gPool5p8_pool8_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0107 : BasePool := (.node gPool5p8_pool8_part_0103
    gPool5p8_pool8_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0108 : BasePool := (.node gPool5p8_pool8_part_0100
    gPool5p8_pool8_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0109 : BasePool := (.leaf ⟨((5335, 770, 3730), (1430, 5545,
    -3190), (-3530,
    3410, 4345)), 3, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0110 : BasePool := (.leaf ⟨((4105, -3010, -4130), (5110,
    2345,
    3370), (-70, -5330,
    3815)), 3, 0, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0111 : BasePool := (.node gPool5p8_pool8_part_0109
    gPool5p8_pool8_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0112 : BasePool := (.leaf ⟨((-2855, 4310, -4030), (910,
    4745,
    4430), (5830, 1370,
    -2665)), 4, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0113 : BasePool := (.leaf ⟨((-765, 4488, -4716), (-6120,
    -2115, -1020), (-2220, 4284,
    4437)), 0, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0114 : BasePool := (.node gPool5p8_pool8_part_0112
    gPool5p8_pool8_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0115 : BasePool := (.node gPool5p8_pool8_part_0111
    gPool5p8_pool8_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0116 : BasePool := (.leaf ⟨((6435, -384, -1188), (720,
    6237,
    1884), (1020,
    -1980, 6165)), 0, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0117 : BasePool := (.leaf ⟨((455, -2330, 6110), (6506,
    -455,
    -658), (658, 6110,
    2281)), 3, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0118 : BasePool := (.node gPool5p8_pool8_part_0116
    gPool5p8_pool8_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0119 : BasePool := (.leaf ⟨((1895, 3670, 5090), (1030,
    5063,
    -4034), (-6190, 1966,
    887)), 3, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0120 : BasePool := (.leaf ⟨((-185, 4970, -4270), (3766,
    -3415,
    -4138), (-5362, -2570,
    -2759)), 4, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0121 : BasePool := (.node gPool5p8_pool8_part_0119
    gPool5p8_pool8_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0122 : BasePool := (.node gPool5p8_pool8_part_0118
    gPool5p8_pool8_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0123 : BasePool := (.node gPool5p8_pool8_part_0115
    gPool5p8_pool8_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0124 : BasePool := (.node gPool5p8_pool8_part_0108
    gPool5p8_pool8_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0125 : BasePool := (.node gPool5p8_pool8_part_0093
    gPool5p8_pool8_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0126 : BasePool := (.node gPool5p8_pool8_part_0062
    gPool5p8_pool8_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0127 : BasePool := (.leaf ⟨((631, -842,
    -6470), (-4870, 4265, -1030), (4342, 4906, -215)), 1, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0128 : BasePool := (.leaf ⟨((-3833, -5306,
    350), (-2506, 2183, 5650), (-4690, 3170, -3305)), 2, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0129 : BasePool := (.node gPool5p8_pool8_part_0127
    gPool5p8_pool8_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0130 : BasePool := (.leaf ⟨((-2585, 5822,
    -1546), (1730, 2329, 5878), (5770, 1910, -2455)), 4, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0131 : BasePool := (.leaf ⟨((-2185, 4370, 4370),
    (4370, -2185, 4370), (4370, 4370, -2185)), 1, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0132 : BasePool := (.node gPool5p8_pool8_part_0130
    gPool5p8_pool8_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0133 : BasePool := (.node gPool5p8_pool8_part_0129
    gPool5p8_pool8_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0134 : BasePool := (.leaf ⟨((855, 5130,
    3990), (-3990, 3591, -3762), (-5130, -1938, 3591)), 0, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0135 : BasePool := (.leaf ⟨((-2875, -5888,
    -184), (-3680, 1955, -5060), (4600, -2116, -4163)), 3, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0136 : BasePool := (.node gPool5p8_pool8_part_0134
    gPool5p8_pool8_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0137 : BasePool := (.leaf ⟨((-6187, 460,
    -2116), (2116, 2645, -5612), (460, -5980, -2645)), 3, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0138 : BasePool := (.leaf ⟨((2755, -5320, -2660),
    (-5320, -893, -3724), (2660, 3724, -4693)), 3, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0139 : BasePool := (.node gPool5p8_pool8_part_0137
    gPool5p8_pool8_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0140 : BasePool := (.node gPool5p8_pool8_part_0136
    gPool5p8_pool8_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0141 : BasePool := (.node gPool5p8_pool8_part_0133
    gPool5p8_pool8_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0142 : BasePool := (.leaf ⟨((2755, 5852, 1064), (-2660,
    2261,
    -5548), (-5320, 1900, 3325)), 4, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0143 : BasePool := (.leaf ⟨((3165, -3780, -4320), (3780,
    5085,
    -1680), (4320, -1680, 4635)), 0, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0144 : BasePool := (.node gPool5p8_pool8_part_0142
    gPool5p8_pool8_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0145 : BasePool := (.leaf ⟨((1045, 3572, 5396), (-4940,
    3971,
    -1672), (-4180, -3800, 3325)), 4, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0146 : BasePool := (.leaf ⟨((3515, -1520, 5320), (1520,
    -5795,
    -2660), (5320, 2660, -2755)), 4, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0147 : BasePool := (.node gPool5p8_pool8_part_0145
    gPool5p8_pool8_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0148 : BasePool := (.node gPool5p8_pool8_part_0144
    gPool5p8_pool8_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0149 : BasePool := (.leaf ⟨((2205, 5580, 2640), (-5940,
    1155,
    2520), (1680, -3240, 5445)), 0, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0150 : BasePool := (.leaf ⟨((1045, 6460, 380), (-6308, 931,
    1520), (1444, -608, 6365)), 2, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0151 : BasePool := (.node gPool5p8_pool8_part_0149
    gPool5p8_pool8_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0152 : BasePool := (.leaf ⟨((5445, -3600, -600), (3600,
    5475,
    -180), (600, -180, 6525)), 0, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0153 : BasePool := (.leaf ⟨((-6075, 1680, 1800), (1680,
    -675,
    6300), (1800, 6300, 195)), 0, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0154 : BasePool := (.node gPool5p8_pool8_part_0152
    gPool5p8_pool8_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0155 : BasePool := (.node gPool5p8_pool8_part_0151
    gPool5p8_pool8_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0156 : BasePool := (.node gPool5p8_pool8_part_0148
    gPool5p8_pool8_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0157 : BasePool := (.node gPool5p8_pool8_part_0141
    gPool5p8_pool8_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0158 : BasePool := (.leaf ⟨((-675, 1680, 6300), (1680,
    -6075,
    1800), (6300, 1800, 195)), 0, 0, 10,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0159 : BasePool := (.leaf ⟨((-765, 6120, -2220), (1080,
    -2085,
    -6120), (-6420, -1080, -765)), 0, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0160 : BasePool := (.node gPool5p8_pool8_part_0158
    gPool5p8_pool8_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0161 : BasePool := (.leaf ⟨((-5795, 3040, 380), (2128,
    4579,
    -4180), (-2204, -3572, -5035)), 2, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0162 : BasePool := (.leaf ⟨((3173, -4864, 3040), (4864,
    4123,
    1520), (-3040, 1520, 5605)), 2, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0163 : BasePool := (.node gPool5p8_pool8_part_0161
    gPool5p8_pool8_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0164 : BasePool := (.node gPool5p8_pool8_part_0160
    gPool5p8_pool8_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0165 : BasePool := (.leaf ⟨((195, -3960, 5220), (6120,
    -1755,
    -1560), (2340, 4920, 3645)), 0, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0166 : BasePool := (.leaf ⟨((-1755, 6120, 1560), (-3960,
    195,
    -5220), (-4920, -2340, 3645)), 0, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0167 : BasePool := (.node gPool5p8_pool8_part_0165
    gPool5p8_pool8_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0168 : BasePool := (.leaf ⟨((4055, 4150, 3050), (5150,
    -3305,
    -2350), (50, 3850, -5305)), 3, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0169 : BasePool := (.leaf ⟨((5465, -2330, -2770), (3470,
    1945,
    5210), (-1030, -5810, 2855)), 3, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0170 : BasePool := (.node gPool5p8_pool8_part_0168
    gPool5p8_pool8_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0171 : BasePool := (.node gPool5p8_pool8_part_0167
    gPool5p8_pool8_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0172 : BasePool := (.node gPool5p8_pool8_part_0164
    gPool5p8_pool8_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0173 : BasePool := (.leaf ⟨((1225, -6070, -2150), (-6350,
    -775, -1430), (1070, 2350,
    -6025)), 3, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0174 : BasePool := (.leaf ⟨((55, 5090, 4130), (6410, -905,
    1030), (1370, 4030, -4985)), 4,
    0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0175 : BasePool := (.node gPool5p8_pool8_part_0173
    gPool5p8_pool8_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0176 : BasePool := (.leaf ⟨((-3415, -4970, -2570), (-5570,
    3305, 1010), (530, 2710, -5945)),
    4, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0177 : BasePool := (.leaf ⟨((-3065, 4670, -3430), (5770,
    2105,
    -2290), (-530, -4090, -5095)), 4, 0,
    13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0178 : BasePool := (.node gPool5p8_pool8_part_0176
    gPool5p8_pool8_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0179 : BasePool := (.node gPool5p8_pool8_part_0175
    gPool5p8_pool8_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0180 : BasePool := (.leaf ⟨((-1155, 6408, -756), (-2520,
    -1155, -5940), (-5940, -756,
    2667)), 0, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0181 : BasePool := (.leaf ⟨((3305, -1730, 5390), (4730,
    -2585,
    -3730), (3110, 5770, -55)),
    3, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0182 : BasePool := (.node gPool5p8_pool8_part_0180
    gPool5p8_pool8_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0183 : BasePool := (.leaf ⟨((6265, -1870, -470), (-1030,
    -1895, -6190), (1630, 5990,
    -2105)), 3, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0184 : BasePool := (.leaf ⟨((4345, -610, 4870), (-4790,
    -1945,
    4030), (1070, -6230,
    -1735)), 3, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0185 : BasePool := (.node gPool5p8_pool8_part_0183
    gPool5p8_pool8_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0186 : BasePool := (.node gPool5p8_pool8_part_0182
    gPool5p8_pool8_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0187 : BasePool := (.node gPool5p8_pool8_part_0179
    gPool5p8_pool8_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0188 : BasePool := (.node gPool5p8_pool8_part_0172
    gPool5p8_pool8_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0189 : BasePool := (.node gPool5p8_pool8_part_0157
    gPool5p8_pool8_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0190 : BasePool := (.leaf ⟨((-5815, -1070, 2830),
    (-2330, 5495, -2710), (-1930, -3410, -5255)), 4, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0191 : BasePool := (.leaf ⟨((1225, 6350, 1070),
    (6070, -775, -2350), (-2150, 1430, -6025)), 4, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0192 : BasePool := (.node gPool5p8_pool8_part_0190
    gPool5p8_pool8_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0193 : BasePool := (.leaf ⟨((-2085, 1080,
    6120), (4536, 4677, 720), (-4248, 4464, -2235)), 0, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0194 : BasePool := (.leaf ⟨((-789, -3348, -5580),
    (-3348, -4611, 3240), (-5580, 3240, -1155)), 0, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0195 : BasePool := (.node gPool5p8_pool8_part_0193
    gPool5p8_pool8_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0196 : BasePool := (.node gPool5p8_pool8_part_0192
    gPool5p8_pool8_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0197 : BasePool := (.leaf ⟨((-4515,
    -1296, 4572), (4320, -3747, 3204), (1980, 5220, 3435)), 0, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0198 : BasePool := (.leaf ⟨((-2085, 4536,
    -4248), (1080, 4677, 4464), (6120, 720, -2235)), 0, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0199 : BasePool := (.node gPool5p8_pool8_part_0197
    gPool5p8_pool8_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0200 : BasePool := (.leaf ⟨((195, 3960,
    5220), (-6120, -1755, 1560), (2340, -4920, 3645)), 0, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0201 : BasePool := (.leaf ⟨((3645, -1080, -5340),
    (3240, 5595, 1080), (4380, -3240, 3645)), 0, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0202 : BasePool := (.node gPool5p8_pool8_part_0200
    gPool5p8_pool8_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0203 : BasePool := (.node gPool5p8_pool8_part_0199
    gPool5p8_pool8_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0204 : BasePool := (.node gPool5p8_pool8_part_0196
    gPool5p8_pool8_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0205 : BasePool := (.leaf ⟨((2935, -3170, -4930), (-3670,
    3305, -4310), (4570, 4690, -295)), 2, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0206 : BasePool := (.leaf ⟨((2455, 4990, 3470), (-5210,
    3655,
    -1570), (-3130, -2170, 5335)), 2, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0207 : BasePool := (.node gPool5p8_pool8_part_0205
    gPool5p8_pool8_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0208 : BasePool := (.leaf ⟨((-6025, 2350, 1070), (-1430,
    -775,
    -6350), (-2150, -6070, 1225)), 3, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0209 : BasePool := (.leaf ⟨((-55, 5950, -2750), (-6550, 55,
    250), (250, 2750, 5945)), 4, 0, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0210 : BasePool := (.node gPool5p8_pool8_part_0208
    gPool5p8_pool8_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0211 : BasePool := (.node gPool5p8_pool8_part_0207
    gPool5p8_pool8_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0212 : BasePool := (.leaf ⟨((1755, -3960, 4920), (2424,
    -4293,
    -4320), (5832, 2976, 315)), 0, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0213 : BasePool := (.leaf ⟨((-747, 6204, -1980), (-1980,
    -2115, -5880), (-6204, -72, 2115)), 0, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0214 : BasePool := (.node gPool5p8_pool8_part_0212
    gPool5p8_pool8_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0215 : BasePool := (.leaf ⟨((5787, -1584, -2640), (-2640,
    -5445, -2520), (-1584, 3288, -5445)), 0, 1, 18,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0216 : BasePool := (.leaf ⟨((5931, -2220, -1692), (2700,
    3555,
    4800), (-708, -5040, 4131)), 0, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0217 : BasePool := (.node gPool5p8_pool8_part_0215
    gPool5p8_pool8_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0218 : BasePool := (.node gPool5p8_pool8_part_0214
    gPool5p8_pool8_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0219 : BasePool := (.node gPool5p8_pool8_part_0211
    gPool5p8_pool8_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0220 : BasePool := (.node gPool5p8_pool8_part_0204
    gPool5p8_pool8_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0221 : BasePool := (.leaf ⟨((5157, -3240, -2424), (3624,
    5445,
    432), (1800, -1680,
    6075)), 0, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0222 : BasePool := (.leaf ⟨((-315, -5880, 2880), (6408,
    315,
    1344), (-1344, 2880, 5733)),
    0, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0223 : BasePool := (.node gPool5p8_pool8_part_0221
    gPool5p8_pool8_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0224 : BasePool := (.leaf ⟨((4221, -3240, 3828), (-4920,
    -3645, 2340), (972, -4380,
    -4779)), 0, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0225 : BasePool := (.leaf ⟨((2493, -3240, 5124), (3624,
    -3645,
    -4068), (4860, 4380, 405)),
    0, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0226 : BasePool := (.node gPool5p8_pool8_part_0224
    gPool5p8_pool8_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0227 : BasePool := (.node gPool5p8_pool8_part_0223
    gPool5p8_pool8_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0228 : BasePool := (.leaf ⟨((405, 180, 6540), (-588, -6525,
    216), (6516, -600,
    -387)), 0, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0229 : BasePool := (.leaf ⟨((1917, 6120, -1356), (-2856,
    2115,
    5508), (5580, -1020,
    3285)), 0, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0230 : BasePool := (.node gPool5p8_pool8_part_0228
    gPool5p8_pool8_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0231 : BasePool := (.leaf ⟨((-4059, 2520, -4488), (600,
    -5445,
    -3600), (-5112,
    -2640, 3141)), 0, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0232 : BasePool := (.leaf ⟨((3429, -4272, 3600), (-5328,
    -3771, 600), (1680, -3240,
    -5445)), 0, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0233 : BasePool := (.node gPool5p8_pool8_part_0231
    gPool5p8_pool8_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0234 : BasePool := (.node gPool5p8_pool8_part_0230
    gPool5p8_pool8_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0235 : BasePool := (.node gPool5p8_pool8_part_0227
    gPool5p8_pool8_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0236 : BasePool := (.leaf ⟨((4611, -3348, -3240), (-3348,
    789,
    -5580), (3240, 5580, -1155)), 0, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0237 : BasePool := (.leaf ⟨((-3435, 3492, 4356), (-5220,
    -195,
    -3960), (-1980, -5544, 2883)), 0, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0238 : BasePool := (.node gPool5p8_pool8_part_0236
    gPool5p8_pool8_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0239 : BasePool := (.leaf ⟨((5355, 3780, 60), (60, -189,
    6552), (3780, -5352, -189)), 0, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0240 : BasePool := (.leaf ⟨((405, -4068, 5124), (-4380,
    3645,
    3240),
    (-4860, -3624, -2493)), 0, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0241 : BasePool := (.node gPool5p8_pool8_part_0239
    gPool5p8_pool8_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0242 : BasePool := (.node gPool5p8_pool8_part_0238
    gPool5p8_pool8_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0243 : BasePool := (.leaf ⟨((-315, 6528, -504), (2880,
    -315, -5880), (-5880, -504, -2853)), 0, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0244 : BasePool := (.leaf ⟨((-405, 3780, -5340), (4380,
    4131,
    2592), (4860, -3408, -2781)), 0, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0245 : BasePool := (.node gPool5p8_pool8_part_0243
    gPool5p8_pool8_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0246 : BasePool := (.leaf ⟨((-765, 6228, 1896), (-6420,
    -405,
    -1260), (-1080, -2004, 6147)), 0, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0247 : BasePool := (.leaf ⟨((-1155, -6264, -1548), (-3240,
    1923,
    -5364), (5580, -180, -3435)), 0, 6, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0248 : BasePool := (.node gPool5p8_pool8_part_0246
    gPool5p8_pool8_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0249 : BasePool := (.node gPool5p8_pool8_part_0245
    gPool5p8_pool8_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0250 : BasePool := (.node gPool5p8_pool8_part_0242
    gPool5p8_pool8_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0251 : BasePool := (.node gPool5p8_pool8_part_0235
    gPool5p8_pool8_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0252 : BasePool := (.node gPool5p8_pool8_part_0220
    gPool5p8_pool8_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0253 : BasePool := (.node gPool5p8_pool8_part_0189
    gPool5p8_pool8_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0254 : BasePool := (.node gPool5p8_pool8_part_0126
    gPool5p8_pool8_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0255 : BasePool := (.leaf ⟨((-2105, -5990, -1630), (-3338,
    -359, 5630), (-5234, 2638, -2935)), 2, 1, 3,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0256 : BasePool := (.leaf ⟨((-6215, 1570, 1370), (-1342,
    281,
    -6410), (-1594, -6358, 55)), 2, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0257 : BasePool := (.node gPool5p8_pool8_part_0255
    gPool5p8_pool8_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0258 : BasePool := (.leaf ⟨((-5977, 86, -2690), (-2186,
    -3977,
    4730), (-1570, 5210, 3655)), 2, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0259 : BasePool := (.leaf ⟨((6343, -674, -1510), (926,
    6407,
    1030), (1370, -1210, 6295)), 2, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0260 : BasePool := (.node gPool5p8_pool8_part_0258
    gPool5p8_pool8_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0261 : BasePool := (.node gPool5p8_pool8_part_0257
    gPool5p8_pool8_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0262 : BasePool := (.leaf ⟨((-1945, -6046, -1622), (3470,
    -2455, 4990), (-5210, 622, 3929)), 2, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0263 : BasePool := (.leaf ⟨((-3481, 1030, -5458), (-5542,
    -215, 3494), (370, 6470, 985)), 3, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0264 : BasePool := (.node gPool5p8_pool8_part_0262
    gPool5p8_pool8_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0265 : BasePool := (.leaf ⟨((-6263, 1850, -566), (-790,
    -695,
    6470), (1766, 6250, 887)), 3, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0266 : BasePool := (.leaf ⟨((1049, -6470, -82), (6218, 985,
    1826), (-1790, -370, 6295)), 3, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0267 : BasePool := (.node gPool5p8_pool8_part_0265
    gPool5p8_pool8_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0268 : BasePool := (.node gPool5p8_pool8_part_0264
    gPool5p8_pool8_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0269 : BasePool := (.node gPool5p8_pool8_part_0261
    gPool5p8_pool8_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0270 : BasePool := (.leaf ⟨((5623, -3214, -1010), (2414,
    2473,
    5570), (-2350, -5150, 3305)), 3, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0271 : BasePool := (.leaf ⟨((775, -4222, 4954), (-2350,
    4471,
    4178), (-6070, -2270, -985)), 3, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0272 : BasePool := (.node gPool5p8_pool8_part_0270
    gPool5p8_pool8_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0273 : BasePool := (.leaf ⟨((-2585, -4846, -3578), (-3730,
    4345, -3190), (4730, 778, -4471)), 3, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0274 : BasePool := (.leaf ⟨((-455, -3490, 5530), (4430,
    3913,
    2834), (-4810, 3934, 2087)), 3, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0275 : BasePool := (.node gPool5p8_pool8_part_0273
    gPool5p8_pool8_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0276 : BasePool := (.node gPool5p8_pool8_part_0272
    gPool5p8_pool8_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0277 : BasePool := (.leaf ⟨((-3625, 5458, 194), (2350,
    1769,
    -5858), (-4930, -3170, -2935)), 3, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0278 : BasePool := (.leaf ⟨((-5945, -2050, -1850), (2750,
    -4793, -3526), (-250, -3974, 5207)), 3, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0279 : BasePool := (.node gPool5p8_pool8_part_0277
    gPool5p8_pool8_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0280 : BasePool := (.leaf ⟨((-6185, 1358, -1694), (2030,
    5431,
    -3058), (770, -3410, -5545)), 3, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0281 : BasePool := (.leaf ⟨((4105, -4690, -2030), (4690,
    2423,
    3886), (-2030, -3886, 4873)), 3, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0282 : BasePool := (.node gPool5p8_pool8_part_0280
    gPool5p8_pool8_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0283 : BasePool := (.node gPool5p8_pool8_part_0279
    gPool5p8_pool8_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0284 : BasePool := (.node gPool5p8_pool8_part_0276
    gPool5p8_pool8_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0285 : BasePool := (.node gPool5p8_pool8_part_0269
    gPool5p8_pool8_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0286 : BasePool := (.leaf ⟨((-2567, 5294, -2890), (706,
    3383,
    5570), (5990, 1870,
    -1895)), 4, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0287 : BasePool := (.leaf ⟨((-3143, 5726, -550), (-5426,
    -2743, 2450), (1910, 1630, 6055)),
    4, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0288 : BasePool := (.node gPool5p8_pool8_part_0286
    gPool5p8_pool8_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0289 : BasePool := (.leaf ⟨((-2665, 4030, -4430), (2402,
    5161,
    3250), (5486, -302,
    -3575)), 4, 1, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0290 : BasePool := (.leaf ⟨((-2809, -5762, -1370), (2290,
    -2455, 5630), (-5462, 1934,
    3065)), 4, 1, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0291 : BasePool := (.node gPool5p8_pool8_part_0289
    gPool5p8_pool8_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0292 : BasePool := (.node gPool5p8_pool8_part_0288
    gPool5p8_pool8_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0293 : BasePool := (.leaf ⟨((71, -6050, -2522), (5122,
    1625,
    -3754),
    (4090, -1930, 4745)), 4, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0294 : BasePool := (.leaf ⟨((-4999, 4030, 1318), (2882,
    1735,
    5626), (3110,
    4870, -3095)), 4, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0295 : BasePool := (.node gPool5p8_pool8_part_0293
    gPool5p8_pool8_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0296 : BasePool := (.leaf ⟨((3529, -1630, -5278), (1778,
    6265,
    -746), (5230,
    -1030, 3815)), 4, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0297 : BasePool := (.leaf ⟨((-4345, 2830, -4010), (-3886,
    -5255, 502), (-2998, 2710,
    5161)), 4, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0298 : BasePool := (.node gPool5p8_pool8_part_0296
    gPool5p8_pool8_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0299 : BasePool := (.node gPool5p8_pool8_part_0295
    gPool5p8_pool8_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0300 : BasePool := (.node gPool5p8_pool8_part_0292
    gPool5p8_pool8_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0301 : BasePool := (.leaf ⟨((-4345, -4730, -1310), (4906,
    -4135,
    -1342), (142, -1870, 6281)), 4, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0302 : BasePool := (.leaf ⟨((3689, -1802, 5110), (-470,
    -6265,
    -1870), (5398, 686, -3655)), 4, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0303 : BasePool := (.node gPool5p8_pool8_part_0301
    gPool5p8_pool8_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0304 : BasePool := (.leaf ⟨((-841, -5762, 3010), (3010,
    2345,
    5330), (-5762, 2066, 2345)), 4, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0305 : BasePool := (.leaf ⟨((-5593, 574, 3370), (-3326,
    -2407,
    -5110),
    (790, -6070, 2345)), 4, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0306 : BasePool := (.node gPool5p8_pool8_part_0304
    gPool5p8_pool8_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0307 : BasePool := (.node gPool5p8_pool8_part_0303
    gPool5p8_pool8_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0308 : BasePool := (.leaf ⟨((-4265, 3746, 3278), (4430,
    4825,
    250), (-2270, 2378, -5671)), 4, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0309 : BasePool := (.leaf ⟨((5705, -2510, -2030), (-3170,
    -3577,
    -4486), (610, 4886, -4327)), 4, 5, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0310 : BasePool := (.node gPool5p8_pool8_part_0308
    gPool5p8_pool8_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0311 : BasePool := (.leaf ⟨((-905, 4670, -4510), (5090,
    3337,
    2434), (4030, -3166, -4087)), 4, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0312 : BasePool := (.leaf ⟨((-5335, 142, -3806), (3470,
    -2519,
    -4958), (-1570, -6050, 1975)), 4, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0313 : BasePool := (.node gPool5p8_pool8_part_0311
    gPool5p8_pool8_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0314 : BasePool := (.node gPool5p8_pool8_part_0310
    gPool5p8_pool8_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0315 : BasePool := (.node gPool5p8_pool8_part_0307
    gPool5p8_pool8_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0316 : BasePool := (.node gPool5p8_pool8_part_0300
    gPool5p8_pool8_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0317 : BasePool := (.node gPool5p8_pool8_part_0285
    gPool5p8_pool8_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0318 : BasePool := (.leaf ⟨((-4055, 5150, 50), (50, 103,
    -6554), (-5150, -4054, -103)), 4, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0319 : BasePool := (.leaf ⟨((6055,
    1910, -1630), (550, 3143, 5726), (2450, -5426, 2743)), 4, 6, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0320 : BasePool := (.node gPool5p8_pool8_part_0318
    gPool5p8_pool8_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0321 : BasePool := (.leaf ⟨((-345,
    -6210, 2070), (-6210, -345, -2070), (2070, -2070, -5865)), 0, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0322 : BasePool := (.leaf ⟨((2185, -4370,
    4370), (6118, 2185, -874), (-874, 4370, 4807)), 2, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0323 : BasePool := (.node gPool5p8_pool8_part_0321
    gPool5p8_pool8_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0324 : BasePool := (.node gPool5p8_pool8_part_0320
    gPool5p8_pool8_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0325 : BasePool := (.leaf ⟨((2875,
    -4600, -3680), (4600, -805, 4600), (-3680, -4600, 2875)), 3, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0326 : BasePool := (.leaf ⟨((-475, 5320,
    -3800), (3800, 3325, 4180), (5320, -1900, -3325)), 4, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0327 : BasePool := (.node gPool5p8_pool8_part_0325
    gPool5p8_pool8_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0328 : BasePool := (.leaf ⟨((855, 6042,
    2394), (-5130, -855, 3990), (3990, -2394, 4617)), 0, 6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0329 : BasePool := (.leaf ⟨((-855, -6270, -1710),
    (-3990, -855, 5130), (-5130, 1710, -3705)), 0, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0330 : BasePool := (.node gPool5p8_pool8_part_0328
    gPool5p8_pool8_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0331 : BasePool := (.node gPool5p8_pool8_part_0327
    gPool5p8_pool8_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0332 : BasePool := (.node gPool5p8_pool8_part_0324
    gPool5p8_pool8_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0333 : BasePool := (.leaf ⟨((-1881, 342, 6270), (-6042,
    -1881,
    -1710), (1710, -6270, 855)), 0, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0334 : BasePool := (.leaf ⟨((-855, 3990, -5130), (-2394,
    4617,
    3990), (6042, 2394, 855)), 0, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0335 : BasePool := (.node gPool5p8_pool8_part_0333
    gPool5p8_pool8_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0336 : BasePool := (.leaf ⟨((-5605, 3040, -1520), (-608,
    -3781, -5320), (-3344, -4408, 3515)), 4, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0337 : BasePool := (.leaf ⟨((-3065, -5770, -530), (-4670,
    2105, 4090), (-3430, 2290, -5095)), 3, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0338 : BasePool := (.node gPool5p8_pool8_part_0336
    gPool5p8_pool8_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0339 : BasePool := (.node gPool5p8_pool8_part_0335
    gPool5p8_pool8_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0340 : BasePool := (.leaf ⟨((-1735, -6230, -1070), (4030,
    -1945, 4790), (-4870, 610, 4345)), 4, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0341 : BasePool := (.leaf ⟨((-805, -4600, 4600), (920,
    -4669,
    -4508), (6440, 92, 1219)), 2, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0342 : BasePool := (.node gPool5p8_pool8_part_0340
    gPool5p8_pool8_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0343 : BasePool := (.leaf ⟨((-4265, 2270, 4430), (-1030,
    5305,
    -3710), (-4870, -3110, -3095)), 4, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0344 : BasePool := (.leaf ⟨((-3165, -4320, -3780), (-4320,
    4635, -1680), (3780, 1680, -5085)), 0, 0, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0345 : BasePool := (.node gPool5p8_pool8_part_0343
    gPool5p8_pool8_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0346 : BasePool := (.node gPool5p8_pool8_part_0342
    gPool5p8_pool8_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0347 : BasePool := (.node gPool5p8_pool8_part_0339
    gPool5p8_pool8_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0348 : BasePool := (.node gPool5p8_pool8_part_0332
    gPool5p8_pool8_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0349 : BasePool := (.leaf ⟨((3173, 4864, 3040), (-4864,
    4123,
    -1520), (-3040, -1520,
    5605)), 4, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0350 : BasePool := (.leaf ⟨((4579, -4180, -2128), (-3572,
    -5035, 2204), (-3040, -380,
    -5795)), 4, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0351 : BasePool := (.node gPool5p8_pool8_part_0349
    gPool5p8_pool8_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0352 : BasePool := (.leaf ⟨((3781, -4408, -3040), (5320,
    3515,
    1520), (608, -3344,
    5605)), 4, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0353 : BasePool := (.leaf ⟨((4825, -250, -4430), (1570,
    -6025,
    2050), (-4150, -2570,
    -4375)), 3, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0354 : BasePool := (.node gPool5p8_pool8_part_0352
    gPool5p8_pool8_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0355 : BasePool := (.node gPool5p8_pool8_part_0351
    gPool5p8_pool8_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0356 : BasePool := (.leaf ⟨((-185, 4970, -4270), (2030,
    4105,
    4690),
    (6230, -1190, -1655)), 4, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0357 : BasePool := (.leaf ⟨((-3051, -5220, -2532), (5340,
    -3645, 1080),
    (-2268, -1560, 5949)), 0, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0358 : BasePool := (.node gPool5p8_pool8_part_0356
    gPool5p8_pool8_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0359 : BasePool := (.leaf ⟨((2085, -4248, 4536), (-6120,
    -2235,
    720), (1080, -4464, -4677)), 0, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0360 : BasePool := (.leaf ⟨((765, -5448, 3564), (1080,
    3645,
    5340),
    (-6420, -36, 1323)), 0, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0361 : BasePool := (.node gPool5p8_pool8_part_0359
    gPool5p8_pool8_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0362 : BasePool := (.node gPool5p8_pool8_part_0358
    gPool5p8_pool8_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0363 : BasePool := (.node gPool5p8_pool8_part_0355
    gPool5p8_pool8_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0364 : BasePool := (.leaf ⟨((2205, 5760, 2220), (2640,
    1251, -5868), (-5580, 2868, -1899)), 0, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0365 : BasePool := (.leaf ⟨((-3645, -5448, -36), (-1080,
    765,
    -6420), (5340, -3564, -1323)), 0, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0366 : BasePool := (.node gPool5p8_pool8_part_0364
    gPool5p8_pool8_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0367 : BasePool := (.leaf ⟨((-1155, -5580, 3240), (-5580,
    -789, -3348), (3240, -3348, -4611)), 0, 6, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0368 : BasePool := (.leaf ⟨((-6265, -686, 1802), (1870,
    -3655, 5110), (470, 5398, 3689)), 3, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0369 : BasePool := (.node gPool5p8_pool8_part_0367
    gPool5p8_pool8_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0370 : BasePool := (.node gPool5p8_pool8_part_0366
    gPool5p8_pool8_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0371 : BasePool := (.leaf ⟨((2855, -5210, -2770),
    (4310, 3943, -2974), (4030, -526, 5143)), 3, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0372 : BasePool := (.leaf ⟨((-3527, 2414, 4970), (-2414,
    -5977, 1190), (4970, -1190, 4105)), 4, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0373 : BasePool := (.node gPool5p8_pool8_part_0371
    gPool5p8_pool8_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0374 : BasePool := (.leaf ⟨((-6055, 2050, 1450),
    (2510, 5047, 3346), (-70, 3646, -5447)), 4, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0375 : BasePool := (.leaf ⟨((2105, -4898, 3814), (6190,
    1961, -898), (-470, 3890, 5255)), 4, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0376 : BasePool := (.node gPool5p8_pool8_part_0374
    gPool5p8_pool8_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0377 : BasePool := (.node gPool5p8_pool8_part_0373
    gPool5p8_pool8_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0378 : BasePool := (.node gPool5p8_pool8_part_0370
    gPool5p8_pool8_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0379 : BasePool := (.node gPool5p8_pool8_part_0363
    gPool5p8_pool8_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0380 : BasePool := (.node gPool5p8_pool8_part_0348
    gPool5p8_pool8_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0381 : BasePool := (.node gPool5p8_pool8_part_0317
    gPool5p8_pool8_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0382 : BasePool := (.leaf ⟨((455, 6430, -1190), (6110, 7,
    2374), (2330, -1274, -5993)), 4, 6, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0383 : BasePool := (.leaf ⟨((-4807, -4370, 874), (874,
    -2185,
    -6118), (4370, -4370, 2185)), 4, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0384 : BasePool := (.node gPool5p8_pool8_part_0382
    gPool5p8_pool8_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0385 : BasePool := (.leaf ⟨((-5405, 460, -3680), (3220,
    -2645,
    -5060), (-1840, -5980, 1955)), 1, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0386 : BasePool := (.leaf ⟨((-805, -4600, 4600), (4600,
    2875,
    3680), (-4600, 3680, 2875)), 2, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0387 : BasePool := (.node gPool5p8_pool8_part_0385
    gPool5p8_pool8_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0388 : BasePool := (.node gPool5p8_pool8_part_0384
    gPool5p8_pool8_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0389 : BasePool := (.leaf ⟨((1955, 5060, -3680), (-5980,
    2645,
    460), (1840, 3220, 5405)), 2, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0390 : BasePool := (.leaf ⟨((-805, -920, 6440), (6440, 805,
    920), (-920, 6440, 805)), 3, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0391 : BasePool := (.node gPool5p8_pool8_part_0389
    gPool5p8_pool8_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0392 : BasePool := (.leaf ⟨((-5175, -3450, -2070), (4002,
    -4761, -2070), (-414, -2898, 5865)), 0, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0393 : BasePool := (.leaf ⟨((-5175, 3726, 1518), (-2070,
    -345,
    -6210), (-3450, -5382, 1449)), 0, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0394 : BasePool := (.node gPool5p8_pool8_part_0392
    gPool5p8_pool8_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0395 : BasePool := (.node gPool5p8_pool8_part_0391
    gPool5p8_pool8_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0396 : BasePool := (.node gPool5p8_pool8_part_0388
    gPool5p8_pool8_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0397 : BasePool := (.leaf ⟨((345, 3726, -5382), (2070,
    -5175,
    -3450), (-6210, -1518,
    -1449)), 0, 5, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0398 : BasePool := (.leaf ⟨((4761, -2070, -4002), (2898,
    5865,
    414), (3450, -2070, 5175)),
    0, 2, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0399 : BasePool := (.node gPool5p8_pool8_part_0397
    gPool5p8_pool8_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0400 : BasePool := (.leaf ⟨((5865, -2898, -414), (2070,
    4761,
    -4002), (2070, 3450, 5175)),
    0, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0401 : BasePool := (.leaf ⟨((3591, 3990, -3762), (-5130,
    855,
    -3990), (-1938, 5130, 3591)), 0, 2,
    0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0402 : BasePool := (.node gPool5p8_pool8_part_0400
    gPool5p8_pool8_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0403 : BasePool := (.node gPool5p8_pool8_part_0399
    gPool5p8_pool8_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0404 : BasePool := (.leaf ⟨((-855, 5130, -3990), (-6042,
    855,
    2394), (2394, 3990, 4617)),
    0, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0405 : BasePool := (.leaf ⟨((-3611, 4048, 3680), (-4048,
    989,
    -5060), (-3680, -5060, 1955)), 2, 4,
    8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0406 : BasePool := (.node gPool5p8_pool8_part_0404
    gPool5p8_pool8_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0407 : BasePool := (.leaf ⟨((5957, -1840, 2024), (-2576,
    -5405, 2668), (920, -3220, -5635)), 1, 3,
    5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0408 : BasePool := (.leaf ⟨((-5819, 1840, 2392), (1840,
    -1955,
    5980), (2392, 5980, 1219)), 1, 3, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0409 : BasePool := (.node gPool5p8_pool8_part_0407
    gPool5p8_pool8_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0410 : BasePool := (.node gPool5p8_pool8_part_0406
    gPool5p8_pool8_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0411 : BasePool := (.node gPool5p8_pool8_part_0403
    gPool5p8_pool8_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0412 : BasePool := (.node gPool5p8_pool8_part_0396
    gPool5p8_pool8_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0413 : BasePool := (.leaf ⟨((2645, 4508, 3956), (3220,
    -4715,
    3220), (5060,
    644, -4117)), 1, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0414 : BasePool := (.leaf ⟨((-3555, -2700, 4800), (-2700,
    -4125, -4320), (4800, -4320,
    1125)), 0, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0415 : BasePool := (.node gPool5p8_pool8_part_0413
    gPool5p8_pool8_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0416 : BasePool := (.leaf ⟨((-6435, 720, 1020), (-720,
    2235,
    -6120), (-1020, -6120,
    -2115)), 0, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0417 : BasePool := (.leaf ⟨((-6187, 2116, -460), (460,
    2645,
    5980), (2116, 5612, -2645)),
    3, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0418 : BasePool := (.node gPool5p8_pool8_part_0416
    gPool5p8_pool8_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0419 : BasePool := (.node gPool5p8_pool8_part_0415
    gPool5p8_pool8_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0420 : BasePool := (.leaf ⟨((1955, 6256, 92), (1840, -667,
    6256), (5980, -1840,
    -1955)), 3, 6, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0421 : BasePool := (.leaf ⟨((-2875, 184, 5888), (-4600,
    -4163,
    -2116), (3680, -5060,
    1955)), 3, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0422 : BasePool := (.node gPool5p8_pool8_part_0420
    gPool5p8_pool8_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0423 : BasePool := (.leaf ⟨((-6365, 608, -1444), (-1520,
    -931,
    6308), (380, 6460,
    1045)), 4, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0424 : BasePool := (.leaf ⟨((3971, 3800, -3572), (-1672,
    -3325, -5396), (-4940, 4180,
    -1045)), 2, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0425 : BasePool := (.node gPool5p8_pool8_part_0423
    gPool5p8_pool8_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0426 : BasePool := (.node gPool5p8_pool8_part_0422
    gPool5p8_pool8_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0427 : BasePool := (.node gPool5p8_pool8_part_0419
    gPool5p8_pool8_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0428 : BasePool := (.leaf ⟨((-3781, -5320, -608), (-4408,
    3515,
    -3344), (3040, -1520, -5605)), 2, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0429 : BasePool := (.leaf ⟨((4579, 3040, 3572), (-2128,
    5795,
    -2204),
    (-4180, 380, 5035)), 2, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0430 : BasePool := (.node gPool5p8_pool8_part_0428
    gPool5p8_pool8_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0431 : BasePool := (.leaf ⟨((2603, 2660, -5396), (-380,
    -5795,
    -3040),
    (-6004, 1520, -2147)), 2, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0432 : BasePool := (.leaf ⟨((-5635, 2668, -2024), (-3220,
    -5405, 1840),
    (-920, 2576, 5957)), 4, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0433 : BasePool := (.node gPool5p8_pool8_part_0431
    gPool5p8_pool8_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0434 : BasePool := (.node gPool5p8_pool8_part_0430
    gPool5p8_pool8_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0435 : BasePool := (.leaf ⟨((-1045, -4180, 4940), (-5396,
    3325,
    1672), (-3572, -3800, -3971)), 1, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0436 : BasePool := (.leaf ⟨((2755, 2660, -5320), (-5852,
    2261,
    -1900), (1064, 5548, 3325)), 4, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0437 : BasePool := (.node gPool5p8_pool8_part_0435
    gPool5p8_pool8_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0438 : BasePool := (.leaf ⟨((-5795, 2204, -2128), (380,
    5035,
    4180), (3040, 3572, -4579)), 4, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0439 : BasePool := (.leaf ⟨((3325, 5396, -1672), (4180,
    -1045,
    4940),
    (3800, -3572, -3971)), 4, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0440 : BasePool := (.node gPool5p8_pool8_part_0438
    gPool5p8_pool8_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0441 : BasePool := (.node gPool5p8_pool8_part_0437
    gPool5p8_pool8_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0442 : BasePool := (.node gPool5p8_pool8_part_0434
    gPool5p8_pool8_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0443 : BasePool := (.node gPool5p8_pool8_part_0427
    gPool5p8_pool8_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0444 : BasePool := (.node gPool5p8_pool8_part_0412
    gPool5p8_pool8_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0445 : BasePool := (.leaf ⟨((405,
    4860, -4380), (-180, 4395, 4860), (6540, -180, 405)), 0, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0446 : BasePool := (.leaf ⟨((5035, 4180,
    -380), (3116, -3325, 4712), (2812, -3800, -4541)), 1, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0447 : BasePool := (.node gPool5p8_pool8_part_0445
    gPool5p8_pool8_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0448 : BasePool := (.leaf ⟨((5795, -1520,
    2660), (-1216, -6365, -988), (2812, 380, -5909)), 3, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0449 : BasePool := (.leaf ⟨((3555, 2220, -5040),
    (-5460, 2205, -2880), (720, 5760, 3045)), 0, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0450 : BasePool := (.node gPool5p8_pool8_part_0448
    gPool5p8_pool8_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0451 : BasePool := (.node gPool5p8_pool8_part_0447
    gPool5p8_pool8_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0452 : BasePool := (.leaf ⟨((4579, -3572,
    -3040), (4180, 5035, 380), (2128, -2204, 5795)), 2, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0453 : BasePool := (.leaf ⟨((-1755, -3960, 4920),
    (6120, 195, 2340), (-1560, 5220, 3645)), 0, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0454 : BasePool := (.node gPool5p8_pool8_part_0452
    gPool5p8_pool8_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0455 : BasePool := (.leaf ⟨((-2261, -2660, 5548),
    (5852, -2755, 1064), (1900, 5320, 3325)), 1, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0456 : BasePool := (.leaf ⟨((-765, -6120, 2220), (-1080,
    -2085, -6120), (6420, -1080, -765)), 0, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0457 : BasePool := (.node gPool5p8_pool8_part_0455
    gPool5p8_pool8_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0458 : BasePool := (.node gPool5p8_pool8_part_0454
    gPool5p8_pool8_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0459 : BasePool := (.node gPool5p8_pool8_part_0451
    gPool5p8_pool8_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0460 : BasePool := (.leaf ⟨((-5335,
    1430, 3530), (-770, 5545, -3410), (-3730, -3190, -4345)), 1, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0461 : BasePool := (.leaf ⟨((-4055,
    -5150, -50), (-4150, 3305, -3850), (3050, -2350, -5305)), 1, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0462 : BasePool := (.node gPool5p8_pool8_part_0460
    gPool5p8_pool8_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0463 : BasePool := (.leaf ⟨((2935, 4930, 3170), (-4570,
    -295,
    4690), (3670, -4310, 3305)), 2, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0464 : BasePool := (.leaf ⟨((1625,
    4550, -4430), (5570, 1175, 3250), (3050, -4570, -3575)), 2, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0465 : BasePool := (.node gPool5p8_pool8_part_0463
    gPool5p8_pool8_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0466 : BasePool := (.node gPool5p8_pool8_part_0462
    gPool5p8_pool8_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0467 : BasePool := (.leaf ⟨((-695, 3250, -5650), (6250,
    1945,
    350), (1850, -5350, -3305)), 2, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0468 : BasePool := (.leaf ⟨((295,
    4930, -4310), (4570, 2935, 3670), (4690, -3170, -3305)), 1, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0469 : BasePool := (.node gPool5p8_pool8_part_0467
    gPool5p8_pool8_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0470 : BasePool := (.leaf ⟨((-1895, 1030, 6190), (-1870,
    -6265, 470), (5990, -1630, 2105)), 1, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0471 : BasePool := (.leaf ⟨((-6215, -470, -2030), (1570,
    -5255, -3590), (-1370, -3890, 5095)), 1, 0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0472 : BasePool := (.node gPool5p8_pool8_part_0470
    gPool5p8_pool8_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0473 : BasePool := (.node gPool5p8_pool8_part_0469
    gPool5p8_pool8_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0474 : BasePool := (.node gPool5p8_pool8_part_0466
    gPool5p8_pool8_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0475 : BasePool := (.node gPool5p8_pool8_part_0459
    gPool5p8_pool8_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0476 : BasePool := (.leaf ⟨((295, 490, -6530), (-1010,
    -6455,
    -530), (-6470, 1030, -215)),
    1, 0, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0477 : BasePool := (.leaf ⟨((3305, 5630, -590), (5530,
    -3065,
    1730), (1210, -1370, -6295)), 2, 0,
    3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0478 : BasePool := (.node gPool5p8_pool8_part_0476
    gPool5p8_pool8_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0479 : BasePool := (.leaf ⟨((-5255, -3410, -1930), (-2710,
    5495, -2330), (2830, -1070, -5815)),
    2, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0480 : BasePool := (.leaf ⟨((-3305, -5150, -2350), (4150,
    -4055, 3050), (-3850, 50, 5305)), 2, 0,
    8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0481 : BasePool := (.node gPool5p8_pool8_part_0479
    gPool5p8_pool8_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0482 : BasePool := (.node gPool5p8_pool8_part_0478
    gPool5p8_pool8_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0483 : BasePool := (.leaf ⟨((-425, 6250, -1930), (-1570,
    -1975, -6050), (-6350, 70,
    1625)), 2, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0484 : BasePool := (.leaf ⟨((-5495, -3370, -1190), (770,
    1015,
    -6430), (3490, -5530,
    -455)), 3, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0485 : BasePool := (.node gPool5p8_pool8_part_0483
    gPool5p8_pool8_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0486 : BasePool := (.leaf ⟨((3625, 4250, 3430), (-4930,
    775,
    4250), (2350, -4930,
    3625)), 3, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0487 : BasePool := (.leaf ⟨((-5735, 170, 3170), (530, 6505,
    610), (-3130, 790, -5705)), 4,
    0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0488 : BasePool := (.node gPool5p8_pool8_part_0486
    gPool5p8_pool8_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0489 : BasePool := (.node gPool5p8_pool8_part_0485
    gPool5p8_pool8_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0490 : BasePool := (.node gPool5p8_pool8_part_0482
    gPool5p8_pool8_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0491 : BasePool := (.leaf ⟨((-6055, 70, -2510), (770,
    -6185,
    -2030), (-2390,
    -2170, 5705)), 4, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0492 : BasePool := (.leaf ⟨((5973, 1980, 1836), (-36, 4515,
    -4752), (-2700, 4320,
    4125)), 0, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0493 : BasePool := (.node gPool5p8_pool8_part_0491
    gPool5p8_pool8_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0494 : BasePool := (.leaf ⟨((2781, 5892, -720), (3492,
    -981,
    5460), (4800, -2700,
    -3555)), 0, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0495 : BasePool := (.leaf ⟨((-2205, -6048, 1236), (1680,
    675,
    6300), (-5940, 2436, 1323)),
    0, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0496 : BasePool := (.node gPool5p8_pool8_part_0494
    gPool5p8_pool8_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0497 : BasePool := (.node gPool5p8_pool8_part_0493
    gPool5p8_pool8_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0498 : BasePool := (.leaf ⟨((-6525, -216, -588), (-600,
    387,
    6516), (-180, 6540,
    -405)), 0, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0499 : BasePool := (.leaf ⟨((-5445, 600, -3600), (2520,
    -4059,
    -4488), (-2640, -5112,
    3141)), 0, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0500 : BasePool := (.node gPool5p8_pool8_part_0498
    gPool5p8_pool8_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0501 : BasePool := (.leaf ⟨((2455, 1030, -5990), (-4670,
    -3815, -2570), (-3890,
    5230, -695)), 1, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0502 : BasePool := (.leaf ⟨((-5095, 3590, 2030), (3890,
    5255,
    470), (-1370, 1570,
    -6215)), 1, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0503 : BasePool := (.node gPool5p8_pool8_part_0501
    gPool5p8_pool8_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0504 : BasePool := (.node gPool5p8_pool8_part_0500
    gPool5p8_pool8_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0505 : BasePool := (.node gPool5p8_pool8_part_0497
    gPool5p8_pool8_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0506 : BasePool := (.node gPool5p8_pool8_part_0490
    gPool5p8_pool8_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0507 : BasePool := (.node gPool5p8_pool8_part_0475
    gPool5p8_pool8_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0508 : BasePool := (.node gPool5p8_pool8_part_0444
    gPool5p8_pool8_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0509 : BasePool := (.node gPool5p8_pool8_part_0381
    gPool5p8_pool8_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p8_pool8_part_0510 : BasePool := (.node gPool5p8_pool8_part_0254
    gPool5p8_pool8_part_0509)

/-- Generated certificate root. -/
noncomputable def pool8 : BasePool := gPool5p8_pool8_part_0510

theorem pool8_ok : poolValid 19 23 dirs19 dirs23 pool8 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
