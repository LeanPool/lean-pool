/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p25 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool25` for the quad geo pool5p25 case. -/
noncomputable abbrev gPool5p25_pool25Part0000 : BasePool := (.leaf ⟨((405, -5340, 3780), (-2844,
    3267, 4920), (-5892, -1944, -2115)), 0, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0001 : BasePool := (.leaf ⟨((-4293, 1224, -4800), (4920,
    315,
    -4320), (-576, -6432, -1125)), 0, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0002 : BasePool := (.node gPool5p25_pool25Part0000
    gPool5p25_pool25Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0003 : BasePool := (.leaf ⟨((-765, 6120, 2220), (-5784,
    387, -3060), (-2988, -2316, 5355)), 0, 4, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0004 : BasePool := (.leaf ⟨((-2115, -5880, 1980), (-5976,
    2493, 1020), (-1668, -1476, -6165)), 0, 4, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0005 : BasePool := (.node gPool5p25_pool25Part0003
    gPool5p25_pool25Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0006 : BasePool := (.node gPool5p25_pool25Part0002
    gPool5p25_pool25Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0007 : BasePool := (.leaf ⟨((-2085, 1080,
    -6120), (4536, 4677, -720), (4248, -4464, -2235)), 0, 4, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0008 : BasePool := (.leaf ⟨((2787, -4716,
    -3600), (-5580, -3435, 180), (-2016, 2988, -5475)), 0, 4, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0009 : BasePool := (.node gPool5p25_pool25Part0007
    gPool5p25_pool25Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0010 : BasePool := (.leaf ⟨((-1755,
    216, -6312), (1560, 6363, -216), (6120, -1560, -1755)), 0, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0011 : BasePool := (.leaf ⟨((-1155, -6264,
    1548), (-3240, 1923, 5364), (-5580, 180, -3435)), 0, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0012 : BasePool := (.node gPool5p25_pool25Part0010
    gPool5p25_pool25Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0013 : BasePool := (.node gPool5p25_pool25Part0009
    gPool5p25_pool25Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0014 : BasePool := (.node gPool5p25_pool25Part0006
    gPool5p25_pool25Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0015 : BasePool := (.leaf ⟨((-405, -4380, 4860), (3780,
    -4131, -3408), (5340, 2592, 2781)), 0, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0016 : BasePool := (.leaf ⟨((1755, 216, 6312), (-1560,
    6363,
    216), (-6120, -1560, 1755)), 0, 6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0017 : BasePool := (.node gPool5p25_pool25Part0015
    gPool5p25_pool25Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0018 : BasePool := (.leaf ⟨((-3645, -4920, -2340),
    (-3240,
    4221, -3828), (4380, -972, -4779)), 0, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0019 : BasePool := (.leaf ⟨((-2085, 4248, 4536), (6120,
    2235, 720), (-1080, 4464, -4677)), 0, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0020 : BasePool := (.node gPool5p25_pool25Part0018
    gPool5p25_pool25Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0021 : BasePool := (.node gPool5p25_pool25Part0017
    gPool5p25_pool25Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0022 : BasePool := (.leaf ⟨((3165, -5724, 432), (-3780,
    -1707, 5076), (-4320, -2700, -4125)), 0, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0023 : BasePool := (.leaf ⟨((-195, 6120, 2340), (-1800,
    -2301, 5868), (6300, -468, 1749)), 0, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0024 : BasePool := (.node gPool5p25_pool25Part0022
    gPool5p25_pool25Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0025 : BasePool := (.leaf ⟨((-2235, -4248, 4464), (6120,
    -2085, 1080), (720, 4536, 4677)), 0, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0026 : BasePool := (.leaf ⟨((675, -5124, 4032), (6300,
    1557,
    924), (-1680, 3780, 5085)), 0, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0027 : BasePool := (.node gPool5p25_pool25Part0025
    gPool5p25_pool25Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0028 : BasePool := (.node gPool5p25_pool25Part0024
    gPool5p25_pool25Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0029 : BasePool := (.node gPool5p25_pool25Part0021
    gPool5p25_pool25Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0030 : BasePool := (.node gPool5p25_pool25Part0014
    gPool5p25_pool25Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0031 : BasePool := (.leaf ⟨((-2205, -5232, 3276), (2880,
    2205, 5460), (-5460, 3276, 1557)),
    0, 6, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0032 : BasePool := (.leaf ⟨((4345, -1510, 4670), (1790,
    6295, 370), (-4570, 1030, 4585)), 4, 0,
    15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0033 : BasePool := (.node gPool5p25_pool25Part0031
    gPool5p25_pool25Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0034 : BasePool := (.leaf ⟨((4677, -4464, 1080), (-720,
    -2235, -6120), (4536, 4248, -2085)), 0,
    1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0035 : BasePool := (.leaf ⟨((-1317, 1944, -6120), (-3240,
    -5595, -1080), (-5544, 2808, 2085)), 0, 1,
    7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0036 : BasePool := (.node gPool5p25_pool25Part0034
    gPool5p25_pool25Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0037 : BasePool := (.node gPool5p25_pool25Part0033
    gPool5p25_pool25Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0038 : BasePool := (.leaf ⟨((-1989, 1248, -6120), (6048,
    1989, -1560), (1560, -6120,
    -1755)), 0, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0039 : BasePool := (.leaf ⟨((-189, -6552, -60), (5352,
    -189,
    3780), (-3780, 60, 5355)), 0,
    1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0040 : BasePool := (.node gPool5p25_pool25Part0038
    gPool5p25_pool25Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0041 : BasePool := (.leaf ⟨((2235, -720, 6120), (4464,
    4677,
    -1080), (-4248, 4536, 2085)), 0,
    1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0042 : BasePool := (.leaf ⟨((-3141, -2640, 5112), (3600,
    -5445, -600), (4488, 2520, 4059)), 0, 2, 9,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0043 : BasePool := (.node gPool5p25_pool25Part0041
    gPool5p25_pool25Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0044 : BasePool := (.node gPool5p25_pool25Part0040
    gPool5p25_pool25Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0045 : BasePool := (.node gPool5p25_pool25Part0037
    gPool5p25_pool25Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0046 : BasePool := (.leaf ⟨((-315, 4320, -4920), (-6432,
    -1125, -576), (-1224, 4800,
    4293)), 0, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0047 : BasePool := (.leaf ⟨((4395, -180, 4860), (-2772,
    -5475, 2304), (3996, -3600,
    -3747)), 0, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0048 : BasePool := (.node gPool5p25_pool25Part0046
    gPool5p25_pool25Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0049 : BasePool := (.leaf ⟨((1155, 5580, 3240), (1548,
    -3435, 5364), (6264, -180,
    -1923)), 0, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0050 : BasePool := (.leaf ⟨((477, 5220, 3936), (4164,
    -3285,
    3852), (5040, 2220, -3555)),
    0, 2, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0051 : BasePool := (.node gPool5p25_pool25Part0049
    gPool5p25_pool25Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0052 : BasePool := (.node gPool5p25_pool25Part0048
    gPool5p25_pool25Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0053 : BasePool := (.leaf ⟨((-1317, 3240, -5544), (-1944,
    -5595, -2808), (-6120,
    1080, 2085)), 0, 3, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0054 : BasePool := (.leaf ⟨((-4437, 4716, 1020), (-2220,
    -765, -6120), (-4284,
    -4488, 2115)), 0, 4, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0055 : BasePool := (.node gPool5p25_pool25Part0053
    gPool5p25_pool25Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0056 : BasePool := (.leaf ⟨((-765, -3564, 5448), (-6420,
    1323, -36),
    (-1080, -5340, -3645)), 0, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0057 : BasePool := (.leaf ⟨((-6165, 1884, -1188), (1980,
    6237, -384),
    (1020, -720, -6435)), 0, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0058 : BasePool := (.node gPool5p25_pool25Part0056
    gPool5p25_pool25Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0059 : BasePool := (.node gPool5p25_pool25Part0055
    gPool5p25_pool25Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0060 : BasePool := (.node gPool5p25_pool25Part0052
    gPool5p25_pool25Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0061 : BasePool := (.node gPool5p25_pool25Part0045
    gPool5p25_pool25Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0062 : BasePool := (.node gPool5p25_pool25Part0030
    gPool5p25_pool25Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0063 : BasePool := (.leaf ⟨((-405,
    -6516, -588), (-6540, 387, 216), (-180, 600, -6525)), 0, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0064 : BasePool := (.leaf ⟨((2115, -1668,
    5976), (1980, 6165, 1020), (-5880, 1476, 2493)), 0, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0065 : BasePool := (.node gPool5p25_pool25Part0063
    gPool5p25_pool25Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0066 : BasePool := (.leaf ⟨((5205, -1260,
    3780), (-1260, 5379, 3528), (-3780, -3528, 4029)), 0, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0067 : BasePool := (.leaf ⟨((3815, -1030, 5230),
    (-4858, -3319, 2890), (2194, -5558, -2695)), 2, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0068 : BasePool := (.node gPool5p25_pool25Part0066
    gPool5p25_pool25Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0069 : BasePool := (.node gPool5p25_pool25Part0065
    gPool5p25_pool25Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0070 : BasePool := (.leaf ⟨((2297,
    -5854, -1850), (-1346, 1447, -6250), (5990, 2570, -695)), 2, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0071 : BasePool := (.leaf ⟨((2759, -4138,
    4270), (2570, -3415, -4970), (5362, 3766, 185)), 2, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0072 : BasePool := (.node gPool5p25_pool25Part0070
    gPool5p25_pool25Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0073 : BasePool := (.leaf ⟨((3767, -394,
    5350), (3194, 5417, -1850), (-4310, 3670, 3305)), 2, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0074 : BasePool := (.leaf ⟨((-2263, -2434, 5650),
    (-4766, -3113, -3250), (3890, -5230, -695)), 2, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0075 : BasePool := (.node gPool5p25_pool25Part0073
    gPool5p25_pool25Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0076 : BasePool := (.node gPool5p25_pool25Part0072
    gPool5p25_pool25Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0077 : BasePool := (.node gPool5p25_pool25Part0069
    gPool5p25_pool25Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0078 : BasePool := (.leaf ⟨((-953, 4846, 4310), (-446,
    4297,
    -4930), (-6470, -1010, -295)), 2, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0079 : BasePool := (.leaf ⟨((-3305, -5390, 1730), (1918,
    -2951, -5530), (5326, -2282, 3065)), 2, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0080 : BasePool := (.node gPool5p25_pool25Part0078
    gPool5p25_pool25Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0081 : BasePool := (.leaf ⟨((2039, -5398, -3110), (6070,
    985, 2270), (-1402, -3586, 5305)), 2, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0082 : BasePool := (.leaf ⟨((5033, -2506, 3370), (-3494,
    -5417, 1190), (2330, -2710, -5495)), 2, 1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0083 : BasePool := (.node gPool5p25_pool25Part0081
    gPool5p25_pool25Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0084 : BasePool := (.node gPool5p25_pool25Part0080
    gPool5p25_pool25Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0085 : BasePool := (.leaf ⟨((-2233, 806, -6110), (-3094,
    -5767, 370), (-5330, 3010, 2345)), 2, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0086 : BasePool := (.leaf ⟨((-1303, -4954, 4090), (-5654,
    -1097, -3130), (3050, -4150, -4055)), 2, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0087 : BasePool := (.node gPool5p25_pool25Part0085
    gPool5p25_pool25Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0088 : BasePool := (.leaf ⟨((425, -6250, 1930), (4138,
    -1241, -4930), (5066, 1538, 3865)), 2, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0089 : BasePool := (.leaf ⟨((4615, -1430, 4430), (-4282,
    -3751, 3250), (1826, -5182, -3575)), 2, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0090 : BasePool := (.node gPool5p25_pool25Part0088
    gPool5p25_pool25Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0091 : BasePool := (.node gPool5p25_pool25Part0087
    gPool5p25_pool25Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0092 : BasePool := (.node gPool5p25_pool25Part0084
    gPool5p25_pool25Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0093 : BasePool := (.node gPool5p25_pool25Part0077
    gPool5p25_pool25Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0094 : BasePool := (.leaf ⟨((-6025, -250, -2570), (-2582,
    649, 5990), (26, 6518,
    -695)), 2, 1, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0095 : BasePool := (.leaf ⟨((-407, 6490, -826), (-6490,
    -505, -770), (-826, 770, 6457)), 2,
    2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0096 : BasePool := (.node gPool5p25_pool25Part0094
    gPool5p25_pool25Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0097 : BasePool := (.leaf ⟨((455, -5530, 3490), (-2906,
    -3305, -4858), (5858, -1210, -2681)),
    2, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0098 : BasePool := (.leaf ⟨((4249, -2390, 4382), (-118,
    5705, 3226), (-4990, -2170, 3655)), 2, 2,
    3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0099 : BasePool := (.node gPool5p25_pool25Part0097
    gPool5p25_pool25Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0100 : BasePool := (.node gPool5p25_pool25Part0096
    gPool5p25_pool25Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0101 : BasePool := (.leaf ⟨((-3001, -5770, -818), (4682,
    -2935, 3526), (-3470, 1030,
    5465)), 2, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0102 : BasePool := (.leaf ⟨((743, 5630, 3274), (2350,
    -3305,
    5150), (6074, 590, -2393)), 2,
    2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0103 : BasePool := (.node gPool5p25_pool25Part0101
    gPool5p25_pool25Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0104 : BasePool := (.leaf ⟨((-5735, -530, -3130), (-2434,
    -3415, 5038), (-2038, 5570, 2791)),
    2, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0105 : BasePool := (.leaf ⟨((-41, -6230, -2038), (6538,
    -185, 434), (-470, -2030, 6215)), 2, 2, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0106 : BasePool := (.node gPool5p25_pool25Part0104
    gPool5p25_pool25Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0107 : BasePool := (.node gPool5p25_pool25Part0103
    gPool5p25_pool25Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0108 : BasePool := (.node gPool5p25_pool25Part0100
    gPool5p25_pool25Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0109 : BasePool := (.leaf ⟨((3767, 4310, -3194), (-5350,
    3305, -1850), (394, 3670,
    5417)), 2, 2, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0110 : BasePool := (.leaf ⟨((2407, 2350, -5626), (530,
    5945,
    2710), (6074, -1450, 1993)),
    2, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0111 : BasePool := (.node gPool5p25_pool25Part0109
    gPool5p25_pool25Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0112 : BasePool := (.leaf ⟨((-1337, 3850, -5134), (1030,
    5305, 3710), (6334, -50, -1687)),
    2, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0113 : BasePool := (.leaf ⟨((-55, 1370, -6410), (-1594,
    6215, 1342), (6358, 1570, 281)), 2, 3, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0114 : BasePool := (.node gPool5p25_pool25Part0112
    gPool5p25_pool25Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0115 : BasePool := (.node gPool5p25_pool25Part0111
    gPool5p25_pool25Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0116 : BasePool := (.leaf ⟨((4103, -3250, 3946), (3470,
    -1945, -5210), (3754, 5350, 503)),
    2, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0117 : BasePool := (.leaf ⟨((3929, -4990, -1622), (622,
    2455, -6046), (5210, 3470, 1945)), 2, 3,
    10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0118 : BasePool := (.node gPool5p25_pool25Part0116
    gPool5p25_pool25Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0119 : BasePool := (.leaf ⟨((6329, -310, 1678), (-1622,
    -3095, 5546), (530, -5770, -3065)), 2, 3,
    11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0120 : BasePool := (.leaf ⟨((-2263, -5770, 2134), (-470,
    -2105, -6190), (6134, -2290, 313)), 2, 3, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0121 : BasePool := (.node gPool5p25_pool25Part0119
    gPool5p25_pool25Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0122 : BasePool := (.node gPool5p25_pool25Part0118
    gPool5p25_pool25Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0123 : BasePool := (.node gPool5p25_pool25Part0115
    gPool5p25_pool25Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0124 : BasePool := (.node gPool5p25_pool25Part0108
    gPool5p25_pool25Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0125 : BasePool := (.node gPool5p25_pool25Part0093
    gPool5p25_pool25Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0126 : BasePool := (.node gPool5p25_pool25Part0062
    gPool5p25_pool25Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0127 : BasePool := (.leaf ⟨((7, -4970, 4274), (4150,
    -3305,
    -3850), (5074, 2710, 3143)), 2, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0128 : BasePool := (.leaf ⟨((-5767, 3110, -194), (250,
    55,
    -6550),
    (-3106, -5770, -167)), 2, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0129 : BasePool := (.node gPool5p25_pool25Part0127
    gPool5p25_pool25Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0130 : BasePool := (.leaf ⟨((2935, 5770, -1030), (2074,
    55,
    6218),
    (5482, -3110, -1801)), 2, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0131 : BasePool := (.leaf ⟨((775, -6350, 1430), (5522,
    -121,
    -3530), (3446,
    1622, 5335)), 2, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0132 : BasePool := (.node gPool5p25_pool25Part0130
    gPool5p25_pool25Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0133 : BasePool := (.node gPool5p25_pool25Part0129
    gPool5p25_pool25Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0134 : BasePool := (.leaf ⟨((-5623, 2414, 2350), (-3214,
    -2473,
    -5150), (-1010, -5570, 3305)), 2, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0135 : BasePool := (.leaf ⟨((-887, 6466, -610), (6466,
    937,
    530),
    (610, -530, -6505)), 2, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0136 : BasePool := (.node gPool5p25_pool25Part0134
    gPool5p25_pool25Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0137 : BasePool := (.leaf ⟨((1063, 6466, 170), (866,
    -313,
    6490),
    (6410, -1030, -905)), 2, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0138 : BasePool := (.leaf ⟨((4697, -4546, 490), (-146,
    553,
    6530), (-4570,
    -4690, 295)), 2, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0139 : BasePool := (.node gPool5p25_pool25Part0137
    gPool5p25_pool25Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0140 : BasePool := (.node gPool5p25_pool25Part0136
    gPool5p25_pool25Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0141 : BasePool := (.node gPool5p25_pool25Part0133
    gPool5p25_pool25Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0142 : BasePool := (.leaf ⟨((5671, -2378, 2270), (250,
    4825,
    4430), (-3278, -3746, 4265)), 2, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0143 : BasePool := (.leaf ⟨((1399, -4382, 4670), (6110,
    2345, 370),
    (-1918, 4274, 4585)), 2, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0144 : BasePool := (.node gPool5p25_pool25Part0142
    gPool5p25_pool25Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0145 : BasePool := (.leaf ⟨((-7, -5074, 4150), (-4274,
    -3143, -3850),
    (4970, -2710, -3305)), 2, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0146 : BasePool := (.leaf ⟨((1895, 5090, 3670), (2722,
    -4121, 4310), (5654,
    278, -3305)), 2, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0147 : BasePool := (.node gPool5p25_pool25Part0145
    gPool5p25_pool25Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0148 : BasePool := (.node gPool5p25_pool25Part0144
    gPool5p25_pool25Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0149 : BasePool := (.leaf ⟨((-2009, -3038, 5450), (4670,
    3065,
    3430), (-4138, 4934, 1225)), 2, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0150 : BasePool := (.leaf ⟨((-3095, -5546, 1622), (-5770,
    3065,
    -530), (-310, -1678, -6329)), 2, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0151 : BasePool := (.node gPool5p25_pool25Part0149
    gPool5p25_pool25Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0152 : BasePool := (.leaf ⟨((-3655, 2966, -4562), (-4730,
    985, 4430), (2690, 5762, 1591)), 2, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0153 : BasePool := (.leaf ⟨((-1225, -4438, 4666), (-2150,
    4759,
    3962), (-6070, -790, -2345)), 2, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0154 : BasePool := (.node gPool5p25_pool25Part0152
    gPool5p25_pool25Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0155 : BasePool := (.node gPool5p25_pool25Part0151
    gPool5p25_pool25Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0156 : BasePool := (.node gPool5p25_pool25Part0148
    gPool5p25_pool25Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0157 : BasePool := (.node gPool5p25_pool25Part0141
    gPool5p25_pool25Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0158 : BasePool := (.leaf ⟨((-1945,
    6098, 1414), (610, -1289, 6398), (6230, 2030, -185)), 2, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0159 : BasePool := (.leaf ⟨((4345, -314,
    4898), (3530, -4345, -3410), (3410, 4898, -2711)), 2, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0160 : BasePool := (.node gPool5p25_pool25Part0158
    gPool5p25_pool25Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0161 : BasePool := (.leaf ⟨((3305,
    4970, 2710), (-4150, -7, 5074), (3850, -4274, 3143)), 2, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0162 : BasePool := (.leaf ⟨((905, -6442,
    -806), (-6490, -919, 58), (-170, 790, -6505)), 2, 5, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0163 : BasePool := (.node gPool5p25_pool25Part0161
    gPool5p25_pool25Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0164 : BasePool := (.node gPool5p25_pool25Part0160
    gPool5p25_pool25Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0165 : BasePool := (.leaf ⟨((3815,
    -2194, 4858), (-5230, -2695, 2890), (1030, -5558, -3319)), 2, 5, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0166 : BasePool := (.leaf ⟨((295, -842,
    6494), (-4310, -4919, -442), (4930, -4250, -775)), 2, 5, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0167 : BasePool := (.node gPool5p25_pool25Part0165
    gPool5p25_pool25Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0168 : BasePool := (.leaf ⟨((215,
    -5542, -3494), (1030, 3481, -5458), (6470, -370, 985)), 2, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0169 : BasePool := (.leaf ⟨((-4585, 3566,
    -3038), (4670, 3815, -2570), (370, -3962, -5209)), 2, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0170 : BasePool := (.node gPool5p25_pool25Part0168
    gPool5p25_pool25Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0171 : BasePool := (.node gPool5p25_pool25Part0167
    gPool5p25_pool25Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0172 : BasePool := (.node gPool5p25_pool25Part0164
    gPool5p25_pool25Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0173 : BasePool := (.leaf ⟨((-4265, -3746, 3278), (-4430,
    4825, -250), (-2270, -2378, -5671)), 2, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0174 : BasePool := (.leaf ⟨((-1895, 2098, -5914), (6190,
    1639, -1402), (1030, -5990, -2455)), 2, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0175 : BasePool := (.node gPool5p25_pool25Part0173
    gPool5p25_pool25Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0176 : BasePool := (.leaf ⟨((4745, 3998, -2114), (1490,
    1511, 6202), (4270, -4970, 185)), 2, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0177 : BasePool := (.leaf ⟨((775, 4954, -4222), (-6070,
    -985, -2270), (-2350, 4178, 4471)), 2, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0178 : BasePool := (.node gPool5p25_pool25Part0176
    gPool5p25_pool25Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0179 : BasePool := (.node gPool5p25_pool25Part0175
    gPool5p25_pool25Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0180 : BasePool := (.leaf ⟨((-1015, 6446, 622), (770,
    -505,
    6490), (6430, 1078, -679)), 2, 6, 11,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0181 : BasePool := (.leaf ⟨((-5705, 3226, -118), (2170,
    3655, -4990), (-2390, -4382, -4249)), 2, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0182 : BasePool := (.node gPool5p25_pool25Part0180
    gPool5p25_pool25Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0183 : BasePool := (.leaf ⟨((775, 5938, 2666), (2350,
    -2759,
    5462), (6070, 310, -2455)), 2, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0184 : BasePool := (.leaf ⟨((5735, -2038, 2434), (-3130,
    -2791, 5038), (-530, -5570, -3415)), 2, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0185 : BasePool := (.node gPool5p25_pool25Part0183
    gPool5p25_pool25Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0186 : BasePool := (.node gPool5p25_pool25Part0182
    gPool5p25_pool25Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0187 : BasePool := (.node gPool5p25_pool25Part0179
    gPool5p25_pool25Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0188 : BasePool := (.node gPool5p25_pool25Part0172
    gPool5p25_pool25Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0189 : BasePool := (.node gPool5p25_pool25Part0157
    gPool5p25_pool25Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0190 : BasePool := (.leaf ⟨((3865, -1930, 4930), (58,
    6119,
    2350), (-5294,
    -1342, 3625)), 3, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0191 : BasePool := (.leaf ⟨((2935, -4570, 3670), (-422,
    3929, 5230), (-5846, -2578,
    1465)), 3, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0192 : BasePool := (.node gPool5p25_pool25Part0190
    gPool5p25_pool25Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0193 : BasePool := (.leaf ⟨((-905, 6410, 1030), (-6278,
    -1129, 1510), (1654, -778,
    6295)), 3, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0194 : BasePool := (.leaf ⟨((2759, 5362, 2570), (-4270,
    -185, 4970), (4138, -3766, 3415)),
    3, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0195 : BasePool := (.node gPool5p25_pool25Part0193
    gPool5p25_pool25Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0196 : BasePool := (.node gPool5p25_pool25Part0192
    gPool5p25_pool25Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0197 : BasePool := (.leaf ⟨((3415, 4970, -2570), (-2918,
    4151, 4150), (4774, -1018,
    4375)), 3, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0198 : BasePool := (.leaf ⟨((-4583, -394, -4670), (4394,
    -2633, -4090), (-1630, -5990,
    2105)), 3, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0199 : BasePool := (.node gPool5p25_pool25Part0197
    gPool5p25_pool25Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0200 : BasePool := (.leaf ⟨((-3353, -5254, -2030), (5146,
    -1897, -3590), (2290,
    -3430, 5095)), 3, 1, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0201 : BasePool := (.leaf ⟨((-5095, 2290, -3430), (2878,
    5879, -350), (2954, -1778,
    -5575)), 3, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0202 : BasePool := (.node gPool5p25_pool25Part0200
    gPool5p25_pool25Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0203 : BasePool := (.node gPool5p25_pool25Part0199
    gPool5p25_pool25Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0204 : BasePool := (.node gPool5p25_pool25Part0196
    gPool5p25_pool25Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0205 : BasePool := (.leaf ⟨((5401, -3682, 490), (-3710,
    -5305,
    1030), (-182, -1126, -6455)), 3, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0206 : BasePool := (.leaf ⟨((-2681, -4858, 3490), (1210,
    3305,
    5530), (-5858, 2906, -455)), 3, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0207 : BasePool := (.node gPool5p25_pool25Part0205
    gPool5p25_pool25Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0208 : BasePool := (.leaf ⟨((-5689, 898, -3130), (-3250,
    -1175, 5570), (202, 6386, 1465)), 3, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0209 : BasePool := (.leaf ⟨((-4073, 686, -5090), (-4514,
    -3577,
    3130), (-2450, 5450, 2695)), 3, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0210 : BasePool := (.node gPool5p25_pool25Part0208
    gPool5p25_pool25Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0211 : BasePool := (.node gPool5p25_pool25Part0207
    gPool5p25_pool25Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0212 : BasePool := (.leaf ⟨((-5207, 3974, 250),
    (-3526, -4793, 2750), (1850, 2050, 5945)), 3, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0213 : BasePool := (.leaf ⟨((-2407, 574, -6070), (3326,
    5593, -790), (5110, -3370, -2345)), 3, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0214 : BasePool := (.node gPool5p25_pool25Part0212
    gPool5p25_pool25Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0215 : BasePool := (.leaf ⟨((3143, -5726, -550),
    (5426, 2743, 2450), (-1910, -1630, 6055)), 3, 1, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0216 : BasePool := (.leaf ⟨((1895, -5090, -3670),
    (-2722, -4121, 4310), (-5654, 278, -3305)), 3, 1, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0217 : BasePool := (.node gPool5p25_pool25Part0215
    gPool5p25_pool25Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0218 : BasePool := (.node gPool5p25_pool25Part0214
    gPool5p25_pool25Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0219 : BasePool := (.node gPool5p25_pool25Part0211
    gPool5p25_pool25Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0220 : BasePool := (.node gPool5p25_pool25Part0204
    gPool5p25_pool25Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0221 : BasePool := (.leaf ⟨((-4249, -4682, 1730), (3370,
    -1015, 5530), (-3682, 4474, 3065)), 3, 1, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0222 : BasePool := (.leaf ⟨((-4823, 4430, 286), (-4270,
    -4745, 1490), (1214, 910, 6377)), 3, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0223 : BasePool := (.node gPool5p25_pool25Part0221
    gPool5p25_pool25Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0224 : BasePool := (.leaf ⟨((-1895, 1430, -6110), (6266,
    775, -1762), (338, -6350, -1591)), 3, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0225 : BasePool := (.leaf ⟨((3479, 610, 5522), (-2978,
    5705,
    1246), (-4690, -3170, 3305)), 3, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0226 : BasePool := (.node gPool5p25_pool25Part0224
    gPool5p25_pool25Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0227 : BasePool := (.node gPool5p25_pool25Part0223
    gPool5p25_pool25Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0228 : BasePool := (.leaf ⟨((695, -6470, -790), (3526,
    -295,
    5518), (-5482, -1010, 3449)), 3, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0229 : BasePool := (.leaf ⟨((-1111, -6110, -2098),
    (-4702,
    -695, 4514), (-4430, 2270, -4265)), 3, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0230 : BasePool := (.node gPool5p25_pool25Part0228
    gPool5p25_pool25Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0231 : BasePool := (.leaf ⟨((887, 6250, 1766), (-6470,
    695,
    790), (566, -1850, 6263)), 3, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0232 : BasePool := (.leaf ⟨((2951, -4550, -3682), (5782,
    1625, 2626), (-910, -4430, 4745)), 3, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0233 : BasePool := (.node gPool5p25_pool25Part0231
    gPool5p25_pool25Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0234 : BasePool := (.node gPool5p25_pool25Part0230
    gPool5p25_pool25Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0235 : BasePool := (.node gPool5p25_pool25Part0227
    gPool5p25_pool25Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0236 : BasePool := (.leaf ⟨((-887, 6470, -566), (6250,
    695,
    -1850), (-1766, -790, -6263)), 3, 2,
    18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0237 : BasePool := (.leaf ⟨((-4345, 3730, -3190), (4846,
    2585, -3578), (-778, -4730, -4471)), 3, 3, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0238 : BasePool := (.node gPool5p25_pool25Part0236
    gPool5p25_pool25Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0239 : BasePool := (.leaf ⟨((1447, -6250, -1346), (2570,
    -695, 5990), (-5854, -1850, 2297)), 3, 3,
    3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0240 : BasePool := (.leaf ⟨((-2455, -4670, 3890), (4174,
    -4345, -2582), (4418, 1510, 4601)), 3, 3, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0241 : BasePool := (.node gPool5p25_pool25Part0239
    gPool5p25_pool25Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0242 : BasePool := (.node gPool5p25_pool25Part0238
    gPool5p25_pool25Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0243 : BasePool := (.leaf ⟨((-5689, 3130, -898), (-202,
    1465, 6386), (3250, 5570, -1175)),
    3, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0244 : BasePool := (.leaf ⟨((-3017, -5650, -1394), (5390,
    -3305, 1730), (-2194, -350, 6167)), 3, 3,
    9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0245 : BasePool := (.node gPool5p25_pool25Part0243
    gPool5p25_pool25Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0246 : BasePool := (.leaf ⟨((3095, 5770, -310), (5546,
    -3065, -1678), (-1622, 530, -6329)), 3, 3,
    9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0247 : BasePool := (.leaf ⟨((-2521, -590, -6022), (1822,
    -6295, -146), (-5770, -1730, 2585)), 3, 3, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0248 : BasePool := (.node gPool5p25_pool25Part0246
    gPool5p25_pool25Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0249 : BasePool := (.node gPool5p25_pool25Part0245
    gPool5p25_pool25Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0250 : BasePool := (.node gPool5p25_pool25Part0242
    gPool5p25_pool25Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0251 : BasePool := (.node gPool5p25_pool25Part0235
    gPool5p25_pool25Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0252 : BasePool := (.node gPool5p25_pool25Part0220
    gPool5p25_pool25Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0253 : BasePool := (.node gPool5p25_pool25Part0189
    gPool5p25_pool25Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0254 : BasePool := (.node gPool5p25_pool25Part0126
    gPool5p25_pool25Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0255 : BasePool := (.leaf ⟨((-695, -5230, -3890),
    (-6334, 1465, -838), (1538, 3670, -5209)), 3, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0256 : BasePool := (.leaf ⟨((-1673, -5830, -2486), (550,
    -2695, 5950), (-6314, 1310, 1177)), 3, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0257 : BasePool := (.node gPool5p25_pool25Part0255
    gPool5p25_pool25Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0258 : BasePool := (.leaf ⟨((2137, -2350, 5734),
    (-2350, 5305, 3050), (-5734, -3050, 887)), 3, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0259 : BasePool := (.leaf ⟨((-7, -6110, -2374), (6430,
    455, -1190), (1274, -2330, 5993)), 3, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0260 : BasePool := (.node gPool5p25_pool25Part0258
    gPool5p25_pool25Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0261 : BasePool := (.node gPool5p25_pool25Part0257
    gPool5p25_pool25Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0262 : BasePool := (.leaf ⟨((-5753, 3110,
    -446), (3050, 5305, -2350), (-754, -2270, -6103)), 3, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0263 : BasePool := (.leaf ⟨((3481, -370, 5542),
    (5458, -985, -3494), (1030, 6470, -215)), 3, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0264 : BasePool := (.node gPool5p25_pool25Part0262
    gPool5p25_pool25Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0265 : BasePool := (.leaf ⟨((-569, -3058, 5770),
    (-6530, 215, -530), (58, -5794, -3065)), 3, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0266 : BasePool := (.leaf ⟨((2743, 5726, 1630), (-5426,
    3143, -1910), (-2450, -550, 6055)), 3, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0267 : BasePool := (.node gPool5p25_pool25Part0265
    gPool5p25_pool25Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0268 : BasePool := (.node gPool5p25_pool25Part0264
    gPool5p25_pool25Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0269 : BasePool := (.node gPool5p25_pool25Part0261
    gPool5p25_pool25Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0270 : BasePool := (.leaf ⟨((1673,
    -6314, -550), (-2486, -1177, 5950), (-5830, -1310, -2695)), 3, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0271 : BasePool := (.leaf ⟨((-4345,
    610, -4870), (2018, 6151, -1030), (4474, -2182, -4265)), 3, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0272 : BasePool := (.node gPool5p25_pool25Part0270
    gPool5p25_pool25Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0273 : BasePool := (.leaf ⟨((3367,
    -4906, -2750), (1606, -2233, 5950), (-5390, -3730, 55)), 3, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0274 : BasePool := (.leaf ⟨((-3977, 2186,
    -4730), (-86, -5977, -2690), (-5210, -1570, 3655)), 3, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0275 : BasePool := (.node gPool5p25_pool25Part0273
    gPool5p25_pool25Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0276 : BasePool := (.node gPool5p25_pool25Part0272
    gPool5p25_pool25Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0277 : BasePool := (.leaf ⟨((3095, -3110, -4870), (1318,
    -4999, 4030), (-5626, -2882, -1735)), 3, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0278 : BasePool := (.leaf ⟨((-5753, 2954, -1070), (-3046,
    -4697, 3410), (770, 3490, 5495)), 3, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0279 : BasePool := (.node gPool5p25_pool25Part0277
    gPool5p25_pool25Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0280 : BasePool := (.leaf ⟨((7, 4274, -4970), (-5074,
    -3143,
    -2710), (-4150, 3850, 3305)), 3, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0281 : BasePool := (.leaf ⟨((775, -2350, 6070), (-4222,
    4471, 2270), (-4954, -4178, -985)), 3, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0282 : BasePool := (.node gPool5p25_pool25Part0280
    gPool5p25_pool25Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0283 : BasePool := (.node gPool5p25_pool25Part0279
    gPool5p25_pool25Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0284 : BasePool := (.node gPool5p25_pool25Part0276
    gPool5p25_pool25Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0285 : BasePool := (.node gPool5p25_pool25Part0269
    gPool5p25_pool25Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0286 : BasePool := (.leaf ⟨((-5063, 4034, 1030), (-1966,
    -887, -6190), (-3670, -5090,
    1895)), 3, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0287 : BasePool := (.leaf ⟨((3223, -1414, 5530), (-4214,
    -4873, 1210), (3850, -4150,
    -3305)), 3, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0288 : BasePool := (.node gPool5p25_pool25Part0286
    gPool5p25_pool25Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0289 : BasePool := (.leaf ⟨((313, -2134, 6190), (-6134,
    -2263, -470), (2290,
    -5770, -2105)), 3, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0290 : BasePool := (.leaf ⟨((-3049, 5782, -490), (490,
    -295,
    -6530), (-5782,
    -3074, -295)), 3, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0291 : BasePool := (.node gPool5p25_pool25Part0289
    gPool5p25_pool25Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0292 : BasePool := (.node gPool5p25_pool25Part0288
    gPool5p25_pool25Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0293 : BasePool := (.leaf ⟨((5143, -2974, 2770), (-526,
    3943,
    5210), (-4030, -4310, 2855)), 3, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0294 : BasePool := (.leaf ⟨((1927, 4814, -4010), (4286,
    -4073,
    -2830), (-4570, -1790, -4345)), 3, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0295 : BasePool := (.node gPool5p25_pool25Part0293
    gPool5p25_pool25Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0296 : BasePool := (.leaf ⟨((-3577, 4486, 3170), (4886,
    4327, -610), (-2510, 2030, -5705)), 3, 4, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0297 : BasePool := (.leaf ⟨((-55, -5090, 4130), (2750,
    -3767,
    -4606), (5950, 1694, 2167)), 3, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0298 : BasePool := (.node gPool5p25_pool25Part0296
    gPool5p25_pool25Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0299 : BasePool := (.node gPool5p25_pool25Part0295
    gPool5p25_pool25Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0300 : BasePool := (.node gPool5p25_pool25Part0292
    gPool5p25_pool25Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0301 : BasePool := (.leaf ⟨((-3305, 590,
    -5630), (-5150, 2393, 3274), (2350, 6074, -743)), 3, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0302 : BasePool := (.leaf ⟨((295, -6406, -1358),
    (4570, 1175, -4550), (4690, -742, 4519)), 3, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0303 : BasePool := (.node gPool5p25_pool25Part0301
    gPool5p25_pool25Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0304 : BasePool := (.leaf ⟨((1895, -338, 6266),
    (6110, 1591, -1762), (-1430, 6350, 775)), 3, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0305 : BasePool := (.leaf ⟨((-5255, 470, -3890), (1930,
    -5353, -3254), (-3410, -3754, 4153)), 3, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0306 : BasePool := (.node gPool5p25_pool25Part0304
    gPool5p25_pool25Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0307 : BasePool := (.node gPool5p25_pool25Part0303
    gPool5p25_pool25Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0308 : BasePool := (.leaf ⟨((-1465, -5846,
    -2578), (3670, -2935, 4570), (-5230, -422, 3929)), 3, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0309 : BasePool := (.leaf ⟨((2855, 5830, -910),
    (1030, 503, 6454), (5810, -2954, -697)), 3, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0310 : BasePool := (.node gPool5p25_pool25Part0308
    gPool5p25_pool25Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0311 : BasePool := (.leaf ⟨((-3305, -5350,
    -1850), (4310, -3767, 3194), (-3670, 394, 5417)), 3, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0312 : BasePool := (.leaf ⟨((-4105, -4970, 1190),
    (4970, -3527, 2414), (-1190, 2414, 5977)), 3, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0313 : BasePool := (.node gPool5p25_pool25Part0311
    gPool5p25_pool25Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0314 : BasePool := (.node gPool5p25_pool25Part0310
    gPool5p25_pool25Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0315 : BasePool := (.node gPool5p25_pool25Part0307
    gPool5p25_pool25Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0316 : BasePool := (.node gPool5p25_pool25Part0300
    gPool5p25_pool25Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0317 : BasePool := (.node gPool5p25_pool25Part0285
    gPool5p25_pool25Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0318 : BasePool := (.leaf ⟨((295, 842, -6494), (4310,
    -4919,
    -442), (-4930, -4250, -775)), 3, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0319 : BasePool := (.leaf ⟨((-1895, -4030, 4810), (4030,
    -4633, -2294), (4810, 2294, 3817)), 3, 5, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0320 : BasePool := (.node gPool5p25_pool25Part0318
    gPool5p25_pool25Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0321 : BasePool := (.leaf ⟨((4375, 4862, -434), (2050,
    -2359, -5762), (-4430, 3710, -3095)), 3, 5, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0322 : BasePool := (.leaf ⟨((-2695, -5450, 2450), (3130,
    -3577, -4514), (5090, -686, 4073)), 3, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0323 : BasePool := (.node gPool5p25_pool25Part0321
    gPool5p25_pool25Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0324 : BasePool := (.node gPool5p25_pool25Part0320
    gPool5p25_pool25Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0325 : BasePool := (.leaf ⟨((775, -4954, 4222), (6070,
    -985,
    -2270), (2350, 4178, 4471)), 3, 6, 4,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0326 : BasePool := (.leaf ⟨((2855, -4226, 4118), (-4030,
    1945, 4790), (-4310, -4618, -1751)), 3, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0327 : BasePool := (.node gPool5p25_pool25Part0325
    gPool5p25_pool25Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0328 : BasePool := (.leaf ⟨((-1225, 5722, 2954), (2150,
    -2471, 5678), (6070, 2030, -1415)), 3, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0329 : BasePool := (.leaf ⟨((455, -2906, 5858), (5530,
    3305,
    1210), (-3490, 4858, 2681)), 3, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0330 : BasePool := (.node gPool5p25_pool25Part0328
    gPool5p25_pool25Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0331 : BasePool := (.node gPool5p25_pool25Part0327
    gPool5p25_pool25Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0332 : BasePool := (.node gPool5p25_pool25Part0324
    gPool5p25_pool25Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0333 : BasePool := (.leaf ⟨((-2105, -2290, 5770), (6190,
    -313, 2134), (-470, 6134, 2263)), 3, 6,
    13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0334 : BasePool := (.leaf ⟨((-1303, -5654, -3050),
    (-4954,
    -1097, 4150), (-4090, 3130, -4055)), 4, 1, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0335 : BasePool := (.node gPool5p25_pool25Part0333
    gPool5p25_pool25Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0336 : BasePool := (.leaf ⟨((-5417, 3494, 1190), (2506,
    5033, -3370), (-2710, -2330, -5495)), 4, 1,
    1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0337 : BasePool := (.leaf ⟨((1415, 6070, -2030), (-6278,
    1721, 770), (1246, 1778, 6185)), 4, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0338 : BasePool := (.node gPool5p25_pool25Part0336
    gPool5p25_pool25Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0339 : BasePool := (.node gPool5p25_pool25Part0335
    gPool5p25_pool25Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0340 : BasePool := (.leaf ⟨((217, 6506, 770), (-5594,
    -217,
    3410), (3410, -770, 5545)), 4, 1, 2,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0341 : BasePool := (.leaf ⟨((-2455, -5990, 1030), (1402,
    -1639, -6190), (5914, -2098, 1895)), 4, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0342 : BasePool := (.node gPool5p25_pool25Part0340
    gPool5p25_pool25Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0343 : BasePool := (.leaf ⟨((-985, -4430, -4730), (5762,
    1591, -2690), (2966, -4562, 3655)), 4, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0344 : BasePool := (.leaf ⟨((-5417, 3194, 1850), (394,
    3767,
    -5350), (-3670, -4310, -3305)), 4, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0345 : BasePool := (.node gPool5p25_pool25Part0343
    gPool5p25_pool25Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0346 : BasePool := (.node gPool5p25_pool25Part0342
    gPool5p25_pool25Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0347 : BasePool := (.node gPool5p25_pool25Part0339
    gPool5p25_pool25Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0348 : BasePool := (.node gPool5p25_pool25Part0332
    gPool5p25_pool25Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0349 : BasePool := (.leaf ⟨((2183, -3806, 4870), (5294,
    3817, 610), (-3190, 3730,
    4345)), 4, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0350 : BasePool := (.leaf ⟨((2809, 5462, -2290), (1370,
    -3065, -5630), (-5762, 1934,
    -2455)), 4, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0351 : BasePool := (.node gPool5p25_pool25Part0349
    gPool5p25_pool25Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0352 : BasePool := (.leaf ⟨((4375, -2050, 4430), (1778,
    -4871, -4010), (4546,
    3878, -2695)), 4, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0353 : BasePool := (.leaf ⟨((-1655, 6230, 1190), (6314,
    1735, -302), (-602, 1070,
    -6439)), 4, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0354 : BasePool := (.node gPool5p25_pool25Part0352
    gPool5p25_pool25Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0355 : BasePool := (.node gPool5p25_pool25Part0351
    gPool5p25_pool25Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0356 : BasePool := (.leaf ⟨((1289, 6250, 1498), (-3898,
    1975, -4886),
    (-5110, 70, 4105)), 4, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0357 : BasePool := (.leaf ⟨((-2473, -5150, 3214), (5570,
    -3305, -1010), (2414,
    2350, 5623)), 4, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0358 : BasePool := (.node gPool5p25_pool25Part0356
    gPool5p25_pool25Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0359 : BasePool := (.leaf ⟨((919, -2050, 6158), (-1342,
    6025, 2206), (-6350,
    -1570, 425)), 4, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0360 : BasePool := (.leaf ⟨((-2233, -6110, -806), (5330,
    -2345, 3010), (-3094, 370,
    5767)), 4, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0361 : BasePool := (.node gPool5p25_pool25Part0359
    gPool5p25_pool25Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0362 : BasePool := (.node gPool5p25_pool25Part0358
    gPool5p25_pool25Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0363 : BasePool := (.node gPool5p25_pool25Part0355
    gPool5p25_pool25Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0364 : BasePool := (.leaf ⟨((1111, 6110, -2098), (-4702,
    -695,
    -4514), (-4430, 2270, 4265)), 4, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0365 : BasePool := (.leaf ⟨((5591, -2150, 2662), (1238,
    6025, 2266),
    (-3190, -1430, 5545)), 4, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0366 : BasePool := (.node gPool5p25_pool25Part0364
    gPool5p25_pool25Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0367 : BasePool := (.leaf ⟨((2951, 5782, 910), (-4550,
    1625,
    4430),
    (3682, -2626, 4745)), 4, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0368 : BasePool := (.leaf ⟨((2039, 5398, -3110), (-6070,
    985, -2270), (-1402,
    3586, 5305)), 4, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0369 : BasePool := (.node gPool5p25_pool25Part0367
    gPool5p25_pool25Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0370 : BasePool := (.node gPool5p25_pool25Part0366
    gPool5p25_pool25Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0371 : BasePool := (.leaf ⟨((599, -6482, -770), (-5390,
    -55,
    -3730),
    (3682, 974, -5335)), 4, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0372 : BasePool := (.leaf ⟨((-1511, -4702, 4310), (-5630,
    3065, 1370), (-2998,
    -3386, -4745)), 4, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0373 : BasePool := (.node gPool5p25_pool25Part0371
    gPool5p25_pool25Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0374 : BasePool := (.leaf ⟨((985, 6470, -370), (-6218,
    1049,
    1790), (1826,
    82, 6295)), 4, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0375 : BasePool := (.leaf ⟨((455, 4810, -4430), (1802,
    -4361, -4550), (-6286, -902,
    -1625)), 4, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0376 : BasePool := (.node gPool5p25_pool25Part0374
    gPool5p25_pool25Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0377 : BasePool := (.node gPool5p25_pool25Part0373
    gPool5p25_pool25Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0378 : BasePool := (.node gPool5p25_pool25Part0370
    gPool5p25_pool25Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0379 : BasePool := (.node gPool5p25_pool25Part0363
    gPool5p25_pool25Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0380 : BasePool := (.node gPool5p25_pool25Part0348
    gPool5p25_pool25Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0381 : BasePool := (.node gPool5p25_pool25Part0317
    gPool5p25_pool25Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0382 : BasePool := (.leaf ⟨((-1625, 6350,
    -70), (5998, 1511, -2170), (-2086, -602, -6185)), 4, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0383 : BasePool := (.leaf ⟨((-2791, 5038, 3130),
    (5570, 3415, -530), (-2038, 2434, -5735)), 4, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0384 : BasePool := (.node gPool5p25_pool25Part0382
    gPool5p25_pool25Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0385 : BasePool := (.leaf ⟨((-4265, -1030,
    -4870), (2182, -6151, -610), (-4474, -2018, 4345)), 4, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0386 : BasePool := (.leaf ⟨((-2585, -4846,
    3578), (-3730, 4345, 3190), (-4730, -778, -4471)), 4, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0387 : BasePool := (.node gPool5p25_pool25Part0385
    gPool5p25_pool25Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0388 : BasePool := (.node gPool5p25_pool25Part0384
    gPool5p25_pool25Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0389 : BasePool := (.leaf ⟨((-2345, -3010, 5330), (-370,
    5767, 3094), (-6110, 806, -2233)), 4, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0390 : BasePool := (.leaf ⟨((215,
    -4706, 4558), (-6530, 215, 530), (-530, -4558, -4681)), 4, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0391 : BasePool := (.node gPool5p25_pool25Part0389
    gPool5p25_pool25Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0392 : BasePool := (.leaf ⟨((-1225,
    -2954, 5722), (-6070, -1415, -2030), (2150, -5678, -2471)), 4, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0393 : BasePool := (.leaf ⟨((5495,
    -3254, -1478), (3370, 3815, 4130), (-1190, -4222, 4871)), 4, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0394 : BasePool := (.node gPool5p25_pool25Part0392
    gPool5p25_pool25Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0395 : BasePool := (.node gPool5p25_pool25Part0391
    gPool5p25_pool25Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0396 : BasePool := (.node gPool5p25_pool25Part0388
    gPool5p25_pool25Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0397 : BasePool := (.leaf ⟨((4055, 4930, -1490), (-5150,
    3863, -1234), (-50, 1934, 6263)), 4, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0398 : BasePool := (.leaf ⟨((-3625, 5458, -194), (2350,
    1769, 5858), (4930, 3170, -2935)), 4, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0399 : BasePool := (.node gPool5p25_pool25Part0397
    gPool5p25_pool25Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0400 : BasePool := (.leaf ⟨((1975, -5782, -2374), (6250,
    1799, 818), (-70, -2510, 6055)), 4, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0401 : BasePool := (.leaf ⟨((-2665,
    -5486, -2402), (-4430, 3575, -3250), (4030, 302, -5161)), 4, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0402 : BasePool := (.node gPool5p25_pool25Part0400
    gPool5p25_pool25Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0403 : BasePool := (.node gPool5p25_pool25Part0399
    gPool5p25_pool25Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0404 : BasePool := (.leaf ⟨((505, -6490, 770), (6490,
    407,
    -826), (770, 826, 6457)), 4, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0405 : BasePool := (.leaf ⟨((-1225,
    4438, 4666), (2150, 4759, -3962), (-6070, 790, -2345)), 4, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0406 : BasePool := (.node gPool5p25_pool25Part0404
    gPool5p25_pool25Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0407 : BasePool := (.leaf ⟨((-1895,
    -6190, -1030), (5090, -887, -4034), (3670, -1966, 5063)), 4, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0408 : BasePool := (.leaf ⟨((-1415,
    6074, 2018), (-5770, -2105, 2290), (2770, -1282, 5801)), 4, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0409 : BasePool := (.node gPool5p25_pool25Part0407
    gPool5p25_pool25Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0410 : BasePool := (.node gPool5p25_pool25Part0406
    gPool5p25_pool25Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0411 : BasePool := (.node gPool5p25_pool25Part0403
    gPool5p25_pool25Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0412 : BasePool := (.node gPool5p25_pool25Part0396
    gPool5p25_pool25Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0413 : BasePool := (.leaf ⟨((-2345, 4382, 4274), (-6110,
    -1399, -1918), (-370, -4670, 4585)), 4, 6,
    14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0414 : BasePool := (.leaf ⟨((-2585, 5654, 2078), (-4730,
    -505, -4510), (-3730, -3278, 4279)), 4, 6, 14,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0415 : BasePool := (.node gPool5p25_pool25Part0413
    gPool5p25_pool25Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0416 : BasePool := (.leaf ⟨((-1225, -5354, -3578), (3430,
    -3625, 4250), (-5450, -1078, 3479)), 4, 6,
    18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0417 : BasePool := (.leaf ⟨((2855, 5830, 910), (1030,
    503,
    -6454), (-5810, 2954, -697)), 4, 6, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0418 : BasePool := (.node gPool5p25_pool25Part0416
    gPool5p25_pool25Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0419 : BasePool := (.node gPool5p25_pool25Part0415
    gPool5p25_pool25Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0420 : BasePool := (.leaf ⟨((-1625, -5998, -2086),
    (-6350,
    1511, 602), (-70, 2170, -6185)), 4, 6,
    20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0421 : BasePool := (.leaf ⟨((-855, -3990, 5130), (-6270,
    -855, -1710), (1710, -5130, -3705)), 0, 0, 0,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0422 : BasePool := (.node gPool5p25_pool25Part0420
    gPool5p25_pool25Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0423 : BasePool := (.leaf ⟨((1955, 5980, -1840), (5060,
    -2645, -3220), (-3680, -460, -5405)), 3, 0,
    17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0424 : BasePool := (.leaf ⟨((-1955, -3680, 5060), (1840,
    -5405, -3220), (5980, 460, 2645)), 2, 0, 9,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0425 : BasePool := (.node gPool5p25_pool25Part0423
    gPool5p25_pool25Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0426 : BasePool := (.node gPool5p25_pool25Part0422
    gPool5p25_pool25Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0427 : BasePool := (.node gPool5p25_pool25Part0419
    gPool5p25_pool25Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0428 : BasePool := (.leaf ⟨((1449, 1518, -6210), (3450,
    5175, 2070), (5382, -3726,
    345)), 0, 4, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0429 : BasePool := (.leaf ⟨((1955, -5980, 1840), (-5060,
    -2645, -3220), (3680, -460,
    -5405)), 2, 0, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0430 : BasePool := (.node gPool5p25_pool25Part0428
    gPool5p25_pool25Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0431 : BasePool := (.leaf ⟨((345, -2070, 6210), (6210,
    -1863, -966), (2070, 5934,
    1863)), 0, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0432 : BasePool := (.leaf ⟨((5175, 1518, 3726), (-3450,
    -1449, 5382), (2070, -6210, -345)),
    0, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0433 : BasePool := (.node gPool5p25_pool25Part0431
    gPool5p25_pool25Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0434 : BasePool := (.node gPool5p25_pool25Part0430
    gPool5p25_pool25Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0435 : BasePool := (.leaf ⟨((-3611, -1840, -5152), (1840,
    5405, -3220), (5152,
    -3220, -2461)), 4, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0436 : BasePool := (.leaf ⟨((1449, -6210, -1518), (5382,
    345, 3726), (-3450, -2070,
    5175)), 0, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0437 : BasePool := (.node gPool5p25_pool25Part0435
    gPool5p25_pool25Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0438 : BasePool := (.leaf ⟨((1219, 2392, -5980), (-2392,
    5819, 1840), (5980, 1840,
    1955)), 2, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0439 : BasePool := (.leaf ⟨((-4163, 2116, -4600), (-5060,
    -1955, 3680), (-184, 5888,
    2875)), 2, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0440 : BasePool := (.node gPool5p25_pool25Part0438
    gPool5p25_pool25Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0441 : BasePool := (.node gPool5p25_pool25Part0437
    gPool5p25_pool25Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0442 : BasePool := (.node gPool5p25_pool25Part0434
    gPool5p25_pool25Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0443 : BasePool := (.node gPool5p25_pool25Part0427
    gPool5p25_pool25Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0444 : BasePool := (.node gPool5p25_pool25Part0412
    gPool5p25_pool25Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0445 : BasePool := (.leaf ⟨((-2875, 4600, -3680),
    (-5704, -3197, 460), (-1472, 3404, 5405)), 4, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0446 : BasePool := (.leaf ⟨((-5175, 2070, -3450), (3726,
    345, -5382), (-1518, -6210, -1449)), 0, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0447 : BasePool := (.node gPool5p25_pool25Part0445
    gPool5p25_pool25Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0448 : BasePool := (.leaf ⟨((3971, -1672, -4940),
    (3800, -3325, 4180), (-3572, -5396, -1045)), 2, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0449 : BasePool := (.leaf ⟨((5339, -3800, -152), (152,
    475, -6536), (3800, 5320, 475)), 4, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0450 : BasePool := (.node gPool5p25_pool25Part0448
    gPool5p25_pool25Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0451 : BasePool := (.node gPool5p25_pool25Part0447
    gPool5p25_pool25Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0452 : BasePool := (.leaf ⟨((855, -1710, -6270),
    (114, 6327, -1710), (6498, 114, 855)), 0, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0453 : BasePool := (.leaf ⟨((-5819, 2392, -1840), (2392,
    1219, -5980), (-1840, -5980, -1955)), 2, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0454 : BasePool := (.node gPool5p25_pool25Part0452
    gPool5p25_pool25Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0455 : BasePool := (.leaf ⟨((5405, -2576, 2668),
    (-1840, -5957, -2024), (3220, 920, -5635)), 4, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0456 : BasePool := (.leaf ⟨((-5355, 2220, -3060), (-60,
    -5355, -3780), (-3780, -3060, 4395)), 0, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0457 : BasePool := (.node gPool5p25_pool25Part0455
    gPool5p25_pool25Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0458 : BasePool := (.node gPool5p25_pool25Part0454
    gPool5p25_pool25Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0459 : BasePool := (.node gPool5p25_pool25Part0451
    gPool5p25_pool25Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0460 : BasePool := (.leaf ⟨((-315,
    2880, -5880), (4320, 4515, 1980), (4920, -3780, -2115)), 0, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0461 : BasePool := (.leaf ⟨((-675, -1680,
    6300), (-1680, -6075, -1800), (6300, -1800, 195)), 0, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0462 : BasePool := (.node gPool5p25_pool25Part0460
    gPool5p25_pool25Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0463 : BasePool := (.leaf ⟨((-3555,
    -2220, -5040), (-5460, 2205, 2880), (720, 5760, -3045)), 0, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0464 : BasePool := (.leaf ⟨((-5909, 2660,
    988), (2812, 5795, 1216), (-380, 1520, -6365)), 3, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0465 : BasePool := (.node gPool5p25_pool25Part0463
    gPool5p25_pool25Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0466 : BasePool := (.node gPool5p25_pool25Part0462
    gPool5p25_pool25Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0467 : BasePool := (.leaf ⟨((475,
    3800, 5320), (-6232, -1349, 1520), (1976, -5168, 3515)), 3, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0468 : BasePool := (.leaf ⟨((3435, -5220,
    -1980), (5580, 3285, 1020), (180, -2220, 6165)), 0, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0469 : BasePool := (.node gPool5p25_pool25Part0467
    gPool5p25_pool25Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0470 : BasePool := (.leaf ⟨((-2115, 6120,
    1020), (6120, 2235, -720), (-1020, 720, -6435)), 0, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0471 : BasePool := (.leaf ⟨((1465, -5570, -3130),
    (3670, -1895, 5090), (-5230, -2890, 2695)), 2, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0472 : BasePool := (.node gPool5p25_pool25Part0470
    gPool5p25_pool25Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0473 : BasePool := (.node gPool5p25_pool25Part0469
    gPool5p25_pool25Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0474 : BasePool := (.node gPool5p25_pool25Part0466
    gPool5p25_pool25Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0475 : BasePool := (.node gPool5p25_pool25Part0459
    gPool5p25_pool25Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0476 : BasePool := (.leaf ⟨((4585, -370, 4670), (-1030,
    6295, 1510), (-4570, -1790, 4345)), 4, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0477 : BasePool := (.leaf ⟨((-2665, 5830, -1370), (4030,
    2855, 4310), (4430, 910, -4745)), 4, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0478 : BasePool := (.node gPool5p25_pool25Part0476
    gPool5p25_pool25Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0479 : BasePool := (.leaf ⟨((-189, 6552, 60), (-5352,
    -189,
    3780), (3780, 60, 5355)), 0, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0480 : BasePool := (.leaf ⟨((5595,
    -1080, 3240), (3240, 3645, -4380), (-1080, 5340, 3645)), 0, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0481 : BasePool := (.node gPool5p25_pool25Part0479
    gPool5p25_pool25Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0482 : BasePool := (.node gPool5p25_pool25Part0478
    gPool5p25_pool25Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0483 : BasePool := (.leaf ⟨((195, 6300, 1800), (6300,
    -675,
    1680), (1800, 1680, -6075)), 0, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0484 : BasePool := (.leaf ⟨((2235,
    -6120, 720), (-6120, -2115, 1020), (-720, -1020, -6435)), 0, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0485 : BasePool := (.node gPool5p25_pool25Part0483
    gPool5p25_pool25Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0486 : BasePool := (.leaf ⟨((-2115, 3780, -4920), (-1980,
    4515, 4320), (5880, 2880, -315)), 0, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0487 : BasePool := (.leaf ⟨((765, -2220, 6120), (-6420,
    765,
    1080), (-1080, -6120, -2085)), 0, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0488 : BasePool := (.node gPool5p25_pool25Part0486
    gPool5p25_pool25Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0489 : BasePool := (.node gPool5p25_pool25Part0485
    gPool5p25_pool25Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0490 : BasePool := (.node gPool5p25_pool25Part0482
    gPool5p25_pool25Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0491 : BasePool := (.leaf ⟨((4745, 1490, 4270), (4090,
    -4055, -3130), (1930, 4930, -3865)), 2, 0,
    5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0492 : BasePool := (.leaf ⟨((6295, 370, 1790), (1030,
    4585,
    -4570), (-1510, 4670, 4345)), 2, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0493 : BasePool := (.node gPool5p25_pool25Part0491
    gPool5p25_pool25Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0494 : BasePool := (.leaf ⟨((-2105, 470, -6190), (1630,
    -6265, -1030), (-5990, -1870, 1895)), 4, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0495 : BasePool := (.leaf ⟨((-695, 2270, 6110), (-6470,
    -985, -370), (790, -6070, 2345)), 4, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0496 : BasePool := (.node gPool5p25_pool25Part0494
    gPool5p25_pool25Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0497 : BasePool := (.node gPool5p25_pool25Part0493
    gPool5p25_pool25Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0498 : BasePool := (.leaf ⟨((-6455, 530, 1010), (-1030,
    -215, -6470), (-490, -6530, 295)), 4, 0, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0499 : BasePool := (.leaf ⟨((765, 1080, -6420), (5448,
    -3645, 36), (-3564, -5340, -1323)), 0, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0500 : BasePool := (.node gPool5p25_pool25Part0498
    gPool5p25_pool25Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0501 : BasePool := (.leaf ⟨((-3165, 1188, 5616), (-3780,
    4395, -3060), (-4320, -4716, -1437)), 0, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0502 : BasePool := (.leaf ⟨((-4515, -1008, 4644), (2880,
    4515, 3780), (-3780, 4644, -2667)), 0, 6, 14,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0503 : BasePool := (.node gPool5p25_pool25Part0501
    gPool5p25_pool25Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0504 : BasePool := (.node gPool5p25_pool25Part0500
    gPool5p25_pool25Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0505 : BasePool := (.node gPool5p25_pool25Part0497
    gPool5p25_pool25Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0506 : BasePool := (.node gPool5p25_pool25Part0490
    gPool5p25_pool25Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0507 : BasePool := (.node gPool5p25_pool25Part0475
    gPool5p25_pool25Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0508 : BasePool := (.node gPool5p25_pool25Part0444
    gPool5p25_pool25Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0509 : BasePool := (.node gPool5p25_pool25Part0381
    gPool5p25_pool25Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p25_pool25Part0510 : BasePool := (.node gPool5p25_pool25Part0254
    gPool5p25_pool25Part0509)

/-- Generated certificate root. -/
noncomputable def pool25 : BasePool := gPool5p25_pool25Part0510

theorem pool25_ok : poolValid 19 23 dirs19 dirs23 pool25 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
