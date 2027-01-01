/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p3 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool3` for the quad geo pool5p3 case. -/
noncomputable abbrev gPool5p3_pool3_part_0000 : BasePool := (.leaf ⟨((5355, 3780, 60), (3612, -5085,
    -2016), (-1116, 1680, -6237)), 0, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0001 : BasePool := (.leaf ⟨((6435, -720, 1020), (-1248,
    -3555,
    5364), (-36, -5460, -3627)), 0, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0002 : BasePool := (.node gPool5p3_pool3_part_0000
    gPool5p3_pool3_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0003 : BasePool := (.leaf ⟨((6075, 1680, 1800), (432,
    -5445,
    3624), (2424, -3240, -5157)), 0, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0004 : BasePool := (.leaf ⟨((-2403, 5760, 2004), (6096,
    2205,
    972),
    (180, 2220, -6165)), 0, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0005 : BasePool := (.node gPool5p3_pool3_part_0003
    gPool5p3_pool3_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0006 : BasePool := (.node gPool5p3_pool3_part_0002
    gPool5p3_pool3_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0007 : BasePool := (.leaf ⟨((-939, 5220, 3852), (6300,
    -195,
    1800), (1548, 3960, -4989)), 0, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0008 : BasePool := (.leaf ⟨((3843, 2220, -4824), (5076,
    -3285,
    2532),
    (-1560, -5220, -3645)), 0, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0009 : BasePool := (.node gPool5p3_pool3_part_0007
    gPool5p3_pool3_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0010 : BasePool := (.leaf ⟨((-765, 2220, 6120), (-2988,
    5355,
    -2316), (-5784, -3060, 387)), 0, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0011 : BasePool := (.leaf ⟨((1923, 180, -6264), (5364,
    -3435,
    1548),
    (-3240, -5580, -1155)), 0, 3, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0012 : BasePool := (.node gPool5p3_pool3_part_0010
    gPool5p3_pool3_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0013 : BasePool := (.node gPool5p3_pool3_part_0009
    gPool5p3_pool3_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0014 : BasePool := (.node gPool5p3_pool3_part_0006
    gPool5p3_pool3_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0015 : BasePool := (.leaf ⟨((5379, -2772, 2520),
    (-2772, 21, 5940), (-2520, -5940, -1155)), 0, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0016 : BasePool := (.leaf ⟨((-5949, -2268, -1560),
    (-2532, 3051, 5220), (-1080, 5340, -3645)), 0, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0017 : BasePool := (.node gPool5p3_pool3_part_0015
    gPool5p3_pool3_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0018 : BasePool := (.leaf ⟨((5973, 1836,
    -1980), (-2700, 4125, -4320), (36, 4752, 4515)), 0, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0019 : BasePool := (.leaf ⟨((-6075, 1800, -1680),
    (264, 4923, 4320), (2448, 3936, -4635)), 0, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0020 : BasePool := (.node gPool5p3_pool3_part_0018
    gPool5p3_pool3_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0021 : BasePool := (.node gPool5p3_pool3_part_0017
    gPool5p3_pool3_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0022 : BasePool := (.leaf ⟨((5379, 3528,
    -1260), (-3528, 4029, -3780), (-1260, 3780, 5205)), 0, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0023 : BasePool := (.leaf ⟨((-5085, 3780,
    -1680), (924, -1557, -6300), (-4032, -5124, 675)), 0, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0024 : BasePool := (.node gPool5p3_pool3_part_0022
    gPool5p3_pool3_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0025 : BasePool := (.leaf ⟨((-5445,
    -3240, 1680), (-600, 3771, 5328), (-3600, 4272, -3429)), 0, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0026 : BasePool := (.leaf ⟨((-5445, -3600,
    -600), (1680, -3429, 5328), (-3240, 4272, 3771)), 0, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0027 : BasePool := (.node gPool5p3_pool3_part_0025
    gPool5p3_pool3_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0028 : BasePool := (.node gPool5p3_pool3_part_0024
    gPool5p3_pool3_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0029 : BasePool := (.node gPool5p3_pool3_part_0021
    gPool5p3_pool3_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0030 : BasePool := (.node gPool5p3_pool3_part_0014
    gPool5p3_pool3_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0031 : BasePool := (.leaf ⟨((-5085, 4032, -924), (1680,
    675,
    -6300), (-3780, -5124, -1557)), 0, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0032 : BasePool := (.leaf ⟨((3045, -5328, -2304), (-720,
    2235,
    -6120), (5760, 3096, 453)), 0, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0033 : BasePool := (.node gPool5p3_pool3_part_0031
    gPool5p3_pool3_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0034 : BasePool := (.leaf ⟨((6435, -1248, 36), (-720,
    -3555,
    5460), (-1020, -5364, -3627)), 0, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0035 : BasePool := (.leaf ⟨((-6525, -372, 504), (-180,
    6165,
    2220), (-600, 2196, -6147)), 0, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0036 : BasePool := (.node gPool5p3_pool3_part_0034
    gPool5p3_pool3_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0037 : BasePool := (.node gPool5p3_pool3_part_0033
    gPool5p3_pool3_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0038 : BasePool := (.leaf ⟨((4635, 2448, -3936), (-1680,
    6075,
    1800), (4320, -264, 4923)), 0, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0039 : BasePool := (.leaf ⟨((-2235, 4248, 4464), (-6120,
    -2085, -1080), (720, -4536, 4677)), 0, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0040 : BasePool := (.node gPool5p3_pool3_part_0038
    gPool5p3_pool3_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0041 : BasePool := (.leaf ⟨((-3285, -3852, 4164), (2220,
    3555,
    5040), (-5220, 3936, -477)), 0, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0042 : BasePool := (.leaf ⟨((6435, 384, -1188), (-720,
    6237,
    -1884), (1020, 1980, 6165)), 0, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0043 : BasePool := (.node gPool5p3_pool3_part_0041
    gPool5p3_pool3_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0044 : BasePool := (.node gPool5p3_pool3_part_0040
    gPool5p3_pool3_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0045 : BasePool := (.node gPool5p3_pool3_part_0037
    gPool5p3_pool3_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0046 : BasePool := (.leaf ⟨((-2205, 5460, 2880), (5940,
    2709,
    -588), (-1680, 2412, -5859)), 0, 5,
    17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0047 : BasePool := (.leaf ⟨((6165, 972, 2004), (-2220,
    2205,
    5760), (180, -6096, 2403)), 0, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0048 : BasePool := (.node gPool5p3_pool3_part_0046
    gPool5p3_pool3_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0049 : BasePool := (.leaf ⟨((2115, -5508, -2856), (-1020,
    -3285, 5580), (-6120, -1356, -1917)), 0, 6, 4,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0050 : BasePool := (.leaf ⟨((-5595, -1080, 3240), (-1080,
    6459, 288), (-3240, -288, -5691)), 0, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0051 : BasePool := (.node gPool5p3_pool3_part_0049
    gPool5p3_pool3_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0052 : BasePool := (.node gPool5p3_pool3_part_0048
    gPool5p3_pool3_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0053 : BasePool := (.leaf ⟨((6075, -432, -2424), (-1680,
    -5445, -3240), (-1800, 3624, -5157)), 0,
    6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0054 : BasePool := (.leaf ⟨((5355, -3612, 1116), (3780,
    5085,
    -1680), (60, 2016, 6237)), 0, 6, 13,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0055 : BasePool := (.node gPool5p3_pool3_part_0053
    gPool5p3_pool3_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0056 : BasePool := (.leaf ⟨((6075, -2448, 264), (1680,
    4635,
    4320), (-1800, -3936, 4923)), 0, 6, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0057 : BasePool := (.leaf ⟨((-405, 4380, 4860), (-3780,
    -4131,
    3408), (5340, -2592, 2781)), 0, 6, 15,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0058 : BasePool := (.node gPool5p3_pool3_part_0056
    gPool5p3_pool3_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0059 : BasePool := (.node gPool5p3_pool3_part_0055
    gPool5p3_pool3_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0060 : BasePool := (.node gPool5p3_pool3_part_0052
    gPool5p3_pool3_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0061 : BasePool := (.node gPool5p3_pool3_part_0045
    gPool5p3_pool3_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0062 : BasePool := (.node gPool5p3_pool3_part_0030
    gPool5p3_pool3_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0063 : BasePool := (.leaf ⟨((5355, 3612, -1116), (-3780,
    5085,
    -1680), (-60, 2016, 6237)), 0, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0064 : BasePool := (.leaf ⟨((-5475, -2772, -2304), (-180,
    4395, -4860),
    (3600, -3996, -3747)), 0, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0065 : BasePool := (.node gPool5p3_pool3_part_0063
    gPool5p3_pool3_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0066 : BasePool := (.leaf ⟨((-1155, -1548, 6264), (-5580,
    3435,
    -180), (-3240, -5364, -1923)), 0, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0067 : BasePool := (.leaf ⟨((-5475, -2304, 2772), (-3600,
    3747,
    -3996), (-180, -4860, -4395)), 0, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0068 : BasePool := (.node gPool5p3_pool3_part_0066
    gPool5p3_pool3_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0069 : BasePool := (.node gPool5p3_pool3_part_0065
    gPool5p3_pool3_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0070 : BasePool := (.leaf ⟨((-3285, 3852, 4164),
    (-2220, 3555, -5040), (-5220, -3936, -477)), 0, 6, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0071 : BasePool := (.leaf ⟨((-4293, 576, -4920),
    (4800, -1125, -4320), (-1224, -6432, 315)), 0, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0072 : BasePool := (.node gPool5p3_pool3_part_0070
    gPool5p3_pool3_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0073 : BasePool := (.leaf ⟨((4293, 2424, -4320),
    (-3960, -1755, -4920), (-2976, 5832, 315)), 0, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0074 : BasePool := (.leaf ⟨((-6237, -2016, 60), (1680,
    -5085, 3780), (-1116, 3612, 5355)), 0, 1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0075 : BasePool := (.node gPool5p3_pool3_part_0073
    gPool5p3_pool3_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0076 : BasePool := (.node gPool5p3_pool3_part_0072
    gPool5p3_pool3_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0077 : BasePool := (.node gPool5p3_pool3_part_0069
    gPool5p3_pool3_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0078 : BasePool := (.leaf ⟨((-6237,
    -1680, -1116), (2016, -5085, -3612), (60, -3780, 5355)), 0, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0079 : BasePool := (.leaf ⟨((4437, -2220,
    -4284), (4716, 765, 4488), (-1020, -6120, 2115)), 0, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0080 : BasePool := (.node gPool5p3_pool3_part_0078
    gPool5p3_pool3_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0081 : BasePool := (.leaf ⟨((6459, 1080,
    -288), (1080, -5595, 3240), (288, -3240, -5691)), 0, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0082 : BasePool := (.leaf ⟨((-4893, -2880, 3276),
    (4176, -4515, 2268), (1260, 3780, 5205)), 0, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0083 : BasePool := (.node gPool5p3_pool3_part_0081
    gPool5p3_pool3_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0084 : BasePool := (.node gPool5p3_pool3_part_0080
    gPool5p3_pool3_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0085 : BasePool := (.leaf ⟨((2205, -2220,
    -5760), (-972, -6165, 2004), (-6096, 180, -2403)), 0, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0086 : BasePool := (.leaf ⟨((-5931, -2700,
    -708), (-2220, 3555, 5040), (-1692, 4800, -4131)), 0, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0087 : BasePool := (.node gPool5p3_pool3_part_0085
    gPool5p3_pool3_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0088 : BasePool := (.leaf ⟨((3843, 1560,
    -5076), (4824, -3645, 2532), (-2220, -5220, -3285)), 0, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0089 : BasePool := (.leaf ⟨((6147, 600,
    -2196), (504, -6525, -372), (-2220, 180, -6165)), 0, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0090 : BasePool := (.node gPool5p3_pool3_part_0088
    gPool5p3_pool3_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0091 : BasePool := (.node gPool5p3_pool3_part_0087
    gPool5p3_pool3_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0092 : BasePool := (.node gPool5p3_pool3_part_0084
    gPool5p3_pool3_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0093 : BasePool := (.node gPool5p3_pool3_part_0077
    gPool5p3_pool3_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0094 : BasePool := (.leaf ⟨((5013, 3516, -2340), (-3780,
    2115,
    -4920), (-1884, 5112, 3645)), 0, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0095 : BasePool := (.leaf ⟨((3555, -5460, -720), (2700,
    981,
    5892), (-4800, -3492, 2781)), 0, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0096 : BasePool := (.node gPool5p3_pool3_part_0094
    gPool5p3_pool3_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0097 : BasePool := (.leaf ⟨((3045, -5328, 2304), (-720,
    2235,
    6120), (-5760, -3096, 453)), 0, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0098 : BasePool := (.leaf ⟨((1155, -6408, -756), (2520,
    1155,
    -5940), (5940, 756, 2667)), 0, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0099 : BasePool := (.node gPool5p3_pool3_part_0097
    gPool5p3_pool3_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0100 : BasePool := (.node gPool5p3_pool3_part_0096
    gPool5p3_pool3_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0101 : BasePool := (.leaf ⟨((3555, -2700, 4800), (2220,
    5931,
    1692), (-5040, 708, 4131)), 0, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0102 : BasePool := (.leaf ⟨((-2235, 5328, 3096), (720,
    -3045,
    5760), (6120, 2304, 453)), 0, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0103 : BasePool := (.node gPool5p3_pool3_part_0101
    gPool5p3_pool3_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0104 : BasePool := (.leaf ⟨((4871, 1478, 4130), (1190,
    5495,
    -3370), (-4222, 3254, 3815)), 1, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0105 : BasePool := (.leaf ⟨((2423,
    -3886, -4690), (-3886, -4873, 2030), (-4690, 2030, -4105)), 1, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0106 : BasePool := (.node gPool5p3_pool3_part_0104
    gPool5p3_pool3_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0107 : BasePool := (.node gPool5p3_pool3_part_0103
    gPool5p3_pool3_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0108 : BasePool := (.node gPool5p3_pool3_part_0100
    gPool5p3_pool3_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0109 : BasePool := (.leaf ⟨((-2681, 4942, 3370), (-5090,
    55,
    -4130), (-3142, -4306, 3815)), 1, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0110 : BasePool := (.leaf ⟨((-6281, 1342, -1310), (1870,
    4135,
    -4730), (-142, -4906, -4345)), 1, 1, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0111 : BasePool := (.node gPool5p3_pool3_part_0109
    gPool5p3_pool3_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0112 : BasePool := (.leaf ⟨((-697, 2954, 5810), (6454,
    -503,
    1030), (910, 5830, -2855)), 1, 1, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0113 : BasePool := (.leaf ⟨((5591, -2662, 2150), (-3190,
    -5545, 1430), (1238, -2266, -6025)), 1, 1, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0114 : BasePool := (.node gPool5p3_pool3_part_0112
    gPool5p3_pool3_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0115 : BasePool := (.node gPool5p3_pool3_part_0111
    gPool5p3_pool3_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0116 : BasePool := (.leaf ⟨((-5495, -3410, -1070), (-238,
    -1609, 6350), (-3566, 5362, 1225)), 1, 1,
    20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0117 : BasePool := (.leaf ⟨((-6505, -790, 170), (58, 919,
    6490), (-806, 6442, -905)), 1, 1, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0118 : BasePool := (.node gPool5p3_pool3_part_0116
    gPool5p3_pool3_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0119 : BasePool := (.leaf ⟨((3337, -4670, 3166), (-5090,
    -905,
    4030), (-2434, -4510, -4087)), 1, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0120 : BasePool := (.leaf ⟨((6263, 1790, 734), (-1730,
    6295,
    -590), (-866, 370, 6487)), 1, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0121 : BasePool := (.node gPool5p3_pool3_part_0119
    gPool5p3_pool3_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0122 : BasePool := (.node gPool5p3_pool3_part_0118
    gPool5p3_pool3_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0123 : BasePool := (.node gPool5p3_pool3_part_0115
    gPool5p3_pool3_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0124 : BasePool := (.node gPool5p3_pool3_part_0108
    gPool5p3_pool3_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0125 : BasePool := (.node gPool5p3_pool3_part_0093
    gPool5p3_pool3_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0126 : BasePool := (.node gPool5p3_pool3_part_0062
    gPool5p3_pool3_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0127 : BasePool := (.leaf ⟨((3655, 1570, -5210), (5294,
    425,
    3842),
    (1258, -6350, -1031)), 1, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0128 : BasePool := (.leaf ⟨((6361, 1030, -1202), (202,
    -5465,
    -3614),
    (-1570, 3470, -5335)), 1, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0129 : BasePool := (.node gPool5p3_pool3_part_0127
    gPool5p3_pool3_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0130 : BasePool := (.leaf ⟨((5335, 2170, 3130), (-1834,
    6185,
    -1162), (-3338, 70, 5641)), 1, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0131 : BasePool := (.leaf ⟨((3529, -3890, 3922), (3778,
    5095,
    1654),
    (-4030, 1370, 4985)), 1, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0132 : BasePool := (.node gPool5p3_pool3_part_0130
    gPool5p3_pool3_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0133 : BasePool := (.node gPool5p3_pool3_part_0129
    gPool5p3_pool3_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0134 : BasePool := (.leaf ⟨((-5881, -1930, -2158), (-842,
    5815, -2906), (2770, -2330, -5465)), 1, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0135 : BasePool := (.leaf ⟨((4583, 1850, -4306), (3110,
    3305,
    4730), (3506, -5350, 1433)), 1, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0136 : BasePool := (.node gPool5p3_pool3_part_0134
    gPool5p3_pool3_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0137 : BasePool := (.leaf ⟨((-4151, 4150, -2918), (-1018,
    -4375, -4774), (-4970, -2570, 3415)), 1, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0138 : BasePool := (.leaf ⟨((6439, -1010, -698), (1202,
    5945, 2486), (250, -2570, 6025)), 1, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0139 : BasePool := (.node gPool5p3_pool3_part_0137
    gPool5p3_pool3_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0140 : BasePool := (.node gPool5p3_pool3_part_0136
    gPool5p3_pool3_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0141 : BasePool := (.node gPool5p3_pool3_part_0133
    gPool5p3_pool3_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0142 : BasePool := (.leaf ⟨((4999, 4090,
    -1118), (-4118, 5095, 226), (1010, 530, 6455)), 1, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0143 : BasePool := (.leaf ⟨((-377, -1430, -6386),
    (-3190, -5545, 1430), (-5714, 3190, -377)), 1, 2, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0144 : BasePool := (.node gPool5p3_pool3_part_0142
    gPool5p3_pool3_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0145 : BasePool := (.leaf ⟨((-4937, 4030,
    1534), (3250, 1945, 5350), (2834, 4790, -3463)), 1, 2, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0146 : BasePool := (.leaf ⟨((5705, 3170, -610),
    (1246, -3305, -5522), (-2978, 4690, -3479)), 1, 2, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0147 : BasePool := (.node gPool5p3_pool3_part_0145
    gPool5p3_pool3_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0148 : BasePool := (.node gPool5p3_pool3_part_0144
    gPool5p3_pool3_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0149 : BasePool := (.leaf ⟨((5945,
    530, -2710), (734, -6505, 338), (-2662, -610, -5959)), 1, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0150 : BasePool := (.leaf ⟨((5417, 1850,
    3194), (3670, -3305, -4310), (394, 5350, -3767)), 1, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0151 : BasePool := (.node gPool5p3_pool3_part_0149
    gPool5p3_pool3_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0152 : BasePool := (.leaf ⟨((6169, 2050,
    -842), (1742, -6025, -1906), (-1370, 1570, -6215)), 1, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0153 : BasePool := (.leaf ⟨((4471, 3190,
    -3578), (778, 4345, 4846), (4730, -3730, 2585)), 1, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0154 : BasePool := (.node gPool5p3_pool3_part_0152
    gPool5p3_pool3_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0155 : BasePool := (.node gPool5p3_pool3_part_0151
    gPool5p3_pool3_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0156 : BasePool := (.node gPool5p3_pool3_part_0148
    gPool5p3_pool3_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0157 : BasePool := (.node gPool5p3_pool3_part_0141
    gPool5p3_pool3_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0158 : BasePool := (.leaf ⟨((-6265, -1870, 470), (686,
    -3655,
    -5398), (1802, -5110, 3689)), 1, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0159 : BasePool := (.leaf ⟨((-5815, -2830, 1070), (706,
    985,
    6442), (-2942, 5830, -569)), 1, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0160 : BasePool := (.node gPool5p3_pool3_part_0158
    gPool5p3_pool3_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0161 : BasePool := (.leaf ⟨((-503, 5350, 3754), (-5210,
    1945,
    -3470), (-3946, -3250, 4103)), 1, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0162 : BasePool := (.leaf ⟨((-2087, -770, 6166), (-2050,
    -6055, -1450), (5866, -2390, 1687)), 1, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0163 : BasePool := (.node gPool5p3_pool3_part_0161
    gPool5p3_pool3_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0164 : BasePool := (.node gPool5p3_pool3_part_0160
    gPool5p3_pool3_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0165 : BasePool := (.leaf ⟨((-4055, 3130, 4090), (-1766,
    -5735, 2638), (4838, 530, 4391)), 1, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0166 : BasePool := (.leaf ⟨((-1655, 4270, 4690), (2786,
    -3865,
    4502), (5698, 3130, -839)), 1, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0167 : BasePool := (.node gPool5p3_pool3_part_0165
    gPool5p3_pool3_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0168 : BasePool := (.leaf ⟨((-3113, 5230, 2434), (-3250,
    695,
    -5650), (-4766, -3890, 2263)), 1, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0169 : BasePool := (.leaf ⟨((4135, -4730, 1870), (-4906,
    -4345, -142), (1342, -1310, -6281)), 1, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0170 : BasePool := (.node gPool5p3_pool3_part_0168
    gPool5p3_pool3_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0171 : BasePool := (.node gPool5p3_pool3_part_0167
    gPool5p3_pool3_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0172 : BasePool := (.node gPool5p3_pool3_part_0164
    gPool5p3_pool3_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0173 : BasePool := (.leaf ⟨((-5753, -3110, -446), (-3050,
    5305, 2350), (-754, 2270, -6103)),
    1, 3, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0174 : BasePool := (.leaf ⟨((3415, -530, -5570), (2434,
    -5735,
    2038), (-5038, -3130, -2791)), 1, 3,
    19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0175 : BasePool := (.node gPool5p3_pool3_part_0173
    gPool5p3_pool3_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0176 : BasePool := (.leaf ⟨((-4249, 1730, 4682), (-3682,
    3065,
    -4474), (-3370, -5530, -1015)), 1,
    3, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0177 : BasePool := (.leaf ⟨((5159, 2390, -3262), (1562,
    -6055,
    -1966), (-3730, 770, -5335)), 1, 3,
    19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0178 : BasePool := (.node gPool5p3_pool3_part_0176
    gPool5p3_pool3_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0179 : BasePool := (.node gPool5p3_pool3_part_0175
    gPool5p3_pool3_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0180 : BasePool := (.leaf ⟨((1961, -898, -6190), (-3890,
    -5255, -470), (-4898, 3814,
    -2105)), 1, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0181 : BasePool := (.leaf ⟨((-1639, -2098, 5990), (-6190,
    1895, -1030), (-1402, -5914,
    -2455)), 1, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0182 : BasePool := (.node gPool5p3_pool3_part_0180
    gPool5p3_pool3_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0183 : BasePool := (.leaf ⟨((-4745, -1490, 4270), (-3998,
    -1511, -4970), (2114,
    -6202, 185)), 1, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0184 : BasePool := (.leaf ⟨((5047, 4054, 1030), (4154,
    -5047,
    -490), (490, 1030,
    -6455)), 1, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0185 : BasePool := (.node gPool5p3_pool3_part_0183
    gPool5p3_pool3_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0186 : BasePool := (.node gPool5p3_pool3_part_0182
    gPool5p3_pool3_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0187 : BasePool := (.node gPool5p3_pool3_part_0179
    gPool5p3_pool3_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0188 : BasePool := (.node gPool5p3_pool3_part_0172
    gPool5p3_pool3_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0189 : BasePool := (.node gPool5p3_pool3_part_0157
    gPool5p3_pool3_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0190 : BasePool := (.leaf ⟨((-503, 3754, 5350),
    (-3946, 4103, -3250), (-5210, -3470, 1945)), 1, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0191 : BasePool := (.leaf ⟨((-5689, -898, -3130),
    (3250, -1175, -5570), (202, -6386, 1465)), 1, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0192 : BasePool := (.node gPool5p3_pool3_part_0190
    gPool5p3_pool3_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0193 : BasePool := (.leaf ⟨((5545, -3410, -770),
    (3058, 5431, -2030), (1694, 1358, 6185)), 1, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0194 : BasePool := (.leaf ⟨((6025, 2350, -1070), (862,
    -4391, -4790), (-2434, 4262, -4345)), 1, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0195 : BasePool := (.node gPool5p3_pool3_part_0193
    gPool5p3_pool3_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0196 : BasePool := (.node gPool5p3_pool3_part_0192
    gPool5p3_pool3_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0197 : BasePool := (.leaf ⟨((1511, -5998,
    -2170), (-6350, -1625, 70), (-602, 2086, -6185)), 1, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0198 : BasePool := (.leaf ⟨((-4601, -2582,
    -3890), (-1510, -4345, 4670), (-4418, 4174, 2455)), 1, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0199 : BasePool := (.node gPool5p3_pool3_part_0197
    gPool5p3_pool3_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0200 : BasePool := (.leaf ⟨((4873,
    -4214, 1210), (-1414, -3223, -5530), (4150, 3850, -3305)), 1, 4, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0201 : BasePool := (.leaf ⟨((-697, 6146,
    -2170), (4046, -1303, -4990), (-5110, -1870, -3655)), 1, 4, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0202 : BasePool := (.node gPool5p3_pool3_part_0200
    gPool5p3_pool3_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0203 : BasePool := (.node gPool5p3_pool3_part_0199
    gPool5p3_pool3_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0204 : BasePool := (.node gPool5p3_pool3_part_0196
    gPool5p3_pool3_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0205 : BasePool := (.leaf ⟨((-601, 6518, 350), (1190, 455,
    -6430), (-6418, -526, -1225)), 1, 4, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0206 : BasePool := (.leaf ⟨((-6407, -674, 1210), (-926,
    6343,
    -1370), (-1030, -1510, -6295)), 1, 4, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0207 : BasePool := (.node gPool5p3_pool3_part_0205
    gPool5p3_pool3_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0208 : BasePool := (.leaf ⟨((-1625, 6298, 814), (3050,
    1511,
    -5602), (-5570, -1010, -3305)), 1, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0209 : BasePool := (.leaf ⟨((-3655, 5294, -1258), (1570,
    -425,
    -6350), (-5210, -3842, -1031)), 1, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0210 : BasePool := (.node gPool5p3_pool3_part_0208
    gPool5p3_pool3_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0211 : BasePool := (.node gPool5p3_pool3_part_0207
    gPool5p3_pool3_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0212 : BasePool := (.leaf ⟨((-3305, 4858, -2906), (1210,
    -2681, -5858), (-5530, -3490, 455)), 1, 5, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0213 : BasePool := (.leaf ⟨((-2585, -146, 6022), (-1730,
    6295,
    -590), (-5770, -1822, -2521)), 1, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0214 : BasePool := (.node gPool5p3_pool3_part_0212
    gPool5p3_pool3_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0215 : BasePool := (.leaf ⟨((-5095, -3934, 1238), (2030,
    -4105, -4690), (3590, -3262, 4409)), 1, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0216 : BasePool := (.leaf ⟨((-775, -442, 6494), (4250,
    4919,
    842), (-4930, 4310, -295)), 1, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0217 : BasePool := (.node gPool5p3_pool3_part_0215
    gPool5p3_pool3_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0218 : BasePool := (.node gPool5p3_pool3_part_0214
    gPool5p3_pool3_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0219 : BasePool := (.node gPool5p3_pool3_part_0211
    gPool5p3_pool3_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0220 : BasePool := (.node gPool5p3_pool3_part_0204
    gPool5p3_pool3_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0221 : BasePool := (.leaf ⟨((-4345, -1594, -4642), (-4570,
    3575, 3050), (1790, 5258,
    -3481)), 1, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0222 : BasePool := (.leaf ⟨((2695, -2450, -5450), (4430,
    -3193, 3626), (-4010, -5174,
    343)), 1, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0223 : BasePool := (.node gPool5p3_pool3_part_0221
    gPool5p3_pool3_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0224 : BasePool := (.leaf ⟨((-4745, 3682, 2626), (-910,
    2951,
    -5782), (-4430, -4550,
    -1625)), 1, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0225 : BasePool := (.leaf ⟨((5495, 1982, -2974), (-3490,
    4151,
    -3682), (770, 4670, 4535)),
    1, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0226 : BasePool := (.node gPool5p3_pool3_part_0224
    gPool5p3_pool3_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0227 : BasePool := (.node gPool5p3_pool3_part_0223
    gPool5p3_pool3_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0228 : BasePool := (.leaf ⟨((-5255, 3394, -1958), (-1570,
    -4825, -4150), (-3590,
    -2858, 4681)), 1, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0229 : BasePool := (.leaf ⟨((1225, -3578, -5354), (-5450,
    -3479, 1078), (-3430,
    4250, -3625)), 1, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0230 : BasePool := (.node gPool5p3_pool3_part_0228
    gPool5p3_pool3_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0231 : BasePool := (.leaf ⟨((1655, -4690, -4270), (-4270,
    -4087, 2834),
    (-4690, 2066, -4087)), 1, 5, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0232 : BasePool := (.leaf ⟨((5255, -1570, 3590), (2830,
    -2633,
    -5294),
    (2710, 5794, -1433)), 1, 5, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0233 : BasePool := (.node gPool5p3_pool3_part_0231
    gPool5p3_pool3_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0234 : BasePool := (.node gPool5p3_pool3_part_0230
    gPool5p3_pool3_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0235 : BasePool := (.node gPool5p3_pool3_part_0227
    gPool5p3_pool3_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0236 : BasePool := (.leaf ⟨((-5945, 250, -2750),
    (1450, -5273, -3614), (-2350, -3886, 4727)), 1, 5, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0237 : BasePool := (.leaf ⟨((2455, -4670, -3890),
    (5410, -233, 3694), (-2770, -4594, 3767)), 1, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0238 : BasePool := (.node gPool5p3_pool3_part_0236
    gPool5p3_pool3_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0239 : BasePool := (.leaf ⟨((-6505, 734, 338),
    (530, 5945, -2710), (-610, -2662, -5959)), 1, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0240 : BasePool := (.leaf ⟨((-5945, -1850, 2050), (-250,
    5207, 3974), (-2750, 3526, -4793)), 1, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0241 : BasePool := (.node gPool5p3_pool3_part_0239
    gPool5p3_pool3_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0242 : BasePool := (.node gPool5p3_pool3_part_0238
    gPool5p3_pool3_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0243 : BasePool := (.leaf ⟨((3575, -5494, -58),
    (-4570, -2935, -3670), (3050, 2042, -5431)), 1, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0244 : BasePool := (.leaf ⟨((-5815, 2942, -706),
    (1070, 569, -6442), (-2830, -5830, -985)), 1, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0245 : BasePool := (.node gPool5p3_pool3_part_0243
    gPool5p3_pool3_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0246 : BasePool := (.leaf ⟨((1895, -6274, -118),
    (5570, 1625, 3050), (-2890, -982, 5801)), 1, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0247 : BasePool := (.leaf ⟨((-3305, 5602, 814), (-1010,
    -1511, 6298), (5570, 3050, 1625)), 1, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0248 : BasePool := (.node gPool5p3_pool3_part_0246
    gPool5p3_pool3_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0249 : BasePool := (.node gPool5p3_pool3_part_0245
    gPool5p3_pool3_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0250 : BasePool := (.node gPool5p3_pool3_part_0242
    gPool5p3_pool3_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0251 : BasePool := (.node gPool5p3_pool3_part_0235
    gPool5p3_pool3_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0252 : BasePool := (.node gPool5p3_pool3_part_0220
    gPool5p3_pool3_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0253 : BasePool := (.node gPool5p3_pool3_part_0189
    gPool5p3_pool3_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0254 : BasePool := (.node gPool5p3_pool3_part_0126
    gPool5p3_pool3_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0255 : BasePool := (.leaf ⟨((5465, 2906, -2158), (2330,
    -5815,
    -1930), (-2770, 842, -5881)), 1, 6,
    15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0256 : BasePool := (.leaf ⟨((-5335, -142, 3806), (-3470,
    -2519, -4958), (1570, -6050, 1975)), 1, 6, 16,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0257 : BasePool := (.node gPool5p3_pool3_part_0255
    gPool5p3_pool3_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0258 : BasePool := (.leaf ⟨((-215, 4906, 4342), (-1030,
    4265,
    -4870), (-6470, -842, 631)), 1, 6, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0259 : BasePool := (.leaf ⟨((6055, -1910, 1630), (-550,
    3143,
    5726), (-2450, -5426, 2743)), 1, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0260 : BasePool := (.node gPool5p3_pool3_part_0258
    gPool5p3_pool3_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0261 : BasePool := (.node gPool5p3_pool3_part_0257
    gPool5p3_pool3_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0262 : BasePool := (.leaf ⟨((-5495, 3490, -770), (-3410,
    -4697, 3046), (1070, 2954, 5753)), 1, 6,
    19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0263 : BasePool := (.leaf ⟨((-3305, 5650, -350), (3170,
    2183,
    5306), (4690, 2506, -3833)), 1, 6, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0264 : BasePool := (.node gPool5p3_pool3_part_0262
    gPool5p3_pool3_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0265 : BasePool := (.leaf ⟨((-905, 6490, -170), (1030, 313,
    6466), (6410, 866, -1063)), 1, 6, 20,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0266 : BasePool := (.leaf ⟨((-5353, -3754, -470), (-3254,
    4153, 3890), (-1930, 3410, -5255)), 2, 1, 3,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0267 : BasePool := (.node gPool5p3_pool3_part_0265
    gPool5p3_pool3_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0268 : BasePool := (.node gPool5p3_pool3_part_0264
    gPool5p3_pool3_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0269 : BasePool := (.node gPool5p3_pool3_part_0261
    gPool5p3_pool3_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0270 : BasePool := (.leaf ⟨((-3577, 4514, 3130), (-686,
    -4073,
    5090), (5450, 2450,
    2695)), 2, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0271 : BasePool := (.leaf ⟨((6185, 2030, -770), (-1358,
    5431,
    3410), (1694, -3058, 5545)),
    2, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0272 : BasePool := (.node gPool5p3_pool3_part_0270
    gPool5p3_pool3_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0273 : BasePool := (.leaf ⟨((5095, -3590, 2030), (-1238,
    -4409, -4690), (3934, 3262,
    -4105)), 2, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0274 : BasePool := (.leaf ⟨((4615, -2330, -4030), (3802,
    5161,
    1370), (2686, -3302,
    4985)), 2, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0275 : BasePool := (.node gPool5p3_pool3_part_0273
    gPool5p3_pool3_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0276 : BasePool := (.node gPool5p3_pool3_part_0272
    gPool5p3_pool3_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0277 : BasePool := (.leaf ⟨((-4519, -742, 4690), (4550,
    1175,
    4570), (-1358,
    6406, -295)), 2, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0278 : BasePool := (.leaf ⟨((-3463, -1534, 5350), (-2834,
    -4937, -3250), (4790, -4030,
    1945)), 2, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0279 : BasePool := (.node gPool5p3_pool3_part_0277
    gPool5p3_pool3_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0280 : BasePool := (.leaf ⟨((-2407, 6074, -530), (-5626,
    -1993, 2710), (2350, 1450,
    5945)), 2, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0281 : BasePool := (.leaf ⟨((-3271, 2822, 4930), (-170,
    -5735,
    3170), (5678, 1454, 2935)),
    2, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0282 : BasePool := (.node gPool5p3_pool3_part_0280
    gPool5p3_pool3_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0283 : BasePool := (.node gPool5p3_pool3_part_0279
    gPool5p3_pool3_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0284 : BasePool := (.node gPool5p3_pool3_part_0276
    gPool5p3_pool3_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0285 : BasePool := (.node gPool5p3_pool3_part_0269
    gPool5p3_pool3_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0286 : BasePool := (.leaf ⟨((4823, 1214, 4270), (286,
    -6377,
    1490), (4430, -910, -4745)), 2, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0287 : BasePool := (.leaf ⟨((2935, 1030, -5770), (5482,
    1801,
    3110),
    (2074, -6218, -55)), 2, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0288 : BasePool := (.node gPool5p3_pool3_part_0286
    gPool5p3_pool3_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0289 : BasePool := (.leaf ⟨((-6185, 2170, -70), (-602,
    -1511,
    6350),
    (2086, 5998, 1625)), 2, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0290 : BasePool := (.leaf ⟨((-5255, -3590, -1570), (1958,
    -4681, 4150),
    (-3394, 2858, 4825)), 2, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0291 : BasePool := (.node gPool5p3_pool3_part_0289
    gPool5p3_pool3_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0292 : BasePool := (.node gPool5p3_pool3_part_0288
    gPool5p3_pool3_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0293 : BasePool := (.leaf ⟨((-6503, -554, -610), (746,
    -1897, -6230), (350, -6250, 1945)), 2, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0294 : BasePool := (.leaf ⟨((-5335, -3730, -770), (-3262,
    5159, -2390), (1966, -1562, -6055)), 2, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0295 : BasePool := (.node gPool5p3_pool3_part_0293
    gPool5p3_pool3_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0296 : BasePool := (.leaf ⟨((6295, 1510, -1030),
    (778, 1129, 6410), (1654, -6278, 905)), 2, 1, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0297 : BasePool := (.leaf ⟨((5255, -2710, 2830), (-502,
    -5161, -4010), (3886, 2998, -4345)), 2, 1, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0298 : BasePool := (.node gPool5p3_pool3_part_0296
    gPool5p3_pool3_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0299 : BasePool := (.node gPool5p3_pool3_part_0295
    gPool5p3_pool3_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0300 : BasePool := (.node gPool5p3_pool3_part_0292
    gPool5p3_pool3_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0301 : BasePool := (.leaf ⟨((-1769,
    5458, 3170), (-2350, -3625, 4930), (5858, 194, 2935)), 2, 1, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0302 : BasePool := (.leaf ⟨((6055, 70,
    2510), (2374, 1975, -5782), (-818, 6250, 1799)), 2, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0303 : BasePool := (.node gPool5p3_pool3_part_0301
    gPool5p3_pool3_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0304 : BasePool := (.leaf ⟨((5033, -3370,
    2506), (2330, 5495, 2710), (-3494, -1190, 5417)), 2, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0305 : BasePool := (.leaf ⟨((-3767, 5350, -394),
    (4310, 3305, 3670), (3194, 1850, -5417)), 2, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0306 : BasePool := (.node gPool5p3_pool3_part_0304
    gPool5p3_pool3_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0307 : BasePool := (.node gPool5p3_pool3_part_0303
    gPool5p3_pool3_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0308 : BasePool := (.leaf ⟨((4055, -4930,
    -1490), (1394, -775, 6358), (-4958, -4250, 569)), 2, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0309 : BasePool := (.leaf ⟨((-2473, 5150, 3214),
    (-5570, -3305, 1010), (2414, -2350, 5623)), 2, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0310 : BasePool := (.node gPool5p3_pool3_part_0308
    gPool5p3_pool3_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0311 : BasePool := (.leaf ⟨((1975, 70, -6250),
    (-2374, -6055, -818), (-5782, 2510, -1799)), 2, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0312 : BasePool := (.leaf ⟨((1687, -2390, -5866),
    (1450, 6055, -2050), (6166, -770, 2087)), 2, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0313 : BasePool := (.node gPool5p3_pool3_part_0311
    gPool5p3_pool3_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0314 : BasePool := (.node gPool5p3_pool3_part_0310
    gPool5p3_pool3_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0315 : BasePool := (.node gPool5p3_pool3_part_0307
    gPool5p3_pool3_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0316 : BasePool := (.node gPool5p3_pool3_part_0300
    gPool5p3_pool3_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0317 : BasePool := (.node gPool5p3_pool3_part_0285
    gPool5p3_pool3_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0318 : BasePool := (.leaf ⟨((-4937, -1910, 3866), (-3130,
    -2455, -5210), (2966, -5770, 937)), 2, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0319 : BasePool := (.leaf ⟨((-743, 2350, 6074), (-5630,
    -3305,
    590), (3274, -5150, 2393)), 2, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0320 : BasePool := (.node gPool5p3_pool3_part_0318
    gPool5p3_pool3_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0321 : BasePool := (.leaf ⟨((5671, 3010, 1322), (-3122,
    4105,
    4046), (1030, -4130, 4985)), 2, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0322 : BasePool := (.leaf ⟨((-1399, 530, 6382), (5518,
    3415,
    926), (-3250, 5570, -1175)), 2, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0323 : BasePool := (.node gPool5p3_pool3_part_0321
    gPool5p3_pool3_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0324 : BasePool := (.node gPool5p3_pool3_part_0320
    gPool5p3_pool3_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0325 : BasePool := (.leaf ⟨((-2233, 6110, -806), (-5330,
    -2345, -3010), (-3094, -370, 5767)), 2, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0326 : BasePool := (.leaf ⟨((-3833, 4690, -2506), (-350,
    -3305, -5650), (-5306, -3170, 2183)), 2, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0327 : BasePool := (.node gPool5p3_pool3_part_0325
    gPool5p3_pool3_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0328 : BasePool := (.leaf ⟨((5753, 770, 3046), (1070, 5495,
    -3410), (-2954, 3490, 4697)), 2, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0329 : BasePool := (.leaf ⟨((-4937, 4030, -1534), (3250,
    1945,
    -5350), (-2834, -4790, -3463)), 2, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0330 : BasePool := (.node gPool5p3_pool3_part_0328
    gPool5p3_pool3_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0331 : BasePool := (.node gPool5p3_pool3_part_0327
    gPool5p3_pool3_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0332 : BasePool := (.node gPool5p3_pool3_part_0324
    gPool5p3_pool3_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0333 : BasePool := (.leaf ⟨((-5495, -1070, 3410), (3566,
    -1225, 5362), (-238, 6350, 1609)),
    2, 3, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0334 : BasePool := (.leaf ⟨((-5945, -2570, 1010), (2486,
    -6025, -698), (1202, -250, 6439)), 2, 3,
    20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0335 : BasePool := (.node gPool5p3_pool3_part_0333
    gPool5p3_pool3_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0336 : BasePool := (.leaf ⟨((5593, 790, 3326), (3370,
    -2345,
    -5110), (574, 6070, -2407)), 2, 3,
    20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0337 : BasePool := (.leaf ⟨((-5735, -3170, 170), (2302,
    -3911,
    4730), (-2186, 4198, 4535)), 2, 4, 2,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0338 : BasePool := (.node gPool5p3_pool3_part_0336
    gPool5p3_pool3_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0339 : BasePool := (.node gPool5p3_pool3_part_0335
    gPool5p3_pool3_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0340 : BasePool := (.leaf ⟨((4087, 2434, -4510), (-3166,
    -3337, -4670), (-4030, 5090, -905)),
    2, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0341 : BasePool := (.leaf ⟨((2521, 1822, -5770), (-590,
    6295,
    1730), (6022, -146, 2585)), 2, 4, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0342 : BasePool := (.node gPool5p3_pool3_part_0340
    gPool5p3_pool3_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0343 : BasePool := (.leaf ⟨((-4265, -4430, 2270), (-2098,
    -1111, -6110), (4514, -4702, -695)), 2, 4,
    4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0344 : BasePool := (.leaf ⟨((5335, -1430, 3530), (2522,
    5879,
    -1430), (-2854, 2522, 5335)), 2, 4, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0345 : BasePool := (.node gPool5p3_pool3_part_0343
    gPool5p3_pool3_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0346 : BasePool := (.node gPool5p3_pool3_part_0342
    gPool5p3_pool3_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0347 : BasePool := (.node gPool5p3_pool3_part_0339
    gPool5p3_pool3_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0348 : BasePool := (.node gPool5p3_pool3_part_0332
    gPool5p3_pool3_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0349 : BasePool := (.leaf ⟨((3305, 3110, -4730), (-4618,
    4649,
    -170), (3274,
    3418, 4535)), 2, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0350 : BasePool := (.leaf ⟨((2695, -1310, -5830), (-1138,
    -6391, 910), (-5866, 638,
    -2855)), 2, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0351 : BasePool := (.node gPool5p3_pool3_part_0349
    gPool5p3_pool3_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0352 : BasePool := (.leaf ⟨((3767, -4906, 2170), (5306,
    3017,
    -2390), (790, 3130,
    5705)), 2, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0353 : BasePool := (.leaf ⟨((3193, 3526, -4510), (-3526,
    -2857, -4730), (-4510, 4730,
    505)), 2, 4, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0354 : BasePool := (.node gPool5p3_pool3_part_0352
    gPool5p3_pool3_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0355 : BasePool := (.node gPool5p3_pool3_part_0351
    gPool5p3_pool3_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0356 : BasePool := (.leaf ⟨((-2665, 1370, 5830), (-5882,
    601,
    -2830),
    (-1126, -6382, 985)), 2, 4, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0357 : BasePool := (.leaf ⟨((-2345, 370, 6110), (-3010,
    -5767,
    -806), (5330,
    -3094, 2233)), 2, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0358 : BasePool := (.node gPool5p3_pool3_part_0356
    gPool5p3_pool3_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0359 : BasePool := (.leaf ⟨((-2105, 6190, 470), (2290, 313,
    6134), (5770,
    2134, -2263)), 2, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0360 : BasePool := (.leaf ⟨((3815, -2314, -4802), (-2570,
    4375, -4150), (4670, 4298,
    1639)), 2, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0361 : BasePool := (.node gPool5p3_pool3_part_0359
    gPool5p3_pool3_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0362 : BasePool := (.node gPool5p3_pool3_part_0358
    gPool5p3_pool3_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0363 : BasePool := (.node gPool5p3_pool3_part_0355
    gPool5p3_pool3_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0364 : BasePool := (.leaf ⟨((3095, -4870, -3110), (-310,
    3383,
    -5606), (5770, 2794, 1367)), 2, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0365 : BasePool := (.leaf ⟨((5495, 1190, 3370), (-2710,
    5417,
    2506),
    (-2330, -3494, 5033)), 2, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0366 : BasePool := (.node gPool5p3_pool3_part_0364
    gPool5p3_pool3_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0367 : BasePool := (.leaf ⟨((-5705, 3214, 302), (2030,
    3095,
    5410),
    (2510, 4802, -3689)), 2, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0368 : BasePool := (.leaf ⟨((-5705, -3170, -610), (-2510,
    3577, 4886),
    (-2030, 4486, -4327)), 2, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0369 : BasePool := (.node gPool5p3_pool3_part_0367
    gPool5p3_pool3_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0370 : BasePool := (.node gPool5p3_pool3_part_0366
    gPool5p3_pool3_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0371 : BasePool := (.leaf ⟨((-5255, -1958, -3394), (-3590,
    4681, 2858), (1570, 4150, -4825)), 2, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0372 : BasePool := (.leaf ⟨((-5945, 250, 2750), (1850,
    5207,
    3526), (-2050, 3974, -4793)), 2, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0373 : BasePool := (.node gPool5p3_pool3_part_0371
    gPool5p3_pool3_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0374 : BasePool := (.leaf ⟨((-4055, -50, 5150), (1490,
    6263,
    1234), (-4930, 1934, -3863)), 2, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0375 : BasePool := (.leaf ⟨((-4985, 3514, 2402), (-1030,
    -4585,
    4570), (4130, 3098, 4039)), 2, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0376 : BasePool := (.node gPool5p3_pool3_part_0374
    gPool5p3_pool3_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0377 : BasePool := (.node gPool5p3_pool3_part_0373
    gPool5p3_pool3_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0378 : BasePool := (.node gPool5p3_pool3_part_0370
    gPool5p3_pool3_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0379 : BasePool := (.node gPool5p3_pool3_part_0363
    gPool5p3_pool3_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0380 : BasePool := (.node gPool5p3_pool3_part_0348
    gPool5p3_pool3_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0381 : BasePool := (.node gPool5p3_pool3_part_0317
    gPool5p3_pool3_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0382 : BasePool := (.leaf ⟨((5095, 226, 4118), (530, 6455,
    -1010), (-4090, 1118, 4999)), 2, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0383 : BasePool := (.leaf ⟨((4535, -3682, 2974), (4670,
    4151,
    -1982), (-770, 3490, 5495)), 2, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0384 : BasePool := (.node gPool5p3_pool3_part_0382
    gPool5p3_pool3_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0385 : BasePool := (.leaf ⟨((5575, 2338, 2534), (350, 4409,
    -4838), (-3430, 4250, 3625)), 2, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0386 : BasePool := (.leaf ⟨((3065,
    -3886, -4298), (-4670, -4535, 770), (-3430, 2702, -4889)), 2, 5, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0387 : BasePool := (.node gPool5p3_pool3_part_0385
    gPool5p3_pool3_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0388 : BasePool := (.node gPool5p3_pool3_part_0384
    gPool5p3_pool3_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0389 : BasePool := (.leaf ⟨((5705, 2030, -2510), (-610,
    -4327,
    -4886), (-3170, 4486, -3577)), 2, 5, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0390 : BasePool := (.leaf ⟨((2695, 1138, -5866), (-1310,
    6391,
    638), (5830, 910, 2855)), 2, 5, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0391 : BasePool := (.node gPool5p3_pool3_part_0389
    gPool5p3_pool3_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0392 : BasePool := (.leaf ⟨((-1945, 350, 6250), (-5810,
    -2537,
    -1666), (2330, -6034, 1063)), 2, 5, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0393 : BasePool := (.leaf ⟨((6215, -1594, 1342), (1370,
    -55,
    -6410), (1570, 6358, 281)), 2, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0394 : BasePool := (.node gPool5p3_pool3_part_0392
    gPool5p3_pool3_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0395 : BasePool := (.node gPool5p3_pool3_part_0391
    gPool5p3_pool3_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0396 : BasePool := (.node gPool5p3_pool3_part_0388
    gPool5p3_pool3_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0397 : BasePool := (.leaf ⟨((-6055, 2198, -1214), (-1910,
    -6089, -1498), (-1630, -1030, 6265)), 2,
    6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0398 : BasePool := (.leaf ⟨((-3305, 5350, 1850), (4730,
    1433,
    4306), (3110, 3506, -4583)), 2, 6, 15,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0399 : BasePool := (.node gPool5p3_pool3_part_0397
    gPool5p3_pool3_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0400 : BasePool := (.leaf ⟨((3065, 1934, -5462), (-5630,
    2455,
    -2290), (1370, 5762, 2809)), 2, 6, 17,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0401 : BasePool := (.leaf ⟨((-3305, 4150, -3850), (-4970,
    7,
    4274), (2710, 5074, 3143)), 2, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0402 : BasePool := (.node gPool5p3_pool3_part_0400
    gPool5p3_pool3_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0403 : BasePool := (.node gPool5p3_pool3_part_0399
    gPool5p3_pool3_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0404 : BasePool := (.leaf ⟨((1945, 3250, -5350), (4030,
    -4937,
    -1534), (-4790, -2834, -3463)), 2,
    6, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0405 : BasePool := (.leaf ⟨((-3305, -278, 5654), (-4310,
    -4121, -2722), (3670, -5090, 1895)), 2, 6,
    20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0406 : BasePool := (.node gPool5p3_pool3_part_0404
    gPool5p3_pool3_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0407 : BasePool := (.leaf ⟨((2455, 3890, -4670), (-4418,
    4601,
    1510), (4174, 2582, 4345)), 3, 1,
    3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0408 : BasePool := (.leaf ⟨((2935, -3670, 4570), (-2042,
    -5431, -3050), (5494, -58, -3575)), 3, 1, 6,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0409 : BasePool := (.node gPool5p3_pool3_part_0407
    gPool5p3_pool3_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0410 : BasePool := (.node gPool5p3_pool3_part_0406
    gPool5p3_pool3_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0411 : BasePool := (.node gPool5p3_pool3_part_0403
    gPool5p3_pool3_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0412 : BasePool := (.node gPool5p3_pool3_part_0396
    gPool5p3_pool3_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0413 : BasePool := (.leaf ⟨((-2473, 5986, 1010), (5714,
    1927,
    2570), (2050,
    1850, -5945)), 3, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0414 : BasePool := (.leaf ⟨((-3113, 4766, 3250), (-2434,
    2263,
    -5650), (-5230,
    -3890, 695)), 3, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0415 : BasePool := (.node gPool5p3_pool3_part_0413
    gPool5p3_pool3_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0416 : BasePool := (.leaf ⟨((-5143, 526, -4030), (-2974,
    3943,
    4310), (2770,
    5210, -2855)), 3, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0417 : BasePool := (.leaf ⟨((3575, -3050, -4570), (-58,
    5431,
    -3670), (5494, 2042,
    2935)), 3, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0418 : BasePool := (.node gPool5p3_pool3_part_0416
    gPool5p3_pool3_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0419 : BasePool := (.node gPool5p3_pool3_part_0415
    gPool5p3_pool3_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0420 : BasePool := (.leaf ⟨((-2951, -1918, 5530), (5390,
    -3305, 1730),
    (2282, 5326, 3065)), 3, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0421 : BasePool := (.leaf ⟨((6151, 2018, 1030), (610,
    -4345,
    4870), (2182,
    -4474, -4265)), 3, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0422 : BasePool := (.node gPool5p3_pool3_part_0420
    gPool5p3_pool3_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0423 : BasePool := (.leaf ⟨((-4055, -4090, 3130), (-4838,
    4391, -530),
    (-1766, -2638, -5735)), 3, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0424 : BasePool := (.leaf ⟨((-1175, 4550, 4570), (742,
    -4519,
    4690), (6406,
    1358, 295)), 3, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0425 : BasePool := (.node gPool5p3_pool3_part_0423
    gPool5p3_pool3_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0426 : BasePool := (.node gPool5p3_pool3_part_0422
    gPool5p3_pool3_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0427 : BasePool := (.node gPool5p3_pool3_part_0419
    gPool5p3_pool3_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0428 : BasePool := (.leaf ⟨((5767, 806, 3010), (-3094,
    2233,
    5330), (-370, -6110, 2345)), 3, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0429 : BasePool := (.leaf ⟨((4153, 3254, -3890), (3754,
    -5353,
    -470),
    (-3410, -1930, -5255)), 3, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0430 : BasePool := (.node gPool5p3_pool3_part_0428
    gPool5p3_pool3_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0431 : BasePool := (.leaf ⟨((6263, -866, 1730), (-734,
    -6487,
    -590), (1790, 370, -6295)), 3, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0432 : BasePool := (.leaf ⟨((-5977, -2186, -1570), (86,
    -3977,
    5210),
    (-2690, 4730, 3655)), 3, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0433 : BasePool := (.node gPool5p3_pool3_part_0431
    gPool5p3_pool3_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0434 : BasePool := (.node gPool5p3_pool3_part_0430
    gPool5p3_pool3_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0435 : BasePool := (.leaf ⟨((1799, -5918, -2170), (5090,
    2695, -3130), (3718, -826, 5335)), 3, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0436 : BasePool := (.leaf ⟨((-5753, -754, -3050), (-446,
    -6103,
    2350), (-3110, 2270, 5305)), 3, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0437 : BasePool := (.node gPool5p3_pool3_part_0435
    gPool5p3_pool3_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0438 : BasePool := (.leaf ⟨((3991, -5062, -1190), (2710,
    3305,
    -4970), (4438, 2534, 4105)), 3, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0439 : BasePool := (.leaf ⟨((6263, 1234, 1490), (1934,
    -3863,
    -4930),
    (-50, 5150, -4055)), 3, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0440 : BasePool := (.node gPool5p3_pool3_part_0438
    gPool5p3_pool3_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0441 : BasePool := (.node gPool5p3_pool3_part_0437
    gPool5p3_pool3_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0442 : BasePool := (.node gPool5p3_pool3_part_0434
    gPool5p3_pool3_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0443 : BasePool := (.node gPool5p3_pool3_part_0427
    gPool5p3_pool3_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0444 : BasePool := (.node gPool5p3_pool3_part_0412
    gPool5p3_pool3_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0445 : BasePool := (.leaf ⟨((-3577,
    -4886, 2510), (4486, -4327, -2030), (3170, 610, 5705)), 3, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0446 : BasePool := (.leaf ⟨((-4889, 4298,
    -770), (3430, 3065, -4670), (-2702, -3886, -4535)), 3, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0447 : BasePool := (.node gPool5p3_pool3_part_0445
    gPool5p3_pool3_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0448 : BasePool := (.leaf ⟨((3655,
    -5110, 1870), (5398, 3689, -470), (-686, 1802, 6265)), 3, 1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0449 : BasePool := (.leaf ⟨((-6151, 2182,
    -610), (-1030, -4265, -4870), (-2018, -4474, 4345)), 3, 1, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0450 : BasePool := (.node gPool5p3_pool3_part_0448
    gPool5p3_pool3_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0451 : BasePool := (.node gPool5p3_pool3_part_0447
    gPool5p3_pool3_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0452 : BasePool := (.leaf ⟨((2951, 910, -5782), (-3682,
    -4745,
    -2626), (-4550, 4430, -1625)), 3, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0453 : BasePool := (.leaf ⟨((6281, 1870, -142), (-1342,
    4135,
    -4906), (-1310, 4730, 4345)), 3, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0454 : BasePool := (.node gPool5p3_pool3_part_0452
    gPool5p3_pool3_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0455 : BasePool := (.leaf ⟨((4871, -4130, 1478), (-4222,
    -3815, 3254), (-1190, -3370, -5495)), 3, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0456 : BasePool := (.leaf ⟨((4087, -4030, 3166), (4510,
    905,
    -4670), (2434, 5090, 3337)), 3, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0457 : BasePool := (.node gPool5p3_pool3_part_0455
    gPool5p3_pool3_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0458 : BasePool := (.node gPool5p3_pool3_part_0454
    gPool5p3_pool3_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0459 : BasePool := (.node gPool5p3_pool3_part_0451
    gPool5p3_pool3_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0460 : BasePool := (.leaf ⟨((2297, -5990, 1346), (-1850,
    695,
    6250), (-5854, -2570, -1447)), 3, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0461 : BasePool := (.leaf ⟨((-6025, -2570, -250), (-26,
    695,
    -6518), (2582, -5990, -649)), 3, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0462 : BasePool := (.node gPool5p3_pool3_part_0460
    gPool5p3_pool3_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0463 : BasePool := (.leaf ⟨((5801, 2770, -1282), (-2018,
    1415,
    -6074), (-2290, 5770, 2105)), 3, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0464 : BasePool := (.leaf ⟨((-6377, -550, 1414), (1030,
    -6055,
    2290), (1114, 2450, 5977)), 3, 2, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0465 : BasePool := (.node gPool5p3_pool3_part_0463
    gPool5p3_pool3_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0466 : BasePool := (.node gPool5p3_pool3_part_0462
    gPool5p3_pool3_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0467 : BasePool := (.leaf ⟨((1001, -6350, -1282), (-3682,
    -1625, 5174), (-5330, -70, -3815)), 3, 2, 20,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0468 : BasePool := (.leaf ⟨((5335, 3530, -1430), (-2854,
    5335,
    2522), (2522, -1430, 5879)), 3, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0469 : BasePool := (.node gPool5p3_pool3_part_0467
    gPool5p3_pool3_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0470 : BasePool := (.leaf ⟨((3481, 1790, -5258), (-4642,
    4345,
    -1594), (3050, 4570, 3575)), 3, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0471 : BasePool := (.leaf ⟨((-6313, -1430, 1034), (1430,
    -1895, 6110), (-1034, 6110, 2137)), 3, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0472 : BasePool := (.node gPool5p3_pool3_part_0470
    gPool5p3_pool3_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0473 : BasePool := (.node gPool5p3_pool3_part_0469
    gPool5p3_pool3_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0474 : BasePool := (.node gPool5p3_pool3_part_0466
    gPool5p3_pool3_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0475 : BasePool := (.node gPool5p3_pool3_part_0459
    gPool5p3_pool3_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0476 : BasePool := (.leaf ⟨((5335, -3130, 2170), (-826,
    2695,
    5918), (-3718, -5090,
    1799)), 3, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0477 : BasePool := (.leaf ⟨((3271, 170, -5678), (2822,
    -5735,
    1454), (-4930, -3170,
    -2935)), 3, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0478 : BasePool := (.node gPool5p3_pool3_part_0476
    gPool5p3_pool3_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0479 : BasePool := (.leaf ⟨((6487, -370, -866), (590, 6295,
    1730), (734, -1790,
    6263)), 3, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0480 : BasePool := (.leaf ⟨((5977, -2290, 1414), (-2450,
    -6055, 550), (1114, -1030,
    -6377)), 3, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0481 : BasePool := (.node gPool5p3_pool3_part_0479
    gPool5p3_pool3_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0482 : BasePool := (.node gPool5p3_pool3_part_0478
    gPool5p3_pool3_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0483 : BasePool := (.leaf ⟨((-4873, -2030, -3886), (-2030,
    -4105, 4690),
    (-3886, 4690, 2423)), 3, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0484 : BasePool := (.leaf ⟨((6455, 1030, -490), (-1126,
    5305,
    -3682), (-182,
    3710, 5401)), 3, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0485 : BasePool := (.node gPool5p3_pool3_part_0483
    gPool5p3_pool3_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0486 : BasePool := (.leaf ⟨((4759, -790, 4438), (3962,
    -2345,
    -4666), (2150,
    6070, -1225)), 3, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0487 : BasePool := (.leaf ⟨((4297, -4930, -446), (-1010,
    -295,
    -6470), (4846, 4310,
    -953)), 3, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0488 : BasePool := (.node gPool5p3_pool3_part_0486
    gPool5p3_pool3_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0489 : BasePool := (.node gPool5p3_pool3_part_0485
    gPool5p3_pool3_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0490 : BasePool := (.node gPool5p3_pool3_part_0482
    gPool5p3_pool3_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0491 : BasePool := (.leaf ⟨((-4985, 1370, 4030), (1654,
    -5095,
    3778), (3922, 3890, 3529)), 3, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0492 : BasePool := (.leaf ⟨((-2567, 5990, 706), (-2890,
    -1895,
    5570),
    (5294, 1870, 3383)), 3, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0493 : BasePool := (.node gPool5p3_pool3_part_0491
    gPool5p3_pool3_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0494 : BasePool := (.leaf ⟨((6167, -1730, 1394), (350,
    -3305,
    -5650),
    (2194, 5390, -3017)), 3, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0495 : BasePool := (.leaf ⟨((5705, -2030, 2510), (3214,
    3095,
    -4802), (302,
    5410, 3689)), 3, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0496 : BasePool := (.node gPool5p3_pool3_part_0494
    gPool5p3_pool3_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0497 : BasePool := (.node gPool5p3_pool3_part_0493
    gPool5p3_pool3_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0498 : BasePool := (.leaf ⟨((-2809, -1370, 5762), (-5462,
    3065,
    -1934), (-2290, -5630, -2455)), 3, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0499 : BasePool := (.leaf ⟨((-3577, -2510, 4886), (-3170,
    5705,
    610), (-4486, -2030, -4327)), 3, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0500 : BasePool := (.node gPool5p3_pool3_part_0498
    gPool5p3_pool3_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0501 : BasePool := (.leaf ⟨((3655, -4990, 2170), (4382,
    4249, 2390), (-3226, 118, 5705)), 3, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0502 : BasePool := (.leaf ⟨((6119, 58, -2350), (-1930,
    3865,
    -4930), (1342, 5294, 3625)), 3, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0503 : BasePool := (.node gPool5p3_pool3_part_0501
    gPool5p3_pool3_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0504 : BasePool := (.node gPool5p3_pool3_part_0500
    gPool5p3_pool3_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0505 : BasePool := (.node gPool5p3_pool3_part_0497
    gPool5p3_pool3_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0506 : BasePool := (.node gPool5p3_pool3_part_0490
    gPool5p3_pool3_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0507 : BasePool := (.node gPool5p3_pool3_part_0475
    gPool5p3_pool3_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0508 : BasePool := (.node gPool5p3_pool3_part_0444
    gPool5p3_pool3_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0509 : BasePool := (.node gPool5p3_pool3_part_0381
    gPool5p3_pool3_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p3_pool3_part_0510 : BasePool := (.node gPool5p3_pool3_part_0254
    gPool5p3_pool3_part_0509)

/-- Generated certificate root. -/
noncomputable def pool3 : BasePool := gPool5p3_pool3_part_0510

theorem pool3_ok : poolValid 19 23 dirs19 dirs23 pool3 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
