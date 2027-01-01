/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p14 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool14` for the quad geo pool5p14 case. -/
noncomputable abbrev gPool5p14_pool14_part_0000 : BasePool := (.leaf ⟨((-3555, -4800, -2700), (-720,
    -2781, 5892), (-5460, 3492, 981)), 0, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0001 : BasePool := (.leaf ⟨((2205, 4908, 3744), (5580,
    -3285,
    1020), (2640, 2844, -5283)), 0, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0002 : BasePool := (.node gPool5p14_pool14_part_0000
    gPool5p14_pool14_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0003 : BasePool := (.leaf ⟨((-6525, -504, -372), (-600,
    6147,
    2196), (180, 2220, -6165)), 0, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0004 : BasePool := (.leaf ⟨((-3165, -5724, -432), (-3780,
    1707, 5076),
    (-4320, 2700, -4125)), 0, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0005 : BasePool := (.node gPool5p14_pool14_part_0003
    gPool5p14_pool14_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0006 : BasePool := (.node gPool5p14_pool14_part_0002
    gPool5p14_pool14_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0007 : BasePool := (.leaf ⟨((-3045, -4032, -4176),
    (-2880,
    -3045, 5040), (-5040, 4176, -357)), 0, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0008 : BasePool := (.leaf ⟨((5445, -432, 3624), (-1680,
    -6075,
    1800), (3240, -2424, -5157)), 0, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0009 : BasePool := (.node gPool5p14_pool14_part_0007
    gPool5p14_pool14_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0010 : BasePool := (.leaf ⟨((-2205, -5232, -3276), (2880,
    2205, -5460), (5460, -3276, 1557)), 0, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0011 : BasePool := (.leaf ⟨((3555, 5040, 2220), (-4800,
    4131,
    -1692), (-2700, -708, 5931)), 0, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0012 : BasePool := (.node gPool5p14_pool14_part_0010
    gPool5p14_pool14_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0013 : BasePool := (.node gPool5p14_pool14_part_0009
    gPool5p14_pool14_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0014 : BasePool := (.node gPool5p14_pool14_part_0006
    gPool5p14_pool14_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0015 : BasePool := (.leaf ⟨((5205, -3276,
    -2268), (-1260, -4893, 4176), (-3780, -2880, -4515)), 0, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0016 : BasePool := (.leaf ⟨((5085, 924,
    -4032), (3780, 1557, 5124), (1680, -6300, 675)), 0, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0017 : BasePool := (.node gPool5p14_pool14_part_0015
    gPool5p14_pool14_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0018 : BasePool := (.leaf ⟨((4635, 4464,
    1248), (1680, 27, -6336), (-4320, 4800, -1125)), 0, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0019 : BasePool := (.leaf ⟨((-405, -5340, -3780),
    (-4860, 2781, -3408), (4380, 2592, -4131)), 0, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0020 : BasePool := (.node gPool5p14_pool14_part_0018
    gPool5p14_pool14_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0021 : BasePool := (.node gPool5p14_pool14_part_0017
    gPool5p14_pool14_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0022 : BasePool := (.leaf ⟨((2085,
    5544, 2808), (-6120, 1317, 1944), (1080, -3240, 5595)), 0, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0023 : BasePool := (.leaf ⟨((-2115, -3516,
    -5112), (3780, -5013, 1884), (-4920, -2340, 3645)), 0, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0024 : BasePool := (.node gPool5p14_pool14_part_0022
    gPool5p14_pool14_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0025 : BasePool := (.leaf ⟨((-5595,
    1944, 2808), (-3240, -1317, -5544), (-1080, -6120, 2085)), 0, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0026 : BasePool := (.leaf ⟨((-6525, 588,
    216), (-180, 405, -6540), (-600, -6516, -387)), 0, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0027 : BasePool := (.node gPool5p14_pool14_part_0025
    gPool5p14_pool14_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0028 : BasePool := (.node gPool5p14_pool14_part_0024
    gPool5p14_pool14_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0029 : BasePool := (.node gPool5p14_pool14_part_0021
    gPool5p14_pool14_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0030 : BasePool := (.node gPool5p14_pool14_part_0014
    gPool5p14_pool14_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0031 : BasePool := (.leaf ⟨((3555, 5040, -2220), (-4800,
    4131, 1692), (2700, 708, 5931)), 0, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0032 : BasePool := (.leaf ⟨((-1125, -6432, 576), (4320,
    -315, 4920), (-4800, 1224, 4293)), 0, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0033 : BasePool := (.node gPool5p14_pool14_part_0031
    gPool5p14_pool14_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0034 : BasePool := (.leaf ⟨((-1125, -576, -6432), (-4800,
    -4293, 1224), (-4320, 4920, 315)), 0, 6, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0035 : BasePool := (.leaf ⟨((-4395, -4716, 1188), (3060,
    -1437, 5616), (-3780, 4320, 3165)), 0, 6, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0036 : BasePool := (.node gPool5p14_pool14_part_0034
    gPool5p14_pool14_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0037 : BasePool := (.node gPool5p14_pool14_part_0033
    gPool5p14_pool14_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0038 : BasePool := (.leaf ⟨((3625, 2350, 4930), (3430,
    3625,
    -4250), (-4250, 4930, 775)), 1, 0, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0039 : BasePool := (.leaf ⟨((-5255, 1570, -3590), (-470,
    -6215, -2030), (-3890, -1370, 5095)), 1, 0, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0040 : BasePool := (.node gPool5p14_pool14_part_0038
    gPool5p14_pool14_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0041 : BasePool := (.leaf ⟨((3815, 4130, 3370), (70,
    4105,
    -5110), (-5330, 3010, 2345)), 2, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0042 : BasePool := (.leaf ⟨((-3815, 2570, -4670), (-5230,
    -695, 3890), (1030, 5990, 2455)), 3, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0043 : BasePool := (.node gPool5p14_pool14_part_0041
    gPool5p14_pool14_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0044 : BasePool := (.node gPool5p14_pool14_part_0040
    gPool5p14_pool14_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0045 : BasePool := (.node gPool5p14_pool14_part_0037
    gPool5p14_pool14_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0046 : BasePool := (.leaf ⟨((-5305, -50, -3850), (-3050,
    4055, 4150), (2350, 5150, -3305)),
    3, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0047 : BasePool := (.leaf ⟨((-1225, -350, -6430), (-3430,
    5575, 350), (5450, 3430, -1225)), 3, 0, 9,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0048 : BasePool := (.node gPool5p14_pool14_part_0046
    gPool5p14_pool14_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0049 : BasePool := (.leaf ⟨((-6075, -1800, 1680), (-264,
    4923, 4320), (-2448, 3936, -4635)), 0, 1,
    1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0050 : BasePool := (.leaf ⟨((5973, -1836, 1980), (2700,
    4125, -4320), (-36, 4752, 4515)), 0, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0051 : BasePool := (.node gPool5p14_pool14_part_0049
    gPool5p14_pool14_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0052 : BasePool := (.node gPool5p14_pool14_part_0048
    gPool5p14_pool14_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0053 : BasePool := (.leaf ⟨((-5949, 2268, 1560), (2532,
    3051, 5220), (1080, 5340, -3645)), 0, 1, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0054 : BasePool := (.leaf ⟨((5379, 2772, -2520), (2772,
    21,
    5940), (2520, -5940, -1155)), 0, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0055 : BasePool := (.node gPool5p14_pool14_part_0053
    gPool5p14_pool14_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0056 : BasePool := (.leaf ⟨((5379, -3528, 1260), (3528,
    4029, -3780), (1260, 3780, 5205)), 0, 1, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0057 : BasePool := (.leaf ⟨((-5085, -3780, 1680), (-924,
    -1557, -6300), (4032, -5124, 675)), 0, 1, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0058 : BasePool := (.node gPool5p14_pool14_part_0056
    gPool5p14_pool14_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0059 : BasePool := (.node gPool5p14_pool14_part_0055
    gPool5p14_pool14_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0060 : BasePool := (.node gPool5p14_pool14_part_0052
    gPool5p14_pool14_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0061 : BasePool := (.node gPool5p14_pool14_part_0045
    gPool5p14_pool14_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0062 : BasePool := (.node gPool5p14_pool14_part_0030
    gPool5p14_pool14_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0063 : BasePool := (.leaf ⟨((-2403, -5760, -2004),
    (-6096,
    2205, 972), (-180,
    2220, -6165)), 0, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0064 : BasePool := (.leaf ⟨((6075, -1680, -1800), (-432,
    -5445, 3624), (-2424,
    -3240, -5157)), 0, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0065 : BasePool := (.node gPool5p14_pool14_part_0063
    gPool5p14_pool14_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0066 : BasePool := (.leaf ⟨((6435, 720, -1020), (1248,
    -3555, 5364), (36,
    -5460, -3627)), 0, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0067 : BasePool := (.leaf ⟨((1251, 5760, 2868), (-2640,
    -2205, 5580), (5868, -2220,
    1899)), 0, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0068 : BasePool := (.node gPool5p14_pool14_part_0066
    gPool5p14_pool14_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0069 : BasePool := (.node gPool5p14_pool14_part_0065
    gPool5p14_pool14_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0070 : BasePool := (.leaf ⟨((-939, -5220, -3852), (-6300,
    -195, 1800),
    (-1548, 3960, -4989)), 0, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0071 : BasePool := (.leaf ⟨((-765, -2220, -6120), (2988,
    5355, -2316),
    (5784, -3060, 387)), 0, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0072 : BasePool := (.node gPool5p14_pool14_part_0070
    gPool5p14_pool14_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0073 : BasePool := (.leaf ⟨((3843, -2220, 4824), (-5076,
    -3285, 2532),
    (1560, -5220, -3645)), 0, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0074 : BasePool := (.leaf ⟨((1923, -180, 6264), (-5364,
    -3435, 1548),
    (3240, -5580, -1155)), 0, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0075 : BasePool := (.node gPool5p14_pool14_part_0073
    gPool5p14_pool14_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0076 : BasePool := (.node gPool5p14_pool14_part_0072
    gPool5p14_pool14_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0077 : BasePool := (.node gPool5p14_pool14_part_0069
    gPool5p14_pool14_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0078 : BasePool := (.leaf ⟨((-5013, 2340, -3516),
    (1884, -3645, -5112), (-3780, -4920, 2115)), 0, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0079 : BasePool := (.leaf ⟨((-5283, -1020, 3744),
    (2844, 3285, 4908), (-2640, 5580, -2205)), 0, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0080 : BasePool := (.node gPool5p14_pool14_part_0078
    gPool5p14_pool14_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0081 : BasePool := (.leaf ⟨((5475, -180, 3600),
    (-2772, -4395, 3996), (2304, -4860, -3747)), 0, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0082 : BasePool := (.leaf ⟨((1125, 4320, 4800),
    (-1248, -4635, 4464), (6336, -1680, 27)), 0, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0083 : BasePool := (.node gPool5p14_pool14_part_0081
    gPool5p14_pool14_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0084 : BasePool := (.node gPool5p14_pool14_part_0080
    gPool5p14_pool14_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0085 : BasePool := (.leaf ⟨((-5859,
    -2880, -588), (1680, -2205, -5940), (2412, -5460, 2709)), 0, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0086 : BasePool := (.leaf ⟨((-3285,
    -2220, -5220), (3852, 3555, -3936), (4164, -5040, -477)), 0, 3, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0087 : BasePool := (.node gPool5p14_pool14_part_0085
    gPool5p14_pool14_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0088 : BasePool := (.leaf ⟨((2667, -3780, 4644), (-4644,
    -4515, -1008), (3780, -2880, -4515)), 0, 3, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0089 : BasePool := (.leaf ⟨((-5013, 1884, -3780), (-2340,
    3645, 4920), (3516, 5112, -2115)), 0, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0090 : BasePool := (.node gPool5p14_pool14_part_0088
    gPool5p14_pool14_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0091 : BasePool := (.node gPool5p14_pool14_part_0087
    gPool5p14_pool14_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0092 : BasePool := (.node gPool5p14_pool14_part_0084
    gPool5p14_pool14_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0093 : BasePool := (.node gPool5p14_pool14_part_0077
    gPool5p14_pool14_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0094 : BasePool := (.leaf ⟨((405, 1260, 6420), (2004,
    -6147,
    1080), (6228, 1896, -765)), 0,
    4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0095 : BasePool := (.leaf ⟨((-315, -2880, -5880), (1344,
    5733, -2880), (6408, -1344, 315)), 0, 4, 2,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0096 : BasePool := (.node gPool5p14_pool14_part_0094
    gPool5p14_pool14_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0097 : BasePool := (.leaf ⟨((-3555, -5460, 720), (5364,
    -3627, -1020), (1248, 36, 6435)), 0, 4, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0098 : BasePool := (.leaf ⟨((3267, 1944, 5340), (4920,
    2115,
    -3780), (-2844, 5892, -405)), 0, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0099 : BasePool := (.node gPool5p14_pool14_part_0097
    gPool5p14_pool14_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0100 : BasePool := (.node gPool5p14_pool14_part_0096
    gPool5p14_pool14_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0101 : BasePool := (.leaf ⟨((-2403, 2004, -5760), (180,
    -6165, -2220), (-6096, -972, 2205)), 0, 4,
    7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0102 : BasePool := (.leaf ⟨((3429, 5328, 1680), (4272,
    -3771, 3240), (3600, -600, -5445)), 0, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0103 : BasePool := (.node gPool5p14_pool14_part_0101
    gPool5p14_pool14_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0104 : BasePool := (.leaf ⟨((-5661, 2448, -2220), (-1248,
    -5661, -3060), (-3060, -2220, 5355)), 0, 4, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0105 : BasePool := (.leaf ⟨((-1749, -5868, -2340), (468,
    2301, -6120), (6300, -1800, -195)), 0, 4, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0106 : BasePool := (.node gPool5p14_pool14_part_0104
    gPool5p14_pool14_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0107 : BasePool := (.node gPool5p14_pool14_part_0103
    gPool5p14_pool14_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0108 : BasePool := (.node gPool5p14_pool14_part_0100
    gPool5p14_pool14_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0109 : BasePool := (.leaf ⟨((5949, -2532, 1080), (-2268,
    -3051, 5340), (-1560,
    -5220, -3645)), 0, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0110 : BasePool := (.leaf ⟨((5445, 2640, -2520), (1584,
    -5787, -2640), (-3288,
    1584, -5445)), 0, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0111 : BasePool := (.node gPool5p14_pool14_part_0109
    gPool5p14_pool14_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0112 : BasePool := (.leaf ⟨((6435, 1248, -36), (720,
    -3555,
    5460), (1020,
    -5364, -3627)), 0, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0113 : BasePool := (.leaf ⟨((-6525, 372, -504), (180,
    6165,
    2220), (600, 2196,
    -6147)), 0, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0114 : BasePool := (.node gPool5p14_pool14_part_0112
    gPool5p14_pool14_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0115 : BasePool := (.node gPool5p14_pool14_part_0111
    gPool5p14_pool14_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0116 : BasePool := (.leaf ⟨((3045, 5328, 2304), (720,
    2235,
    -6120),
    (-5760, 3096, 453)), 0, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0117 : BasePool := (.leaf ⟨((-5445, 3600, 600), (-1680,
    -3429, 5328), (3240,
    4272, 3771)), 0, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0118 : BasePool := (.node gPool5p14_pool14_part_0116
    gPool5p14_pool14_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0119 : BasePool := (.leaf ⟨((-5085, -4032, 924), (-1680,
    675, -6300), (3780,
    -5124, -1557)), 0, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0120 : BasePool := (.leaf ⟨((-5445, 3240, -1680), (600,
    3771, 5328), (3600, 4272,
    -3429)), 0, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0121 : BasePool := (.node gPool5p14_pool14_part_0119
    gPool5p14_pool14_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0122 : BasePool := (.node gPool5p14_pool14_part_0118
    gPool5p14_pool14_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0123 : BasePool := (.node gPool5p14_pool14_part_0115
    gPool5p14_pool14_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0124 : BasePool := (.node gPool5p14_pool14_part_0108
    gPool5p14_pool14_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0125 : BasePool := (.node gPool5p14_pool14_part_0093
    gPool5p14_pool14_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0126 : BasePool := (.node gPool5p14_pool14_part_0062
    gPool5p14_pool14_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0127 : BasePool := (.leaf ⟨((4635, -2448,
    3936), (1680, 6075, 1800), (-4320, -264, 4923)), 0, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0128 : BasePool := (.leaf ⟨((-3285, 3852, -4164),
    (-2220, 3555, 5040), (5220, 3936, -477)), 0, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0129 : BasePool := (.node gPool5p14_pool14_part_0127
    gPool5p14_pool14_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0130 : BasePool := (.leaf ⟨((-2235, -4248,
    -4464), (6120, -2085, -1080), (-720, -4536, 4677)), 0, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0131 : BasePool := (.leaf ⟨((-2205, -5460,
    -2880), (-5940, 2709, -588), (1680, 2412, -5859)), 0, 5, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0132 : BasePool := (.node gPool5p14_pool14_part_0130
    gPool5p14_pool14_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0133 : BasePool := (.node gPool5p14_pool14_part_0129
    gPool5p14_pool14_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0134 : BasePool := (.leaf ⟨((6435, -384, 1188), (720,
    6237,
    -1884), (-1020, 1980, 6165)), 0, 5, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0135 : BasePool := (.leaf ⟨((6075,
    432, 2424), (1680, -5445, -3240), (1800, 3624, -5157)), 0, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0136 : BasePool := (.node gPool5p14_pool14_part_0134
    gPool5p14_pool14_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0137 : BasePool := (.leaf ⟨((-5595,
    1080, -3240), (1080, 6459, 288), (3240, -288, -5691)), 0, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0138 : BasePool := (.leaf ⟨((2115, 5508,
    2856), (1020, -3285, 5580), (6120, -1356, -1917)), 0, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0139 : BasePool := (.node gPool5p14_pool14_part_0137
    gPool5p14_pool14_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0140 : BasePool := (.node gPool5p14_pool14_part_0136
    gPool5p14_pool14_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0141 : BasePool := (.node gPool5p14_pool14_part_0133
    gPool5p14_pool14_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0142 : BasePool := (.leaf ⟨((-405, -4380, -4860), (3780,
    -4131, 3408), (-5340, -2592, 2781)), 0, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0143 : BasePool := (.leaf ⟨((6075, 2448, -264), (-1680,
    4635, 4320), (1800, -3936, 4923)), 0, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0144 : BasePool := (.node gPool5p14_pool14_part_0142
    gPool5p14_pool14_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0145 : BasePool := (.leaf ⟨((-3285, -3852, -4164), (2220,
    3555, -5040), (5220, -3936, -477)), 0, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0146 : BasePool := (.leaf ⟨((-5475, 2304, -2772), (3600,
    3747, -3996), (180, -4860, -4395)), 0, 6, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0147 : BasePool := (.node gPool5p14_pool14_part_0145
    gPool5p14_pool14_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0148 : BasePool := (.node gPool5p14_pool14_part_0144
    gPool5p14_pool14_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0149 : BasePool := (.leaf ⟨((-5475, 2772, 2304), (180,
    4395,
    -4860), (-3600, -3996, -3747)), 0, 6,
    20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0150 : BasePool := (.leaf ⟨((-1155, 1548, -6264), (5580,
    3435, -180), (3240, -5364, -1923)), 0, 6, 20,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0151 : BasePool := (.node gPool5p14_pool14_part_0149
    gPool5p14_pool14_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0152 : BasePool := (.leaf ⟨((5013, -3516, 2340), (3780,
    2115, -4920), (1884, 5112, 3645)), 0, 1, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0153 : BasePool := (.leaf ⟨((6147, -600, 2196), (-504,
    -6525, -372), (2220, 180, -6165)), 0, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0154 : BasePool := (.node gPool5p14_pool14_part_0152
    gPool5p14_pool14_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0155 : BasePool := (.node gPool5p14_pool14_part_0151
    gPool5p14_pool14_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0156 : BasePool := (.node gPool5p14_pool14_part_0148
    gPool5p14_pool14_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0157 : BasePool := (.node gPool5p14_pool14_part_0141
    gPool5p14_pool14_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0158 : BasePool := (.leaf ⟨((4437, 2220, 4284), (-4716,
    765,
    4488), (1020, -6120,
    2115)), 0, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0159 : BasePool := (.leaf ⟨((2205, 2220, 5760), (972,
    -6165,
    2004), (6096, 180, -2403)), 0,
    3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0160 : BasePool := (.node gPool5p14_pool14_part_0158
    gPool5p14_pool14_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0161 : BasePool := (.leaf ⟨((-4893, 2880, -3276), (-4176,
    -4515, 2268), (-1260, 3780, 5205)),
    0, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0162 : BasePool := (.leaf ⟨((6459, -1080, 288), (-1080,
    -5595, 3240), (-288, -3240, -5691)), 0, 3,
    12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0163 : BasePool := (.node gPool5p14_pool14_part_0161
    gPool5p14_pool14_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0164 : BasePool := (.node gPool5p14_pool14_part_0160
    gPool5p14_pool14_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0165 : BasePool := (.leaf ⟨((-5931, 2700, 708), (2220,
    3555,
    5040), (1692, 4800,
    -4131)), 0, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0166 : BasePool := (.leaf ⟨((3843, -1560, 5076), (-4824,
    -3645, 2532), (2220, -5220,
    -3285)), 0, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0167 : BasePool := (.node gPool5p14_pool14_part_0165
    gPool5p14_pool14_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0168 : BasePool := (.leaf ⟨((-4293, -576, 4920), (-4800,
    -1125, -4320), (1224,
    -6432, 315)), 0, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0169 : BasePool := (.leaf ⟨((4293, -2424, 4320), (3960,
    -1755, -4920), (2976, 5832,
    315)), 0, 4, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0170 : BasePool := (.node gPool5p14_pool14_part_0168
    gPool5p14_pool14_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0171 : BasePool := (.node gPool5p14_pool14_part_0167
    gPool5p14_pool14_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0172 : BasePool := (.node gPool5p14_pool14_part_0164
    gPool5p14_pool14_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0173 : BasePool := (.leaf ⟨((3555, 2700, -4800), (-2220,
    5931,
    1692), (5040, 708, 4131)), 0, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0174 : BasePool := (.leaf ⟨((1155, 6408, 756), (-2520,
    1155,
    -5940),
    (-5940, 756, 2667)), 0, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0175 : BasePool := (.node gPool5p14_pool14_part_0173
    gPool5p14_pool14_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0176 : BasePool := (.leaf ⟨((3555, 5460, 720), (-2700,
    981,
    5892),
    (4800, -3492, 2781)), 0, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0177 : BasePool := (.leaf ⟨((3045, 5328, -2304), (720,
    2235,
    6120), (5760,
    -3096, 453)), 0, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0178 : BasePool := (.node gPool5p14_pool14_part_0176
    gPool5p14_pool14_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0179 : BasePool := (.node gPool5p14_pool14_part_0175
    gPool5p14_pool14_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0180 : BasePool := (.leaf ⟨((-2235, -5328, -3096), (-720,
    -3045,
    5760), (-6120, 2304, 453)), 0, 6, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0181 : BasePool := (.leaf ⟨((-4985, -4130, 1030), (-2402,
    4039, 4570),
    (-3514, 3098, -4585)), 1, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0182 : BasePool := (.node gPool5p14_pool14_part_0180
    gPool5p14_pool14_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0183 : BasePool := (.leaf ⟨((695, 6110, 2270), (-4702,
    -1111, 4430),
    (4514, -2098, 4265)), 1, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0184 : BasePool := (.leaf ⟨((-5353, -3754, 470), (-3254,
    4153, -3890), (1930,
    -3410, -5255)), 1, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0185 : BasePool := (.node gPool5p14_pool14_part_0183
    gPool5p14_pool14_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0186 : BasePool := (.node gPool5p14_pool14_part_0182
    gPool5p14_pool14_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0187 : BasePool := (.node gPool5p14_pool14_part_0179
    gPool5p14_pool14_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0188 : BasePool := (.node gPool5p14_pool14_part_0172
    gPool5p14_pool14_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0189 : BasePool := (.node gPool5p14_pool14_part_0157
    gPool5p14_pool14_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0190 : BasePool := (.leaf ⟨((1225, -2150,
    6070), (-4438, -4759, -790), (4666, -3962, -2345)), 1, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0191 : BasePool := (.leaf ⟨((-5879, 2878,
    -350), (-2290, -5095, -3430), (-1778, -2954, 5575)), 1, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0192 : BasePool := (.node gPool5p14_pool14_part_0190
    gPool5p14_pool14_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0193 : BasePool := (.leaf ⟨((6295,
    -590, -1730), (-1822, -2521, -5770), (-146, 6022, -2585)), 1, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0194 : BasePool := (.leaf ⟨((-2711,
    -4898, -3410), (3410, -4345, 3530), (-4898, -314, 4345)), 1, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0195 : BasePool := (.node gPool5p14_pool14_part_0193
    gPool5p14_pool14_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0196 : BasePool := (.node gPool5p14_pool14_part_0192
    gPool5p14_pool14_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0197 : BasePool := (.leaf ⟨((5671, -3122, 1030), (-3010,
    -4105, 4130), (-1322, -4046, -4985)), 1, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0198 : BasePool := (.leaf ⟨((4697, 146, -4570), (4546,
    553,
    4690), (490, -6530, 295)), 1, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0199 : BasePool := (.node gPool5p14_pool14_part_0197
    gPool5p14_pool14_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0200 : BasePool := (.leaf ⟨((5801, -1282, -2770), (2290,
    -2105, 5770), (-2018, -6074, -1415)), 1, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0201 : BasePool := (.leaf ⟨((-5689, -202, -3250), (3130,
    1465, -5570), (898, -6386, -1175)), 1, 1, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0202 : BasePool := (.node gPool5p14_pool14_part_0200
    gPool5p14_pool14_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0203 : BasePool := (.node gPool5p14_pool14_part_0199
    gPool5p14_pool14_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0204 : BasePool := (.node gPool5p14_pool14_part_0196
    gPool5p14_pool14_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0205 : BasePool := (.leaf ⟨((5495, -3490, 770), (-1982,
    -4151, -4670), (2974, 3682, -4535)), 1, 1,
    19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0206 : BasePool := (.leaf ⟨((-1609, -5770, -2662),
    (-3638,
    -1415, 5266), (-5210, 2770, -2855)), 1, 2, 2,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0207 : BasePool := (.node gPool5p14_pool14_part_0205
    gPool5p14_pool14_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0208 : BasePool := (.leaf ⟨((4649, 3110, -3418), (4618,
    -3305, 3274), (-170, -4730, -4535)), 1, 2, 2,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0209 : BasePool := (.leaf ⟨((-3575, -4430, 3250), (-1826,
    4615, 4282), (-5182, 1430, -3751)), 1, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0210 : BasePool := (.node gPool5p14_pool14_part_0208
    gPool5p14_pool14_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0211 : BasePool := (.node gPool5p14_pool14_part_0207
    gPool5p14_pool14_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0212 : BasePool := (.leaf ⟨((-4087, -4030, -3166),
    (-4510,
    905, 4670), (-2434, 5090, -3337)), 1, 2,
    2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0213 : BasePool := (.leaf ⟨((5465, 3470, -1030), (3614,
    -5335, 1202), (-202, -1570, -6361)), 1, 2, 2,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0214 : BasePool := (.node gPool5p14_pool14_part_0212
    gPool5p14_pool14_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0215 : BasePool := (.leaf ⟨((5033, -3370, -2506), (2330,
    5495, -2710), (3494, 1190, 5417)), 1, 2, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0216 : BasePool := (.leaf ⟨((3655, 2170, 4990), (3226,
    -5705, 118), (4382, 2390, -4249)), 1, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0217 : BasePool := (.node gPool5p14_pool14_part_0215
    gPool5p14_pool14_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0218 : BasePool := (.node gPool5p14_pool14_part_0214
    gPool5p14_pool14_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0219 : BasePool := (.node gPool5p14_pool14_part_0211
    gPool5p14_pool14_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0220 : BasePool := (.node gPool5p14_pool14_part_0204
    gPool5p14_pool14_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0221 : BasePool := (.leaf ⟨((-1625, -4430, -4550), (6286,
    -455, -1802), (902, -4810,
    4361)), 1, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0222 : BasePool := (.leaf ⟨((-2105, 1630, -5990), (-5234,
    2935, 2638), (3338, 5630, 359)),
    1, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0223 : BasePool := (.node gPool5p14_pool14_part_0221
    gPool5p14_pool14_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0224 : BasePool := (.leaf ⟨((5255, 470, 3890), (-3814,
    2105,
    4898), (-898, -6190, 1961)), 1,
    2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0225 : BasePool := (.leaf ⟨((-985, -6070, 2270), (4954,
    775,
    4222), (-4178, 2350, 4471)), 1, 2, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0226 : BasePool := (.node gPool5p14_pool14_part_0224
    gPool5p14_pool14_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0227 : BasePool := (.node gPool5p14_pool14_part_0223
    gPool5p14_pool14_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0228 : BasePool := (.leaf ⟨((3977, 5210, 86), (4730,
    -3655,
    2690), (2186, -1570, -5977)), 1,
    2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0229 : BasePool := (.leaf ⟨((-3143, 3850, -4274), (-2710,
    3305, 4970), (5074, 4150, 7)), 1, 2, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0230 : BasePool := (.node gPool5p14_pool14_part_0228
    gPool5p14_pool14_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0231 : BasePool := (.leaf ⟨((1015, 6430, -770), (-6014,
    1225, 2302), (2402, 350, 6089)), 1, 3, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0232 : BasePool := (.leaf ⟨((-4265, -2270, -4430),
    (-4514,
    -695, 4702), (-2098, 6110, -1111)), 1, 3, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0233 : BasePool := (.node gPool5p14_pool14_part_0231
    gPool5p14_pool14_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0234 : BasePool := (.node gPool5p14_pool14_part_0230
    gPool5p14_pool14_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0235 : BasePool := (.node gPool5p14_pool14_part_0227
    gPool5p14_pool14_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0236 : BasePool := (.leaf ⟨((3911, 3170, -4198), (2302,
    -5735, -2186), (-4730, -170,
    -4535)), 1, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0237 : BasePool := (.leaf ⟨((6185, 2030, 770), (1246,
    -1415,
    -6278), (-1778, 6070,
    -1721)), 1, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0238 : BasePool := (.node gPool5p14_pool14_part_0236
    gPool5p14_pool14_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0239 : BasePool := (.leaf ⟨((-4873, 2030, -3886), (2030,
    -4105, -4690), (-3886,
    -4690, 2423)), 1, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0240 : BasePool := (.leaf ⟨((-4361, 4810, -902), (1802,
    455,
    -6286), (-4550, -4430,
    -1625)), 1, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0241 : BasePool := (.node gPool5p14_pool14_part_0239
    gPool5p14_pool14_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0242 : BasePool := (.node gPool5p14_pool14_part_0238
    gPool5p14_pool14_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0243 : BasePool := (.leaf ⟨((1447, 6250, -1346), (-2570,
    -695, -5990),
    (-5854, 1850, 2297)), 1, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0244 : BasePool := (.leaf ⟨((3143, 1910, 5426), (550,
    6055,
    -2450), (-5726,
    1630, 2743)), 1, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0245 : BasePool := (.node gPool5p14_pool14_part_0243
    gPool5p14_pool14_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0246 : BasePool := (.leaf ⟨((-4471, -2350, 4178), (-4222,
    -775, -4954),
    (2270, -6070, -985)), 1, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0247 : BasePool := (.leaf ⟨((695, 2570, 5990), (-26,
    6025,
    -2582), (-6518,
    250, 649)), 1, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0248 : BasePool := (.node gPool5p14_pool14_part_0246
    gPool5p14_pool14_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0249 : BasePool := (.node gPool5p14_pool14_part_0245
    gPool5p14_pool14_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0250 : BasePool := (.node gPool5p14_pool14_part_0242
    gPool5p14_pool14_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0251 : BasePool := (.node gPool5p14_pool14_part_0235
    gPool5p14_pool14_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0252 : BasePool := (.node gPool5p14_pool14_part_0220
    gPool5p14_pool14_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0253 : BasePool := (.node gPool5p14_pool14_part_0189
    gPool5p14_pool14_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0254 : BasePool := (.node gPool5p14_pool14_part_0126
    gPool5p14_pool14_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0255 : BasePool := (.leaf ⟨((1015, 3370, 5530), (5606,
    2345,
    -2458), (-3242, 5110, -2519)), 1, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0256 : BasePool := (.leaf ⟨((425, -1930, -6250), (-2554,
    -5815, 1622), (-6022, 2330, -1129)), 1, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0257 : BasePool := (.node gPool5p14_pool14_part_0255
    gPool5p14_pool14_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0258 : BasePool := (.leaf ⟨((6263, -790, 1766), (-1850,
    -695, 6250), (-566, -6470, -887)), 1, 3, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0259 : BasePool := (.leaf ⟨((4265, 4430, 2270), (-2098,
    -1111, 6110), (4514, -4702, 695)), 1, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0260 : BasePool := (.node gPool5p14_pool14_part_0258
    gPool5p14_pool14_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0261 : BasePool := (.node gPool5p14_pool14_part_0257
    gPool5p14_pool14_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0262 : BasePool := (.leaf ⟨((4391, 4262, -2350), (4790,
    -4345, 1070), (-862, -2434, -6025)), 1, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0263 : BasePool := (.leaf ⟨((-3865, -3130, -4270), (4502,
    839, -4690), (2786, -5698, 1655)), 1, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0264 : BasePool := (.node gPool5p14_pool14_part_0262
    gPool5p14_pool14_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0265 : BasePool := (.leaf ⟨((-5353, -3646, 1010), (3746,
    -5353, 530), (530, 1010, 6455)), 1, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0266 : BasePool := (.leaf ⟨((4121, 2522, 4430), (2150,
    -6025, 1430), (4622, 554, -4615)), 1, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0267 : BasePool := (.node gPool5p14_pool14_part_0265
    gPool5p14_pool14_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0268 : BasePool := (.node gPool5p14_pool14_part_0264
    gPool5p14_pool14_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0269 : BasePool := (.node gPool5p14_pool14_part_0261
    gPool5p14_pool14_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0270 : BasePool := (.leaf ⟨((4697, -3046, 3410), (-2954,
    -5753, -1070), (3490, -770, -5495)), 1, 4, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0271 : BasePool := (.leaf ⟨((3481, 5542, 370), (1030,
    -215,
    -6470), (-5458, 3494, -985)), 1, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0272 : BasePool := (.node gPool5p14_pool14_part_0270
    gPool5p14_pool14_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0273 : BasePool := (.leaf ⟨((-4697, -2954, 3490), (-3046,
    5753, 770), (-3410, -1070, -5495)), 1, 4, 20,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0274 : BasePool := (.leaf ⟨((1975, 2374, 5782), (70,
    6055,
    -2510), (-6250, 818, 1799)), 1, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0275 : BasePool := (.node gPool5p14_pool14_part_0273
    gPool5p14_pool14_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0276 : BasePool := (.node gPool5p14_pool14_part_0272
    gPool5p14_pool14_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0277 : BasePool := (.leaf ⟨((295, -1358, 6406), (4690,
    4519,
    742), (-4570, 4550, 1175)), 1, 5, 2,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0278 : BasePool := (.leaf ⟨((6265, -746, -1778), (1030,
    -3815, 5230), (-1630, -5278, -3529)), 1, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0279 : BasePool := (.node gPool5p14_pool14_part_0277
    gPool5p14_pool14_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0280 : BasePool := (.leaf ⟨((-6055, 2510, -70), (-2050,
    -5047, -3646), (-1450, -3346, 5447)), 1, 5, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0281 : BasePool := (.leaf ⟨((-3655, -3226, 4382), (-2170,
    5705, 2390), (-4990, -118, -4249)), 1, 5, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0282 : BasePool := (.node gPool5p14_pool14_part_0280
    gPool5p14_pool14_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0283 : BasePool := (.node gPool5p14_pool14_part_0279
    gPool5p14_pool14_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0284 : BasePool := (.node gPool5p14_pool14_part_0276
    gPool5p14_pool14_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0285 : BasePool := (.node gPool5p14_pool14_part_0269
    gPool5p14_pool14_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0286 : BasePool := (.leaf ⟨((-3305, -5630, -590), (2350,
    -743, -6074),
    (5150, -3274, 2393)), 1, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0287 : BasePool := (.leaf ⟨((-2105, -5990, 1630), (4090,
    -2633, -4394),
    (4670, -394, 4583)), 1, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0288 : BasePool := (.node gPool5p14_pool14_part_0286
    gPool5p14_pool14_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0289 : BasePool := (.leaf ⟨((-695, -2270, -6110), (3250,
    -5447, 1654),
    (-5650, -2854, 1703)), 1, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0290 : BasePool := (.leaf ⟨((5255, 3866, 638), (1930,
    -1625,
    -6050), (-3410,
    5038, -2441)), 1, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0291 : BasePool := (.node gPool5p14_pool14_part_0289
    gPool5p14_pool14_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0292 : BasePool := (.node gPool5p14_pool14_part_0288
    gPool5p14_pool14_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0293 : BasePool := (.leaf ⟨((-5815, 146, -3022), (1070,
    -6025,
    -2350), (-2830, -2578, 5321)), 1, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0294 : BasePool := (.leaf ⟨((6185, -1834, -1162), (2170,
    5335,
    3130), (70, -3338, 5641)), 1, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0295 : BasePool := (.node gPool5p14_pool14_part_0293
    gPool5p14_pool14_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0296 : BasePool := (.leaf ⟨((-3305, -5570, -1010), (5150,
    -2473,
    -3214), (2350, -2414, 5623)), 1, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0297 : BasePool := (.leaf ⟨((-4345, -2830, 4010), (1790,
    4073, 4814),
    (-4570, 4286, -1927)), 1, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0298 : BasePool := (.node gPool5p14_pool14_part_0296
    gPool5p14_pool14_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0299 : BasePool := (.node gPool5p14_pool14_part_0295
    gPool5p14_pool14_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0300 : BasePool := (.node gPool5p14_pool14_part_0292
    gPool5p14_pool14_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0301 : BasePool := (.leaf ⟨((-6265, 1802, 686),
    (470, 3689, -5398), (-1870, -5110, -3655)), 1, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0302 : BasePool := (.leaf ⟨((-3815, 1282, -5174),
    (-5330, -1001, 3682), (-70, 6350, 1625)), 1, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0303 : BasePool := (.node gPool5p14_pool14_part_0301
    gPool5p14_pool14_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0304 : BasePool := (.leaf ⟨((6025, -554, -2522),
    (-1430, 4615, -4430), (2150, 4622, 4121)), 1, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0305 : BasePool := (.leaf ⟨((6265, -1922, 154), (1870,
    5929, -2078), (470, 2030, 6215)), 1, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0306 : BasePool := (.node gPool5p14_pool14_part_0304
    gPool5p14_pool14_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0307 : BasePool := (.node gPool5p14_pool14_part_0303
    gPool5p14_pool14_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0308 : BasePool := (.leaf ⟨((1735, 4594, 4342),
    (4030, 2665, -4430), (-4870, 3842, -2119)), 1, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0309 : BasePool := (.leaf ⟨((6215, 434, -2038),
    (-2030, -185, -6230), (-470, 6538, -41)), 1, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0310 : BasePool := (.node gPool5p14_pool14_part_0308
    gPool5p14_pool14_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0311 : BasePool := (.leaf ⟨((295, 4570, 4690),
    (490, -4697, 4546), (6530, 146, -553)), 1, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0312 : BasePool := (.leaf ⟨((6055, 2506, -158), (1030,
    -2855, -5810), (-2290, 5342, -3031)), 1, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0313 : BasePool := (.node gPool5p14_pool14_part_0311
    gPool5p14_pool14_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0314 : BasePool := (.node gPool5p14_pool14_part_0310
    gPool5p14_pool14_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0315 : BasePool := (.node gPool5p14_pool14_part_0307
    gPool5p14_pool14_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0316 : BasePool := (.node gPool5p14_pool14_part_0300
    gPool5p14_pool14_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0317 : BasePool := (.node gPool5p14_pool14_part_0285
    gPool5p14_pool14_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0318 : BasePool := (.leaf ⟨((5735, 1766, -2638), (-3130,
    4055, -4090), (530, 4838, 4391)), 1, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0319 : BasePool := (.leaf ⟨((5095, 1654, 3778), (1370,
    4985,
    -4030), (-3890, 3922, 3529)), 1, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0320 : BasePool := (.node gPool5p14_pool14_part_0318
    gPool5p14_pool14_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0321 : BasePool := (.leaf ⟨((-4345, -3190, -3730), (4870,
    -2183, -3806), (610, -5294, 3817)), 1, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0322 : BasePool := (.leaf ⟨((1895, 5990, -1870), (-2890,
    2567, 5294), (5570, -706, 3383)), 1, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0323 : BasePool := (.node gPool5p14_pool14_part_0321
    gPool5p14_pool14_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0324 : BasePool := (.node gPool5p14_pool14_part_0320
    gPool5p14_pool14_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0325 : BasePool := (.leaf ⟨((5705, 2390, -2170), (3130,
    -3017, 4906), (790, -5306, -3767)), 1, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0326 : BasePool := (.leaf ⟨((-2345, -2066, -5762),
    (-5330,
    -2345, 3010), (-3010, 5762, -841)), 1, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0327 : BasePool := (.node gPool5p14_pool14_part_0325
    gPool5p14_pool14_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0328 : BasePool := (.leaf ⟨((-4345, -778, -4846), (-3190,
    -4471, 3578), (-3730, 4730, 2585)), 1, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0329 : BasePool := (.leaf ⟨((3305, 3698, 4286), (-590,
    5161,
    -3998), (-5630, 1630, 2935)), 1, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0330 : BasePool := (.node gPool5p14_pool14_part_0328
    gPool5p14_pool14_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0331 : BasePool := (.node gPool5p14_pool14_part_0327
    gPool5p14_pool14_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0332 : BasePool := (.node gPool5p14_pool14_part_0324
    gPool5p14_pool14_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0333 : BasePool := (.leaf ⟨((985, 5398, 3586), (6070,
    -2039,
    1402), (2270, 3110, -5305)), 1,
    6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0334 : BasePool := (.leaf ⟨((-1945, -6250, 350), (-6230,
    1897, -746), (610, -554, -6503)), 1, 6, 18,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0335 : BasePool := (.node gPool5p14_pool14_part_0333
    gPool5p14_pool14_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0336 : BasePool := (.leaf ⟨((2455, 5770, -1910), (-5210,
    937, -3866), (-3130, 2966, 4937)), 1, 6,
    18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0337 : BasePool := (.leaf ⟨((1895, 4334, 4538), (1870,
    4135,
    -4730), (-5990, 2662, -41)), 1, 6, 19,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0338 : BasePool := (.node gPool5p14_pool14_part_0336
    gPool5p14_pool14_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0339 : BasePool := (.node gPool5p14_pool14_part_0335
    gPool5p14_pool14_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0340 : BasePool := (.leaf ⟨((3095, 5762, 434), (3710,
    -2359,
    4862), (4430, -2050, -4375)),
    1, 6, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0341 : BasePool := (.leaf ⟨((4153, 3754, 3410), (-3254,
    5353, -1930), (-3890, -470, 5255)), 2, 1,
    2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0342 : BasePool := (.node gPool5p14_pool14_part_0340
    gPool5p14_pool14_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0343 : BasePool := (.leaf ⟨((-5063, -2834, 3050), (-334,
    5063, 4150), (-4150, 3050, -4055)), 2,
    1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0344 : BasePool := (.leaf ⟨((5401, -182, 3710), (-490,
    6455,
    1030), (-3682, -1126, 5305)), 2, 1, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0345 : BasePool := (.node gPool5p14_pool14_part_0343
    gPool5p14_pool14_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0346 : BasePool := (.node gPool5p14_pool14_part_0342
    gPool5p14_pool14_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0347 : BasePool := (.node gPool5p14_pool14_part_0339
    gPool5p14_pool14_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0348 : BasePool := (.node gPool5p14_pool14_part_0332
    gPool5p14_pool14_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0349 : BasePool := (.leaf ⟨((5593, 574, -3370), (-3326,
    2407, -5110), (790,
    6070, 2345)), 2, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0350 : BasePool := (.leaf ⟨((3655, 4990, -2170), (-4382,
    4249, 2390), (3226, 118,
    5705)), 2, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0351 : BasePool := (.node gPool5p14_pool14_part_0349
    gPool5p14_pool14_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0352 : BasePool := (.leaf ⟨((6119, -58, 2350), (1930,
    3865,
    -4930), (-1342, 5294,
    3625)), 2, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0353 : BasePool := (.leaf ⟨((-5575, 350, 3430), (1778,
    5879,
    2290), (-2954, 2878, -5095)),
    2, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0354 : BasePool := (.node gPool5p14_pool14_part_0352
    gPool5p14_pool14_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0355 : BasePool := (.node gPool5p14_pool14_part_0351
    gPool5p14_pool14_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0356 : BasePool := (.leaf ⟨((-5047, 4154, 490), (4054,
    5047,
    -1030), (-1030, -490,
    -6455)), 2, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0357 : BasePool := (.leaf ⟨((-5431, 2042, -3050), (3670,
    2935, -4570), (-58, -5494,
    -3575)), 2, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0358 : BasePool := (.node gPool5p14_pool14_part_0356
    gPool5p14_pool14_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0359 : BasePool := (.leaf ⟨((5879, 2522, -1430), (-1430,
    5335, 3530), (2522,
    -2854, 5335)), 2, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0360 : BasePool := (.leaf ⟨((-6505, -790, -170), (58,
    919,
    -6490), (806, -6442,
    -905)), 2, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0361 : BasePool := (.node gPool5p14_pool14_part_0359
    gPool5p14_pool14_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0362 : BasePool := (.node gPool5p14_pool14_part_0358
    gPool5p14_pool14_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0363 : BasePool := (.node gPool5p14_pool14_part_0355
    gPool5p14_pool14_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0364 : BasePool := (.leaf ⟨((-3863, -1934, -4930),
    (-1234,
    6263,
    -1490), (5150, 50, -4055)), 2, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0365 : BasePool := (.leaf ⟨((4039, -3098, 4130), (-4570,
    -4585, 1030),
    (2402, -3514, -4985)), 2, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0366 : BasePool := (.node gPool5p14_pool14_part_0364
    gPool5p14_pool14_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0367 : BasePool := (.leaf ⟨((-7, 1274, 6430), (2374,
    -5993,
    1190),
    (6110, 2330, -455)), 2, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0368 : BasePool := (.leaf ⟨((-4265, 1030, -4870), (-2182,
    -6151, 610), (-4474,
    2018, 4345)), 2, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0369 : BasePool := (.node gPool5p14_pool14_part_0367
    gPool5p14_pool14_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0370 : BasePool := (.node gPool5p14_pool14_part_0366
    gPool5p14_pool14_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0371 : BasePool := (.leaf ⟨((-3689, -4802, 2510), (5410,
    -3095,
    2030), (-302, 3214, 5705)), 2, 1, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0372 : BasePool := (.leaf ⟨((5977, 2290, -1414), (2450,
    -6055, 550),
    (-1114, -1030, -6377)), 2, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0373 : BasePool := (.node gPool5p14_pool14_part_0371
    gPool5p14_pool14_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0374 : BasePool := (.leaf ⟨((-4873, 2030, 3886), (2030,
    -4105,
    4690), (3886, 4690, 2423)), 2, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0375 : BasePool := (.leaf ⟨((3271, -170, 5678), (-2822,
    -5735, 1454),
    (4930, -3170, -2935)), 2, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0376 : BasePool := (.node gPool5p14_pool14_part_0374
    gPool5p14_pool14_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0377 : BasePool := (.node gPool5p14_pool14_part_0373
    gPool5p14_pool14_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0378 : BasePool := (.node gPool5p14_pool14_part_0370
    gPool5p14_pool14_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0379 : BasePool := (.node gPool5p14_pool14_part_0363
    gPool5p14_pool14_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0380 : BasePool := (.node gPool5p14_pool14_part_0348
    gPool5p14_pool14_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0381 : BasePool := (.node gPool5p14_pool14_part_0317
    gPool5p14_pool14_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0382 : BasePool := (.leaf ⟨((6487, 370, 866), (-590,
    6295,
    1730), (-734, -1790, 6263)), 2, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0383 : BasePool := (.leaf ⟨((5335,
    3130, -2170), (826, 2695, 5918), (3718, -5090, 1799)), 2, 2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0384 : BasePool := (.node gPool5p14_pool14_part_0382
    gPool5p14_pool14_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0385 : BasePool := (.leaf ⟨((3481,
    -1790, 5258), (4642, 4345, -1594), (-3050, 4570, 3575)), 2, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0386 : BasePool := (.leaf ⟨((-6313, 1430,
    -1034), (-1430, -1895, 6110), (1034, 6110, 2137)), 2, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0387 : BasePool := (.node gPool5p14_pool14_part_0385
    gPool5p14_pool14_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0388 : BasePool := (.node gPool5p14_pool14_part_0384
    gPool5p14_pool14_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0389 : BasePool := (.leaf ⟨((-4985, -1370, -4030),
    (-1654,
    -5095, 3778), (-3922, 3890, 3529)), 2, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0390 : BasePool := (.leaf ⟨((4297, 4930, 446), (1010,
    -295,
    -6470), (-4846, 4310, -953)), 2, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0391 : BasePool := (.node gPool5p14_pool14_part_0389
    gPool5p14_pool14_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0392 : BasePool := (.leaf ⟨((4759, 790, -4438), (-3962,
    -2345, -4666), (-2150, 6070, -1225)), 2, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0393 : BasePool := (.leaf ⟨((6455, -1030, 490), (1126,
    5305,
    -3682), (182, 3710, 5401)), 2, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0394 : BasePool := (.node gPool5p14_pool14_part_0392
    gPool5p14_pool14_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0395 : BasePool := (.node gPool5p14_pool14_part_0391
    gPool5p14_pool14_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0396 : BasePool := (.node gPool5p14_pool14_part_0388
    gPool5p14_pool14_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0397 : BasePool := (.leaf ⟨((6167, 1730, -1394), (-350,
    -3305, -5650), (-2194, 5390, -3017)), 2, 2, 13,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0398 : BasePool := (.leaf ⟨((-2567, -5990, -706), (2890,
    -1895, 5570), (-5294, 1870, 3383)), 2, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0399 : BasePool := (.node gPool5p14_pool14_part_0397
    gPool5p14_pool14_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0400 : BasePool := (.leaf ⟨((-3577, 2510, -4886), (3170,
    5705, 610), (4486, -2030, -4327)), 2, 2, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0401 : BasePool := (.leaf ⟨((5705, 2030, -2510), (-3214,
    3095, -4802), (-302, 5410, 3689)), 2, 2, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0402 : BasePool := (.node gPool5p14_pool14_part_0400
    gPool5p14_pool14_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0403 : BasePool := (.node gPool5p14_pool14_part_0399
    gPool5p14_pool14_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0404 : BasePool := (.leaf ⟨((4087, 4030, -3166), (-4510,
    905, -4670), (-2434, 5090, 3337)), 2, 3,
    1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0405 : BasePool := (.leaf ⟨((4871, 4130, -1478), (4222,
    -3815, 3254), (1190, -3370, -5495)), 2, 3, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0406 : BasePool := (.node gPool5p14_pool14_part_0404
    gPool5p14_pool14_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0407 : BasePool := (.leaf ⟨((6281, -1870, 142), (1342,
    4135,
    -4906), (1310, 4730, 4345)), 2, 3, 2,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0408 : BasePool := (.leaf ⟨((2951, -910, 5782), (3682,
    -4745, -2626), (4550, 4430, -1625)), 2, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0409 : BasePool := (.node gPool5p14_pool14_part_0407
    gPool5p14_pool14_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0410 : BasePool := (.node gPool5p14_pool14_part_0406
    gPool5p14_pool14_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0411 : BasePool := (.node gPool5p14_pool14_part_0403
    gPool5p14_pool14_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0412 : BasePool := (.node gPool5p14_pool14_part_0396
    gPool5p14_pool14_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0413 : BasePool := (.leaf ⟨((2297, 5990, -1346), (1850,
    695,
    6250), (5854, -2570,
    -1447)), 2, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0414 : BasePool := (.leaf ⟨((-6025, 2570, 250), (26, 695,
    -6518), (-2582, -5990, -649)),
    2, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0415 : BasePool := (.node gPool5p14_pool14_part_0413
    gPool5p14_pool14_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0416 : BasePool := (.leaf ⟨((1001, 6350, 1282), (3682,
    -1625, 5174), (5330, -70, -3815)),
    2, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0417 : BasePool := (.leaf ⟨((-6377, 550, -1414), (-1030,
    -6055, 2290), (-1114, 2450, 5977)), 2, 3,
    18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0418 : BasePool := (.node gPool5p14_pool14_part_0416
    gPool5p14_pool14_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0419 : BasePool := (.node gPool5p14_pool14_part_0415
    gPool5p14_pool14_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0420 : BasePool := (.leaf ⟨((5801, -2770, 1282), (2018,
    1415, -6074), (2290, 5770,
    2105)), 2, 3, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0421 : BasePool := (.leaf ⟨((-5143, -526, 4030), (2974,
    3943, 4310), (-2770, 5210,
    -2855)), 2, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0422 : BasePool := (.node gPool5p14_pool14_part_0420
    gPool5p14_pool14_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0423 : BasePool := (.leaf ⟨((-3113, -4766, -3250), (2434,
    2263, -5650), (5230,
    -3890, 695)), 2, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0424 : BasePool := (.leaf ⟨((2935, 3670, -4570), (2042,
    -5431, -3050), (-5494, -58,
    -3575)), 2, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0425 : BasePool := (.node gPool5p14_pool14_part_0423
    gPool5p14_pool14_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0426 : BasePool := (.node gPool5p14_pool14_part_0422
    gPool5p14_pool14_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0427 : BasePool := (.node gPool5p14_pool14_part_0419
    gPool5p14_pool14_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0428 : BasePool := (.leaf ⟨((-2473, -5986, -1010),
    (-5714,
    1927,
    2570), (-2050, 1850, -5945)), 2, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0429 : BasePool := (.leaf ⟨((2455, -3890, 4670), (4418,
    4601, 1510),
    (-4174, 2582, 4345)), 2, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0430 : BasePool := (.node gPool5p14_pool14_part_0428
    gPool5p14_pool14_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0431 : BasePool := (.leaf ⟨((5767, -806, -3010), (3094,
    2233, 5330),
    (370, -6110, 2345)), 2, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0432 : BasePool := (.leaf ⟨((4153, -3254, 3890), (-3754,
    -5353, -470), (3410,
    -1930, -5255)), 2, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0433 : BasePool := (.node gPool5p14_pool14_part_0431
    gPool5p14_pool14_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0434 : BasePool := (.node gPool5p14_pool14_part_0430
    gPool5p14_pool14_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0435 : BasePool := (.leaf ⟨((-1175, -4550, -4570), (-742,
    -4519,
    4690), (-6406, 1358, 295)), 2, 4, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0436 : BasePool := (.leaf ⟨((-2951, 1918, -5530), (-5390,
    -3305,
    1730), (-2282, 5326, 3065)), 2, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0437 : BasePool := (.node gPool5p14_pool14_part_0435
    gPool5p14_pool14_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0438 : BasePool := (.leaf ⟨((3575, 3050, 4570), (58,
    5431,
    -3670), (-5494, 2042, 2935)), 2, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0439 : BasePool := (.leaf ⟨((6151, -2018, -1030), (-610,
    -4345,
    4870), (-2182, -4474, -4265)), 2, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0440 : BasePool := (.node gPool5p14_pool14_part_0438
    gPool5p14_pool14_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0441 : BasePool := (.node gPool5p14_pool14_part_0437
    gPool5p14_pool14_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0442 : BasePool := (.node gPool5p14_pool14_part_0434
    gPool5p14_pool14_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0443 : BasePool := (.node gPool5p14_pool14_part_0427
    gPool5p14_pool14_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0444 : BasePool := (.node gPool5p14_pool14_part_0412
    gPool5p14_pool14_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0445 : BasePool := (.leaf ⟨((-4055, 4090, -3130), (4838,
    4391, -530), (1766, -2638, -5735)), 2, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0446 : BasePool := (.leaf ⟨((-3577, 4886, -2510), (-4486,
    -4327, -2030), (-3170, 610, 5705)), 2, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0447 : BasePool := (.node gPool5p14_pool14_part_0445
    gPool5p14_pool14_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0448 : BasePool := (.leaf ⟨((-5753, 754, 3050), (446,
    -6103,
    2350), (3110, 2270, 5305)), 2, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0449 : BasePool := (.leaf ⟨((1799, 5918, 2170), (-5090,
    2695, -3130), (-3718, -826, 5335)), 2, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0450 : BasePool := (.node gPool5p14_pool14_part_0448
    gPool5p14_pool14_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0451 : BasePool := (.node gPool5p14_pool14_part_0447
    gPool5p14_pool14_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0452 : BasePool := (.leaf ⟨((3991, 5062, 1190), (-2710,
    3305, -4970), (-4438, 2534, 4105)), 2, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0453 : BasePool := (.leaf ⟨((6263, -1234, -1490), (-1934,
    -3863, -4930), (50, 5150, -4055)), 2, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0454 : BasePool := (.node gPool5p14_pool14_part_0452
    gPool5p14_pool14_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0455 : BasePool := (.leaf ⟨((6263, 866, -1730), (734,
    -6487,
    -590), (-1790, 370, -6295)), 2, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0456 : BasePool := (.leaf ⟨((-5977, 2186, 1570), (-86,
    -3977, 5210), (2690, 4730, 3655)), 2, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0457 : BasePool := (.node gPool5p14_pool14_part_0455
    gPool5p14_pool14_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0458 : BasePool := (.node gPool5p14_pool14_part_0454
    gPool5p14_pool14_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0459 : BasePool := (.node gPool5p14_pool14_part_0451
    gPool5p14_pool14_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0460 : BasePool := (.leaf ⟨((-6151, -2182, 610), (1030,
    -4265, -4870), (2018, -4474, 4345)),
    2, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0461 : BasePool := (.leaf ⟨((3655, 5110, -1870), (-5398,
    3689, -470), (686, 1802, 6265)), 2, 4, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0462 : BasePool := (.node gPool5p14_pool14_part_0460
    gPool5p14_pool14_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0463 : BasePool := (.leaf ⟨((-4889, -4298, 770), (-3430,
    3065, -4670), (2702, -3886, -4535)), 2, 4,
    20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0464 : BasePool := (.leaf ⟨((-5495, 2086, -2902), (2330,
    -1945, -5810), (-2710, -5902, 889)), 2, 5, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0465 : BasePool := (.node gPool5p14_pool14_part_0463
    gPool5p14_pool14_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0466 : BasePool := (.node gPool5p14_pool14_part_0462
    gPool5p14_pool14_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0467 : BasePool := (.leaf ⟨((5735, -2302, -2186), (3170,
    3911, 4198), (-170, -4730, 4535)),
    2, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0468 : BasePool := (.leaf ⟨((-3865, -1414, -5102),
    (-3130,
    5705, 790), (4270, 2902, -4039)), 2, 5,
    2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0469 : BasePool := (.node gPool5p14_pool14_part_0467
    gPool5p14_pool14_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0470 : BasePool := (.leaf ⟨((-2455, -6046, 622), (3470,
    -1945, -5210), (4990, -1622, 3929)), 2, 5,
    2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0471 : BasePool := (.leaf ⟨((-1465, -202, -6386), (3130,
    5689, -898), (5570, -3250, -1175)), 2, 5, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0472 : BasePool := (.node gPool5p14_pool14_part_0470
    gPool5p14_pool14_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0473 : BasePool := (.node gPool5p14_pool14_part_0469
    gPool5p14_pool14_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0474 : BasePool := (.node gPool5p14_pool14_part_0466
    gPool5p14_pool14_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0475 : BasePool := (.node gPool5p14_pool14_part_0459
    gPool5p14_pool14_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0476 : BasePool := (.leaf ⟨((1625, 902, 6286), (4550,
    4361,
    -1802), (-4430,
    4810, 455)), 2, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0477 : BasePool := (.leaf ⟨((3095, 4430, -3710), (5410,
    -743, 3626), (2030, -4774,
    -4007)), 2, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0478 : BasePool := (.node gPool5p14_pool14_part_0476
    gPool5p14_pool14_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0479 : BasePool := (.leaf ⟨((-5495, -3566, -238), (1070,
    -1225, -6350), (3410,
    -5362, 1609)), 2, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0480 : BasePool := (.leaf ⟨((5945, 1010, -2570), (-2050,
    -2473, -5714), (-1850,
    5986, -1927)), 2, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0481 : BasePool := (.node gPool5p14_pool14_part_0479
    gPool5p14_pool14_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0482 : BasePool := (.node gPool5p14_pool14_part_0478
    gPool5p14_pool14_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0483 : BasePool := (.leaf ⟨((-3815, -5174, -1282), (-70,
    1625,
    -6350), (5330, -3682, -1001)), 2, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0484 : BasePool := (.leaf ⟨((-3865, 1538, -5066), (-4930,
    1241,
    4138), (1930, 6250, 425)), 2, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0485 : BasePool := (.node gPool5p14_pool14_part_0483
    gPool5p14_pool14_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0486 : BasePool := (.leaf ⟨((5255, 3590, 1570), (2710,
    -1433,
    -5794), (-2830, 5294, -2633)), 2, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0487 : BasePool := (.leaf ⟨((3305, 3698, -4286), (-590,
    5161,
    3998), (5630, -1630, 2935)), 2, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0488 : BasePool := (.node gPool5p14_pool14_part_0486
    gPool5p14_pool14_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0489 : BasePool := (.node gPool5p14_pool14_part_0485
    gPool5p14_pool14_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0490 : BasePool := (.node gPool5p14_pool14_part_0482
    gPool5p14_pool14_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0491 : BasePool := (.leaf ⟨((5735, -2434,
    2038), (530, -3415, -5570), (3130, 5038, -2791)), 2, 5, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0492 : BasePool := (.leaf ⟨((6055, -1562,
    -1966), (-2390, -5159, -3262), (-770, 3730, -5335)), 2, 5, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0493 : BasePool := (.node gPool5p14_pool14_part_0491
    gPool5p14_pool14_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0494 : BasePool := (.leaf ⟨((6055,
    -158, -2506), (-2290, -3031, -5342), (-1030, 5810, -2855)), 2, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0495 : BasePool := (.leaf ⟨((-5705,
    3130, -790), (2390, 3017, -5306), (-2170, -4906, -3767)), 2, 6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0496 : BasePool := (.node gPool5p14_pool14_part_0494
    gPool5p14_pool14_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0497 : BasePool := (.node gPool5p14_pool14_part_0493
    gPool5p14_pool14_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0498 : BasePool := (.leaf ⟨((4055, 3050, 4150), (-4090,
    -1303, 4954), (3130, -5654, 1097)), 2, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0499 : BasePool := (.leaf ⟨((425,
    -4138, -5066), (6250, -1241, 1538), (-1930, -4930, 3865)), 2, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0500 : BasePool := (.node gPool5p14_pool14_part_0498
    gPool5p14_pool14_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0501 : BasePool := (.leaf ⟨((3655, 4990, -2170), (1870,
    1303, 6146), (5110, -4046, -697)), 2, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0502 : BasePool := (.leaf ⟨((-1465, -2578, -5846),
    (-5230,
    3929, -422), (3670, 4570, -2935)), 2, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0503 : BasePool := (.node gPool5p14_pool14_part_0501
    gPool5p14_pool14_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0504 : BasePool := (.node gPool5p14_pool14_part_0500
    gPool5p14_pool14_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0505 : BasePool := (.node gPool5p14_pool14_part_0497
    gPool5p14_pool14_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0506 : BasePool := (.node gPool5p14_pool14_part_0490
    gPool5p14_pool14_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0507 : BasePool := (.node gPool5p14_pool14_part_0475
    gPool5p14_pool14_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0508 : BasePool := (.node gPool5p14_pool14_part_0444
    gPool5p14_pool14_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0509 : BasePool := (.node gPool5p14_pool14_part_0381
    gPool5p14_pool14_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p14_pool14_part_0510 : BasePool := (.node gPool5p14_pool14_part_0254
    gPool5p14_pool14_part_0509)

/-- Generated certificate root. -/
noncomputable def pool14 : BasePool := gPool5p14_pool14_part_0510

theorem pool14_ok : poolValid 19 23 dirs19 dirs23 pool14 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
