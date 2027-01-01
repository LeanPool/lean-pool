/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p0 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool0` for the quad geo pool5p0 case. -/
noncomputable abbrev gPool5p0_pool0Part0000 : BasePool := (.leaf ⟨((-2185, -4370, -4370), (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0001 : BasePool := (.leaf ⟨((3933, 5244, 0), (5244, -3933,
    0),
    (0, 0, -6555)), 0, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0002 : BasePool := (.node gPool5p0_pool0Part0000
    gPool5p0_pool0Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0003 : BasePool := (.leaf ⟨((-6555, 0, 0), (0, 3933, 5244),
    (0, 5244,
    -3933)), 0, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0004 : BasePool := (.leaf ⟨((5175, 2070, -3450), (3450,
    -5175,
    2070), (-2070, -3450,
    -5175)), 0, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0005 : BasePool := (.node gPool5p0_pool0Part0003
    gPool5p0_pool0Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0006 : BasePool := (.node gPool5p0_pool0Part0002
    gPool5p0_pool0Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0007 : BasePool := (.leaf ⟨((-855, 5130, 3990), (1710,
    -3705,
    5130),
    (6270, 1710, -855)), 0, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0008 : BasePool := (.leaf ⟨((-3705, -5130, -1710), (-1710,
    -855, 6270), (-5130,
    3990, -855)), 0, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0009 : BasePool := (.node gPool5p0_pool0Part0007
    gPool5p0_pool0Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0010 : BasePool := (.leaf ⟨((5635, 3220, -920), (-3220,
    4715,
    -3220), (-920,
    3220, 5635)), 1, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0011 : BasePool := (.leaf ⟨((-2645, 3220, -5060), (460,
    -5405,
    -3680), (-5980, -1840,
    1955)), 1, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0012 : BasePool := (.node gPool5p0_pool0Part0010
    gPool5p0_pool0Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0013 : BasePool := (.node gPool5p0_pool0Part0009
    gPool5p0_pool0Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0014 : BasePool := (.node gPool5p0_pool0Part0006
    gPool5p0_pool0Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0015 : BasePool := (.leaf ⟨((5635, -3220, -920), (3220,
    4715,
    3220), (-920, -3220, 5635)), 3, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0016 : BasePool := (.leaf ⟨((-2645, -5980, 460), (5060,
    -1955,
    3680),
    (-3220, 1840, 5405)), 3, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0017 : BasePool := (.node gPool5p0_pool0Part0015
    gPool5p0_pool0Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0018 : BasePool := (.leaf ⟨((-5795, -1520, 2660), (1520,
    3515,
    5320),
    (-2660, 5320, -2755)), 2, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0019 : BasePool := (.leaf ⟨((-475, -5320, -3800), (-3800,
    3325, -4180),
    (5320, 1900, -3325)), 2, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0020 : BasePool := (.node gPool5p0_pool0Part0018
    gPool5p0_pool0Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0021 : BasePool := (.node gPool5p0_pool0Part0017
    gPool5p0_pool0Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0022 : BasePool := (.leaf ⟨((5795, -3040, 380), (3040,
    5605,
    -1520), (380, 1520, 6365)), 1, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0023 : BasePool := (.leaf ⟨((-1045, 380, -6460), (-4180,
    -5035, 380),
    (-4940, 4180, 1045)), 1, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0024 : BasePool := (.node gPool5p0_pool0Part0022
    gPool5p0_pool0Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0025 : BasePool := (.leaf ⟨((5795, 3040, 380), (-3040,
    5605,
    1520),
    (380, -1520, 6365)), 3, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0026 : BasePool := (.leaf ⟨((-345, -2070, -6210), (-3726,
    5175, -1518), (5382,
    3450, -1449)), 0, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0027 : BasePool := (.node gPool5p0_pool0Part0025
    gPool5p0_pool0Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0028 : BasePool := (.node gPool5p0_pool0Part0024
    gPool5p0_pool0Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0029 : BasePool := (.node gPool5p0_pool0Part0021
    gPool5p0_pool0Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0030 : BasePool := (.node gPool5p0_pool0Part0014
    gPool5p0_pool0Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0031 : BasePool := (.leaf ⟨((5865, -2070, -2070),
    (414, 5175, -4002), (2898, 3450, 4761)), 0, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0032 : BasePool := (.leaf ⟨((-1863, -6210, -966), (2070,
    345, -6210), (5934, -2070, 1863)), 0, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0033 : BasePool := (.node gPool5p0_pool0Part0031
    gPool5p0_pool0Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0034 : BasePool := (.leaf ⟨((1881, 6042, 1710), (-342,
    1881, -6270), (-6270, 1710, 855)), 0, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0035 : BasePool := (.leaf ⟨((-3591, 1938, -5130), (3762,
    -3591,
    -3990), (-3990, -5130, 855)), 0, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0036 : BasePool := (.node gPool5p0_pool0Part0034
    gPool5p0_pool0Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0037 : BasePool := (.node gPool5p0_pool0Part0033
    gPool5p0_pool0Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0038 : BasePool := (.leaf ⟨((-6327, 1710, 114), (114,
    855, -6498), (-1710, -6270, -855)), 0, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0039 : BasePool := (.leaf ⟨((-5529, 1710, -3078), (-1710,
    3705,
    5130), (3078, 5130, -2679)), 0, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0040 : BasePool := (.node gPool5p0_pool0Part0038
    gPool5p0_pool0Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0041 : BasePool := (.leaf ⟨((2679, 5130, 3078), (-5130,
    3705,
    -1710), (-3078, -1710, 5529)), 0, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0042 : BasePool := (.leaf ⟨((-1881, -342, -6270), (6042,
    -1881,
    -1710), (-1710, -6270, 855)), 0, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0043 : BasePool := (.node gPool5p0_pool0Part0041
    gPool5p0_pool0Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0044 : BasePool := (.node gPool5p0_pool0Part0040
    gPool5p0_pool0Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0045 : BasePool := (.node gPool5p0_pool0Part0037
    gPool5p0_pool0Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0046 : BasePool := (.leaf ⟨((-3591, -5130,
    -1938), (-3990, 855, 5130), (-3762, 3990, -3591)), 0, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0047 : BasePool := (.leaf ⟨((-4617, -3990,
    2394), (2394, 855, 6042), (-3990, 5130, 855)), 0, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0048 : BasePool := (.node gPool5p0_pool0Part0046
    gPool5p0_pool0Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0049 : BasePool := (.leaf ⟨((-2875, -1472,
    -5704), (-3680, 5405, 460), (4600, 3404, -3197)), 3, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0050 : BasePool := (.leaf ⟨((-5635, 3128, 1196),
    (920, -805, 6440), (3220, 5704, 253)), 1, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0051 : BasePool := (.node gPool5p0_pool0Part0049
    gPool5p0_pool0Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0052 : BasePool := (.node gPool5p0_pool0Part0048
    gPool5p0_pool0Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0053 : BasePool := (.leaf ⟨((5405, -2668,
    -2576), (-3220, -5635, -920), (-1840, 2024, -5957)), 2, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0054 : BasePool := (.leaf ⟨((5819, 1840,
    -2392), (-1840, -1955, -5980), (-2392, 5980, -1219)), 3, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0055 : BasePool := (.node gPool5p0_pool0Part0053
    gPool5p0_pool0Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0056 : BasePool := (.leaf ⟨((-1219,
    -4508, -4600), (92, 4669, -4600), (6440, -920, -805)), 3, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0057 : BasePool := (.leaf ⟨((5957, 920,
    2576), (2024, -5635, -2668), (1840, 3220, -5405)), 1, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0058 : BasePool := (.node gPool5p0_pool0Part0056
    gPool5p0_pool0Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0059 : BasePool := (.node gPool5p0_pool0Part0055
    gPool5p0_pool0Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0060 : BasePool := (.node gPool5p0_pool0Part0052
    gPool5p0_pool0Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0061 : BasePool := (.node gPool5p0_pool0Part0045
    gPool5p0_pool0Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0062 : BasePool := (.node gPool5p0_pool0Part0030
    gPool5p0_pool0Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0063 : BasePool := (.leaf ⟨((5221, -3680, -1472), (-3680,
    -5405, 460), (-1472, 460, -6371)), 1, 2,
    18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0064 : BasePool := (.leaf ⟨((-6371, 460, 1472), (-460,
    5405,
    -3680), (-1472, -3680, -5221)), 2, 2, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0065 : BasePool := (.node gPool5p0_pool0Part0063
    gPool5p0_pool0Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0066 : BasePool := (.leaf ⟨((4669, 920, -4508), (4600,
    -805,
    4600), (92, -6440, -1219)), 3, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0067 : BasePool := (.leaf ⟨((5957, -920, 2576), (-2024,
    -5635,
    2668), (1840, -3220, -5405)), 3, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0068 : BasePool := (.node gPool5p0_pool0Part0066
    gPool5p0_pool0Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0069 : BasePool := (.node gPool5p0_pool0Part0065
    gPool5p0_pool0Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0070 : BasePool := (.leaf ⟨((1771, -3220, 5428), (-5060,
    2645,
    3220), (-3772, -5060, -1771)), 3, 2,
    17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0071 : BasePool := (.leaf ⟨((2755, -1064, 5852), (5320,
    3325,
    -1900), (-2660, 5548, 2261)), 2, 6, 0,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0072 : BasePool := (.node gPool5p0_pool0Part0070
    gPool5p0_pool0Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0073 : BasePool := (.leaf ⟨((4669, -92, 4600), (4508,
    -1219,
    -4600), (920, 6440, -805)), 1, 4, 20,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0074 : BasePool := (.leaf ⟨((5405, -1840, 3220), (2576,
    5957,
    -920), (-2668, 2024, 5635)), 2, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0075 : BasePool := (.node gPool5p0_pool0Part0073
    gPool5p0_pool0Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0076 : BasePool := (.node gPool5p0_pool0Part0072
    gPool5p0_pool0Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0077 : BasePool := (.node gPool5p0_pool0Part0069
    gPool5p0_pool0Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0078 : BasePool := (.leaf ⟨((2461, 5152, -3220), (5152,
    -3611,
    -1840), (-3220, -1840,
    -5405)), 2, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0079 : BasePool := (.leaf ⟨((-5605, 1520, 3040), (-3344,
    -3515, -4408), (608, -5320,
    3781)), 2, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0080 : BasePool := (.node gPool5p0_pool0Part0078
    gPool5p0_pool0Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0081 : BasePool := (.leaf ⟨((-3325, -4180, -3800), (-3116,
    5035, -2812), (4712, 380,
    -4541)), 2, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0082 : BasePool := (.leaf ⟨((3971, 4940, 1672), (-3572,
    1045,
    5396), (3800, -4180, 3325)),
    2, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0083 : BasePool := (.node gPool5p0_pool0Part0081
    gPool5p0_pool0Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0084 : BasePool := (.node gPool5p0_pool0Part0080
    gPool5p0_pool0Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0085 : BasePool := (.leaf ⟨((-6365, 988, 1216), (-380,
    -5909,
    2812), (1520, 2660,
    5795)), 1, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0086 : BasePool := (.leaf ⟨((-2147, -6004, -1520), (-5396,
    2603, -2660), (3040, 380,
    -5795)), 3, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0087 : BasePool := (.node gPool5p0_pool0Part0085
    gPool5p0_pool0Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0088 : BasePool := (.leaf ⟨((5339, -152, 3800), (-3800,
    -475,
    5320), (152, -6536,
    -475)), 3, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0089 : BasePool := (.leaf ⟨((-6365, -1444, -608), (380,
    1045,
    -6460), (1520, -6308, -931)),
    3, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0090 : BasePool := (.node gPool5p0_pool0Part0088
    gPool5p0_pool0Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0091 : BasePool := (.node gPool5p0_pool0Part0087
    gPool5p0_pool0Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0092 : BasePool := (.node gPool5p0_pool0Part0084
    gPool5p0_pool0Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0093 : BasePool := (.node gPool5p0_pool0Part0077
    gPool5p0_pool0Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0094 : BasePool := (.leaf ⟨((5035, 2204, -3572), (380,
    -5795,
    -3040), (-4180, 2128, -4579)), 3, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0095 : BasePool := (.leaf ⟨((3325, 5320, 1900), (-1064,
    2755,
    -5852), (-5548, 2660, 2261)), 1, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0096 : BasePool := (.node gPool5p0_pool0Part0094
    gPool5p0_pool0Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0097 : BasePool := (.leaf ⟨((3971, 4940, -1672), (-3572,
    1045,
    -5396), (-3800, 4180, 3325)), 1, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0098 : BasePool := (.leaf ⟨((4579, -4180, 2128), (-3572,
    -5035,
    -2204), (3040, 380, -5795)), 3, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0099 : BasePool := (.node gPool5p0_pool0Part0097
    gPool5p0_pool0Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0100 : BasePool := (.node gPool5p0_pool0Part0096
    gPool5p0_pool0Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0101 : BasePool := (.leaf ⟨((5909, -380, -2812), (988,
    6365, 1216), (2660, -1520, 5795)), 3, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0102 : BasePool := (.leaf ⟨((-5205, -3780, 1260), (1260,
    405,
    6420), (-3780, 5340, 405)), 0, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0103 : BasePool := (.node gPool5p0_pool0Part0101
    gPool5p0_pool0Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0104 : BasePool := (.leaf ⟨((-5205, 3780, -1260), (-1260,
    405,
    6420), (3780, 5340, 405)), 0, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0105 : BasePool := (.leaf ⟨((3435, 1980, 5220), (-180,
    6165,
    -2220),
    (-5580, 1020, 3285)), 0, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0106 : BasePool := (.node gPool5p0_pool0Part0104
    gPool5p0_pool0Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0107 : BasePool := (.node gPool5p0_pool0Part0103
    gPool5p0_pool0Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0108 : BasePool := (.node gPool5p0_pool0Part0100
    gPool5p0_pool0Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0109 : BasePool := (.leaf ⟨((-6435, -1020, -720),
    (1020, -2115, -6120), (720, -6120, 2235)), 0, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0110 : BasePool := (.leaf ⟨((1155, -2520, 5940), (3240,
    5445, 1680), (-5580, 2640, 2205)), 0, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0111 : BasePool := (.node gPool5p0_pool0Part0109
    gPool5p0_pool0Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0112 : BasePool := (.leaf ⟨((-4635, 4320, 1680),
    (-4320, -3165, -3780), (-1680, -3780, 5085)), 0, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0113 : BasePool := (.leaf ⟨((-5085, -1680, 3780),
    (1680, 4635, 4320), (-3780, 4320, -3165)), 0, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0114 : BasePool := (.node gPool5p0_pool0Part0112
    gPool5p0_pool0Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0115 : BasePool := (.node gPool5p0_pool0Part0111
    gPool5p0_pool0Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0116 : BasePool := (.leaf ⟨((-405,
    4860, 4380), (-180, -4395, 4860), (6540, 180, 405)), 0, 0, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0117 : BasePool := (.leaf ⟨((-3555, 720,
    -5460), (-5040, -3045, 2880), (-2220, 5760, 2205)), 0, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0118 : BasePool := (.node gPool5p0_pool0Part0116
    gPool5p0_pool0Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0119 : BasePool := (.leaf ⟨((5445, 600,
    3600), (-600, 6525, -180), (-3600, -180, 5475)), 0, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0120 : BasePool := (.leaf ⟨((405, -5340, -3780),
    (-6420, 405, -1260), (1260, 3780, -5205)), 0, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0121 : BasePool := (.node gPool5p0_pool0Part0119
    gPool5p0_pool0Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0122 : BasePool := (.node gPool5p0_pool0Part0118
    gPool5p0_pool0Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0123 : BasePool := (.node gPool5p0_pool0Part0115
    gPool5p0_pool0Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0124 : BasePool := (.node gPool5p0_pool0Part0108
    gPool5p0_pool0Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0125 : BasePool := (.node gPool5p0_pool0Part0093
    gPool5p0_pool0Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0126 : BasePool := (.node gPool5p0_pool0Part0062
    gPool5p0_pool0Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0127 : BasePool := (.leaf ⟨((-3645, 1560, -5220), (-4920,
    1755, 3960), (2340, 6120, 195)), 0, 0,
    13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0128 : BasePool := (.leaf ⟨((4515, 2880, -3780), (-4320,
    315,
    -4920), (-1980, 5880, 2115)), 0, 0, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0129 : BasePool := (.node gPool5p0_pool0Part0127
    gPool5p0_pool0Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0130 : BasePool := (.leaf ⟨((4515, -4320, 1980), (-2880,
    -315,
    5880), (-3780, -4920, -2115)), 0, 0,
    1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0131 : BasePool := (.leaf ⟨((-6075, -1680, 1800), (-1680,
    -675, -6300), (1800, -6300, 195)), 0, 0, 6,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0132 : BasePool := (.node gPool5p0_pool0Part0130
    gPool5p0_pool0Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0133 : BasePool := (.node gPool5p0_pool0Part0129
    gPool5p0_pool0Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0134 : BasePool := (.leaf ⟨((3645, -4920, 2340), (1560,
    -1755,
    -6120), (5220, 3960, 195)), 0,
    0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0135 : BasePool := (.leaf ⟨((405, 3780, 5340), (-1260,
    -5205,
    3780), (6420, -1260, 405)), 0, 0, 10,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0136 : BasePool := (.node gPool5p0_pool0Part0134
    gPool5p0_pool0Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0137 : BasePool := (.leaf ⟨((5445, -1680, -3240), (-2640,
    2205, -5580), (2520, 5940, 1155)), 0, 0,
    2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0138 : BasePool := (.leaf ⟨((-3555, -5460, -720), (-2220,
    2205, -5760), (5040, -2880, -3045)), 0, 0, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0139 : BasePool := (.node gPool5p0_pool0Part0137
    gPool5p0_pool0Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0140 : BasePool := (.node gPool5p0_pool0Part0136
    gPool5p0_pool0Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0141 : BasePool := (.node gPool5p0_pool0Part0133
    gPool5p0_pool0Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0142 : BasePool := (.leaf ⟨((-4125, -4320, 2700), (-4320,
    1125, -4800), (2700, -4800,
    -3555)), 0, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0143 : BasePool := (.leaf ⟨((3645, 4920, 2340), (-1560,
    -1755,
    6120), (5220, -3960, 195)),
    0, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0144 : BasePool := (.node gPool5p0_pool0Part0142
    gPool5p0_pool0Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0145 : BasePool := (.leaf ⟨((-3555, -4800, 2700), (-4800,
    1125, -4320), (2700, -4320,
    -4125)), 0, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0146 : BasePool := (.leaf ⟨((6165, -180, -2220), (1980,
    3435,
    5220), (1020, -5580, 3285)),
    0, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0147 : BasePool := (.node gPool5p0_pool0Part0145
    gPool5p0_pool0Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0148 : BasePool := (.node gPool5p0_pool0Part0144
    gPool5p0_pool0Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0149 : BasePool := (.leaf ⟨((-1755, -1560, -6120), (4920,
    3645, -2340), (3960,
    -5220, 195)), 0, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0150 : BasePool := (.leaf ⟨((2205, 2220, 5760), (5460,
    -3555,
    -720), (2880, 5040,
    -3045)), 0, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0151 : BasePool := (.node gPool5p0_pool0Part0149
    gPool5p0_pool0Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0152 : BasePool := (.leaf ⟨((-3435, -180, -5580), (-1980,
    6165, 1020), (5220,
    2220, -3285)), 0, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0153 : BasePool := (.leaf ⟨((-5355, 3060, -2220), (3780,
    4395,
    -3060), (60, -3780,
    -5355)), 0, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0154 : BasePool := (.node gPool5p0_pool0Part0152
    gPool5p0_pool0Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0155 : BasePool := (.node gPool5p0_pool0Part0151
    gPool5p0_pool0Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0156 : BasePool := (.node gPool5p0_pool0Part0148
    gPool5p0_pool0Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0157 : BasePool := (.node gPool5p0_pool0Part0141
    gPool5p0_pool0Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0158 : BasePool := (.leaf ⟨((-2115, -4920, -3780), (5880,
    -315, -2880), (1980, -4320, 4515)), 0, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0159 : BasePool := (.leaf ⟨((2085, 6120, -1080), (-1080,
    -765,
    -6420), (-6120, 2220, 765)), 0, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0160 : BasePool := (.node gPool5p0_pool0Part0158
    gPool5p0_pool0Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0161 : BasePool := (.leaf ⟨((-5445, -2640, 2520), (-1680,
    -2205, -5940), (3240, -5580, 1155)), 0, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0162 : BasePool := (.leaf ⟨((2085, 1080, 6120), (6120, 765,
    -2220), (-1080, 6420, -765)), 0, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0163 : BasePool := (.node gPool5p0_pool0Part0161
    gPool5p0_pool0Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0164 : BasePool := (.node gPool5p0_pool0Part0160
    gPool5p0_pool0Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0165 : BasePool := (.leaf ⟨((-2205, -5940, -1680),
    (5580, -1155, -3240), (2640, -2520, 5445)), 0, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0166 : BasePool := (.leaf ⟨((-5205, 1260, -3780),
    (-3780, 405, 5340), (1260, 6420, 405)), 0, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0167 : BasePool := (.node gPool5p0_pool0Part0165
    gPool5p0_pool0Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0168 : BasePool := (.leaf ⟨((-6165, -1020, -1980),
    (2220, -3285, -5220), (-180, -5580, 3435)), 0, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0169 : BasePool := (.leaf ⟨((6165, -1980, -1020),
    (180, 3435, -5580), (2220, 5220, 3285)), 0, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0170 : BasePool := (.node gPool5p0_pool0Part0168
    gPool5p0_pool0Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0171 : BasePool := (.node gPool5p0_pool0Part0167
    gPool5p0_pool0Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0172 : BasePool := (.node gPool5p0_pool0Part0164
    gPool5p0_pool0Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0173 : BasePool := (.leaf ⟨((2115,
    1980, 5880), (-3780, -4515, 2880), (4920, -4320, -315)), 0, 0, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0174 : BasePool := (.leaf ⟨((-4395, 4860,
    180), (180, 405, -6540), (-4860, -4380, -405)), 0, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0175 : BasePool := (.node gPool5p0_pool0Part0173
    gPool5p0_pool0Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0176 : BasePool := (.leaf ⟨((765, 6120,
    2220), (-1080, -2085, 6120), (6420, -1080, 765)), 0, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0177 : BasePool := (.leaf ⟨((-5705, 3130, 790),
    (-3170, -5735, -170), (610, -530, 6505)), 1, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0178 : BasePool := (.node gPool5p0_pool0Part0176
    gPool5p0_pool0Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0179 : BasePool := (.node gPool5p0_pool0Part0175
    gPool5p0_pool0Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0180 : BasePool := (.leaf ⟨((5465, 2330,
    -2770), (-3470, 1945, -5210), (-1030, 5810, 2855)), 1, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0181 : BasePool := (.leaf ⟨((-3305, -4730,
    -3110), (1730, 2585, -5770), (5390, -3730, -55)), 1, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0182 : BasePool := (.node gPool5p0_pool0Part0180
    gPool5p0_pool0Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0183 : BasePool := (.leaf ⟨((-6215, 1570,
    -1370), (470, 5255, 3890), (2030, 3590, -5095)), 1, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0184 : BasePool := (.leaf ⟨((-4105, -70, -5110),
    (4130, 3815, -3370), (3010, -5330, -2345)), 1, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0185 : BasePool := (.node gPool5p0_pool0Part0183
    gPool5p0_pool0Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0186 : BasePool := (.node gPool5p0_pool0Part0182
    gPool5p0_pool0Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0187 : BasePool := (.node gPool5p0_pool0Part0179
    gPool5p0_pool0Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0188 : BasePool := (.node gPool5p0_pool0Part0172
    gPool5p0_pool0Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0189 : BasePool := (.node gPool5p0_pool0Part0157
    gPool5p0_pool0Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0190 : BasePool := (.leaf ⟨((-4345, -3190, -3730), (3410,
    -5545, 770), (-3530, -1430, 5335)), 1, 0, 4,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0191 : BasePool := (.leaf ⟨((3305, 590, 5630), (-1210,
    -6295,
    1370), (5530, -1730, -3065)), 1, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0192 : BasePool := (.node gPool5p0_pool0Part0190
    gPool5p0_pool0Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0193 : BasePool := (.leaf ⟨((-3655, -4990, -2170), (5210,
    -2455, -3130), (1570, -3470, 5335)), 1, 0, 8,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0194 : BasePool := (.leaf ⟨((-5495, -2330, 2710), (1070,
    -5815, -2830), (3410, -1930, 5255)), 1, 0, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0195 : BasePool := (.node gPool5p0_pool0Part0193
    gPool5p0_pool0Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0196 : BasePool := (.node gPool5p0_pool0Part0192
    gPool5p0_pool0Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0197 : BasePool := (.leaf ⟨((185, 2030, 6230), (4970,
    -4105,
    1190), (4270, 4690, -1655)), 1,
    0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0198 : BasePool := (.leaf ⟨((5335, -770, 3730), (-1430,
    5545,
    3190), (-3530, -3410, 4345)), 1, 0, 17,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0199 : BasePool := (.node gPool5p0_pool0Part0197
    gPool5p0_pool0Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0200 : BasePool := (.leaf ⟨((6295, 370, -1790), (1030,
    4585,
    4570), (1510, -4670, 4345)), 1, 0, 19,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0201 : BasePool := (.leaf ⟨((-3415, 2570, -4970), (-530,
    -5945, -2710), (-5570, -1010, 3305)), 2, 0, 1,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0202 : BasePool := (.node gPool5p0_pool0Part0200
    gPool5p0_pool0Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0203 : BasePool := (.node gPool5p0_pool0Part0199
    gPool5p0_pool0Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0204 : BasePool := (.node gPool5p0_pool0Part0196
    gPool5p0_pool0Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0205 : BasePool := (.leaf ⟨((-4345, -4870, 610), (1070,
    -1735,
    -6230), (4790, -4030,
    1945)), 2, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0206 : BasePool := (.leaf ⟨((5575, -350, -3430), (-3430,
    -1225, -5450), (-350, 6430,
    -1225)), 2, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0207 : BasePool := (.node gPool5p0_pool0Part0205
    gPool5p0_pool0Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0208 : BasePool := (.leaf ⟨((2935, 4570, -3670), (4930,
    295,
    4310), (3170, -4690,
    -3305)), 2, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0209 : BasePool := (.leaf ⟨((-6295, 590, -1730), (1210,
    -3305,
    -5530), (-1370, -5630,
    3065)), 2, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0210 : BasePool := (.node gPool5p0_pool0Part0208
    gPool5p0_pool0Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0211 : BasePool := (.node gPool5p0_pool0Part0207
    gPool5p0_pool0Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0212 : BasePool := (.leaf ⟨((2855, 4310, 4030), (910,
    -4745,
    4430), (5830,
    -1370, -2665)), 2, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0213 : BasePool := (.leaf ⟨((4105, 3010, 4130), (-5110,
    2345,
    3370), (70, -5330,
    3815)), 2, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0214 : BasePool := (.node gPool5p0_pool0Part0212
    gPool5p0_pool0Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0215 : BasePool := (.leaf ⟨((-4745, 910, 4430), (-4310,
    -2855,
    -4030), (1370,
    -5830, 2665)), 2, 0, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0216 : BasePool := (.leaf ⟨((-5705, 610, 3170), (-790,
    -6505,
    -170), (3130, -530,
    5735)), 2, 0, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0217 : BasePool := (.node gPool5p0_pool0Part0215
    gPool5p0_pool0Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0218 : BasePool := (.node gPool5p0_pool0Part0214
    gPool5p0_pool0Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0219 : BasePool := (.node gPool5p0_pool0Part0211
    gPool5p0_pool0Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0220 : BasePool := (.node gPool5p0_pool0Part0204
    gPool5p0_pool0Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0221 : BasePool := (.leaf ⟨((5335, -2170, 3130), (1570,
    -3655, -5210), (3470, 4990, -2455)), 3, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0222 : BasePool := (.leaf ⟨((1625, 1930, 6050), (6350,
    -425,
    -1570), (-70, 6250, -1975)), 3, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0223 : BasePool := (.node gPool5p0_pool0Part0221
    gPool5p0_pool0Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0224 : BasePool := (.leaf ⟨((-2855, -2770, -5210), (-1030,
    -5465, 3470), (-5810, 2330, 1945)), 3, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0225 : BasePool := (.leaf ⟨((-4345, -4730, 1310), (-2830,
    985,
    -5830), (4010, -4430, -2695)), 3, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0226 : BasePool := (.node gPool5p0_pool0Part0224
    gPool5p0_pool0Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0227 : BasePool := (.node gPool5p0_pool0Part0223
    gPool5p0_pool0Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0228 : BasePool := (.leaf ⟨((5735, -530, -3130),
    (-170, -6505, 790), (-3170, -610, -5705)), 3, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0229 : BasePool := (.leaf ⟨((-4375, -4430, -2050),
    (-4150, 4825, -1570), (2570, 250, -6025)), 3, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0230 : BasePool := (.node gPool5p0_pool0Part0228
    gPool5p0_pool0Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0231 : BasePool := (.leaf ⟨((2455, 5630, 2290),
    (5770, -2935, 1030), (1910, 1630, -6055)), 3, 0, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0232 : BasePool := (.leaf ⟨((3305, 4150, -3850), (5150,
    -4055, 50), (-2350, -3050, -5305)), 3, 0, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0233 : BasePool := (.node gPool5p0_pool0Part0231
    gPool5p0_pool0Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0234 : BasePool := (.node gPool5p0_pool0Part0230
    gPool5p0_pool0Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0235 : BasePool := (.node gPool5p0_pool0Part0227
    gPool5p0_pool0Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0236 : BasePool := (.leaf ⟨((5305,
    2270, -3110), (1030, 4265, 4870), (3710, -4430, 3095)), 3, 0, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0237 : BasePool := (.leaf ⟨((3415, 5570,
    -530), (-4970, 3305, 2710), (2570, -1010, 5945)), 3, 0, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0238 : BasePool := (.node gPool5p0_pool0Part0236
    gPool5p0_pool0Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0239 : BasePool := (.leaf ⟨((3645, 4920,
    -2340), (-1560, -1755, -6120), (-5220, 3960, 195)), 0, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0240 : BasePool := (.leaf ⟨((-3045, -2880,
    -5040), (-5760, 2205, 2220), (720, 5460, -3555)), 0, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0241 : BasePool := (.node gPool5p0_pool0Part0239
    gPool5p0_pool0Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0242 : BasePool := (.node gPool5p0_pool0Part0238
    gPool5p0_pool0Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0243 : BasePool := (.leaf ⟨((-455, 5530, 3490), (6430,
    1015,
    -770), (-1190, 3370, -5495)), 1, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0244 : BasePool := (.leaf ⟨((2935,
    -3170, 4930), (-3670, 3305, 4310), (-4570, -4690, -295)), 1, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0245 : BasePool := (.node gPool5p0_pool0Part0243
    gPool5p0_pool0Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0246 : BasePool := (.leaf ⟨((-2345, 370, -6110), (-6070,
    -985,
    2270), (-790, 6470, 695)), 1, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0247 : BasePool := (.leaf ⟨((-6295,
    1370, -1210), (1730, 3065, -5530), (-590, -5630, -3305)), 1, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0248 : BasePool := (.node gPool5p0_pool0Part0246
    gPool5p0_pool0Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0249 : BasePool := (.node gPool5p0_pool0Part0245
    gPool5p0_pool0Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0250 : BasePool := (.node gPool5p0_pool0Part0242
    gPool5p0_pool0Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0251 : BasePool := (.node gPool5p0_pool0Part0235
    gPool5p0_pool0Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0252 : BasePool := (.node gPool5p0_pool0Part0220
    gPool5p0_pool0Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0253 : BasePool := (.node gPool5p0_pool0Part0189
    gPool5p0_pool0Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0254 : BasePool := (.node gPool5p0_pool0Part0126
    gPool5p0_pool0Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0255 : BasePool := (.leaf ⟨((4375, -2570, 4150), (-2050,
    -6025, -1570), (4430,
    -250, -4825)), 1, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0256 : BasePool := (.leaf ⟨((5705, -2170, 2390), (-2030,
    -6185, -770), (2510, -70,
    -6055)), 1, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0257 : BasePool := (.node gPool5p0_pool0Part0255
    gPool5p0_pool0Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0258 : BasePool := (.leaf ⟨((6265, 1630, 1030), (-470,
    -2105,
    6190), (1870, -5990,
    -1895)), 1, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0259 : BasePool := (.leaf ⟨((6505, -170, 790), (-530,
    -5735,
    3130), (610, -3170, -5705)),
    1, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0260 : BasePool := (.node gPool5p0_pool0Part0258
    gPool5p0_pool0Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0261 : BasePool := (.node gPool5p0_pool0Part0257
    gPool5p0_pool0Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0262 : BasePool := (.leaf ⟨((1945, 6250, -350), (3250,
    -695,
    5650), (5350, -1850,
    -3305)), 1, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0263 : BasePool := (.leaf ⟨((4535, 4670, 770), (170, 905,
    -6490), (-4730, 4510, 505)), 1,
    0, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0264 : BasePool := (.node gPool5p0_pool0Part0262
    gPool5p0_pool0Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0265 : BasePool := (.leaf ⟨((4985, 4130, 1030), (-1370, 55,
    6410), (4030, -5090, 905)), 2, 0,
    2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0266 : BasePool := (.leaf ⟨((5815, -1070, -2830), (2330,
    5495,
    2710), (1930, -3410, 5255)), 2, 0, 3,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0267 : BasePool := (.node gPool5p0_pool0Part0265
    gPool5p0_pool0Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0268 : BasePool := (.node gPool5p0_pool0Part0264
    gPool5p0_pool0Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0269 : BasePool := (.node gPool5p0_pool0Part0261
    gPool5p0_pool0Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0270 : BasePool := (.leaf ⟨((2105, 470, 6190), (1630, 6265,
    -1030), (-5990, 1870,
    1895)), 2, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0271 : BasePool := (.leaf ⟨((-905, -4670, -4510), (-170,
    -4535, 4730), (-6490, 770, 505)),
    2, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0272 : BasePool := (.node gPool5p0_pool0Part0270
    gPool5p0_pool0Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0273 : BasePool := (.leaf ⟨((-5545, 3410, -770), (3190,
    4345,
    -3730), (-1430, -3530,
    -5335)), 2, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0274 : BasePool := (.leaf ⟨((-1945, -4030, -4790), (-6230,
    1735, 1070), (610, 4870,
    -4345)), 2, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0275 : BasePool := (.node gPool5p0_pool0Part0273
    gPool5p0_pool0Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0276 : BasePool := (.node gPool5p0_pool0Part0272
    gPool5p0_pool0Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0277 : BasePool := (.leaf ⟨((-985, -370, -6470), (-6070,
    2345,
    790),
    (2270, 6110, -695)), 2, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0278 : BasePool := (.leaf ⟨((5945, -2350, 1450), (-1850,
    -5945, -2050),
    (2050, 1450, -6055)), 2, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0279 : BasePool := (.node gPool5p0_pool0Part0277
    gPool5p0_pool0Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0280 : BasePool := (.leaf ⟨((6025, -2570, -250), (2050,
    4375,
    4430),
    (-1570, -4150, 4825)), 2, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0281 : BasePool := (.leaf ⟨((-2935, -5770, 1030), (-5630,
    2455, -2290),
    (1630, -1910, -6055)), 2, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0282 : BasePool := (.node gPool5p0_pool0Part0280
    gPool5p0_pool0Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0283 : BasePool := (.node gPool5p0_pool0Part0279
    gPool5p0_pool0Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0284 : BasePool := (.node gPool5p0_pool0Part0276
    gPool5p0_pool0Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0285 : BasePool := (.node gPool5p0_pool0Part0269
    gPool5p0_pool0Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0286 : BasePool := (.leaf ⟨((-2695, -5450,
    2450), (-5950, 2695, -550), (-550, -2450, -6055)), 3, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0287 : BasePool := (.leaf ⟨((-4535, 4730, -170),
    (770, 505, -6490), (-4670, -4510, -905)), 3, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0288 : BasePool := (.node gPool5p0_pool0Part0286
    gPool5p0_pool0Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0289 : BasePool := (.leaf ⟨((5495, -2330, -2710),
    (1070, 5815, -2830), (3410, 1930, 5255)), 3, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0290 : BasePool := (.leaf ⟨((1625, 70, 6350), (-6050,
    -1975, 1570), (1930, -6250, -425)), 3, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0291 : BasePool := (.node gPool5p0_pool0Part0289
    gPool5p0_pool0Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0292 : BasePool := (.node gPool5p0_pool0Part0288
    gPool5p0_pool0Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0293 : BasePool := (.leaf ⟨((4345, 4670, 1510),
    (-4570, 4585, -1030), (-1790, -370, 6295)), 3, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0294 : BasePool := (.leaf ⟨((3095, -4430, 3710),
    (4870, 4265, 1030), (-3110, 2270, 5305)), 3, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0295 : BasePool := (.node gPool5p0_pool0Part0293
    gPool5p0_pool0Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0296 : BasePool := (.leaf ⟨((-55, 5950, 2750),
    (-6550, 55, -250), (-250, -2750, 5945)), 3, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0297 : BasePool := (.leaf ⟨((-5305, 2350, 3050), (3850,
    3305, 4150), (-50, 5150, -4055)), 3, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0298 : BasePool := (.node gPool5p0_pool0Part0296
    gPool5p0_pool0Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0299 : BasePool := (.node gPool5p0_pool0Part0295
    gPool5p0_pool0Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0300 : BasePool := (.node gPool5p0_pool0Part0292
    gPool5p0_pool0Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0301 : BasePool := (.leaf ⟨((5945,
    -2570, 1010), (530, 3415, 5570), (-2710, -4970, 3305)), 3, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0302 : BasePool := (.leaf ⟨((-5705, -610,
    -3170), (790, -6505, -170), (-3130, -530, 5735)), 3, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0303 : BasePool := (.node gPool5p0_pool0Part0301
    gPool5p0_pool0Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0304 : BasePool := (.leaf ⟨((2115,
    -1020, 6120), (-5508, -3285, 1356), (2856, -5580, -1917)), 0, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0305 : BasePool := (.leaf ⟨((6363, -1560,
    -216), (216, 1755, -6312), (1560, 6120, 1755)), 0, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0306 : BasePool := (.node gPool5p0_pool0Part0304
    gPool5p0_pool0Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0307 : BasePool := (.node gPool5p0_pool0Part0303
    gPool5p0_pool0Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0308 : BasePool := (.leaf ⟨((5355,
    2220, -3060), (-2988, -765, -5784), (-2316, 6120, 387)), 0, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0309 : BasePool := (.leaf ⟨((-4059, -2520,
    4488), (-600, -5445, -3600), (5112, -2640, 3141)), 0, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0310 : BasePool := (.node gPool5p0_pool0Part0308
    gPool5p0_pool0Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0311 : BasePool := (.leaf ⟨((-2115,
    -1020, -6120), (-5508, 3285, 1356), (2856, 5580, -1917)), 0, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0312 : BasePool := (.leaf ⟨((-4029,
    -3780, 3528), (-3780, 5205, 1260), (-3528, -1260, -5379)), 0, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0313 : BasePool := (.node gPool5p0_pool0Part0311
    gPool5p0_pool0Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0314 : BasePool := (.node gPool5p0_pool0Part0310
    gPool5p0_pool0Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0315 : BasePool := (.node gPool5p0_pool0Part0307
    gPool5p0_pool0Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0316 : BasePool := (.node gPool5p0_pool0Part0300
    gPool5p0_pool0Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0317 : BasePool := (.node gPool5p0_pool0Part0285
    gPool5p0_pool0Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0318 : BasePool := (.leaf ⟨((3645, 4380, -3240), (-4068,
    -405,
    -5124), (-3624, 4860, 2493)),
    0, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0319 : BasePool := (.leaf ⟨((-4923, -1800, 3936), (-264,
    6075,
    2448), (-4320, 1680, -4635)), 0, 2,
    13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0320 : BasePool := (.node gPool5p0_pool0Part0318
    gPool5p0_pool0Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0321 : BasePool := (.leaf ⟨((5859, -1680, 2412), (-2880,
    -2205, 5460), (-588, -5940, -2709)), 0,
    2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0322 : BasePool := (.leaf ⟨((-1437, 3060, -5616), (-4716,
    -4395, -1188), (-4320, 3780, 3165)), 0, 2,
    19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0323 : BasePool := (.node gPool5p0_pool0Part0321
    gPool5p0_pool0Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0324 : BasePool := (.node gPool5p0_pool0Part0320
    gPool5p0_pool0Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0325 : BasePool := (.leaf ⟨((3435, -180, 5580), (2988,
    -5475,
    -2016), (4716, 3600,
    -2787)), 0, 2, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0326 : BasePool := (.leaf ⟨((-4293, -4920, -576), (-1224,
    315,
    6432), (-4800, 4320,
    -1125)), 0, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0327 : BasePool := (.node gPool5p0_pool0Part0325
    gPool5p0_pool0Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0328 : BasePool := (.leaf ⟨((2781, 720, 5892), (-4800,
    -3555,
    2700), (3492, -5460,
    -981)), 0, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0329 : BasePool := (.leaf ⟨((3435, 5580, -180), (1548,
    -1155,
    -6264), (-5364, 3240,
    -1923)), 0, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0330 : BasePool := (.node gPool5p0_pool0Part0328
    gPool5p0_pool0Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0331 : BasePool := (.node gPool5p0_pool0Part0327
    gPool5p0_pool0Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0332 : BasePool := (.node gPool5p0_pool0Part0324
    gPool5p0_pool0Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0333 : BasePool := (.leaf ⟨((-4437, -1020, 4716), (4284,
    2115,
    4488), (-2220, 6120, -765)), 0, 3, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0334 : BasePool := (.leaf ⟨((-4989, -4248, -180), (-2952,
    3261,
    4860), (-3060, 3780, -4395)), 0, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0335 : BasePool := (.node gPool5p0_pool0Part0333
    gPool5p0_pool0Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0336 : BasePool := (.leaf ⟨((6165, 180, 2220), (-2004,
    -2403,
    5760), (972, -6096, -2205)), 0, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0337 : BasePool := (.leaf ⟨((-4125, -2700, 4320), (-1836,
    5973, 1980),
    (-4752, 36, -4515)), 0, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0338 : BasePool := (.node gPool5p0_pool0Part0336
    gPool5p0_pool0Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0339 : BasePool := (.node gPool5p0_pool0Part0335
    gPool5p0_pool0Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0340 : BasePool := (.leaf ⟨((-3267, -2844, 4920), (-5340,
    -405, -3780), (1944, -5892, -2115)), 0, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0341 : BasePool := (.leaf ⟨((5157, 2424, -3240), (-1800,
    6075,
    1680), (3624, -432, 5445)), 0, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0342 : BasePool := (.node gPool5p0_pool0Part0340
    gPool5p0_pool0Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0343 : BasePool := (.leaf ⟨((-21, -2772, -5940), (-2772,
    -5379,
    2520), (-5940, 2520, -1155)), 0, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0344 : BasePool := (.leaf ⟨((-1125, -4800, -4320), (-6336,
    -27,
    1680), (-1248, 4464, -4635)), 0, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0345 : BasePool := (.node gPool5p0_pool0Part0343
    gPool5p0_pool0Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0346 : BasePool := (.node gPool5p0_pool0Part0342
    gPool5p0_pool0Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0347 : BasePool := (.node gPool5p0_pool0Part0339
    gPool5p0_pool0Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0348 : BasePool := (.node gPool5p0_pool0Part0332
    gPool5p0_pool0Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0349 : BasePool := (.leaf ⟨((6459,
    288, 1080), (-288, -5691, 3240), (1080, -3240, -5595)), 0, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0350 : BasePool := (.leaf ⟨((-4131, 708,
    -5040), (1692, -5931, -2220), (-4800, -2700, 3555)), 0, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0351 : BasePool := (.node gPool5p0_pool0Part0349
    gPool5p0_pool0Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0352 : BasePool := (.leaf ⟨((-4989,
    3852, -1800), (1548, -939, -6300), (-3960, -5220, -195)), 0, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0353 : BasePool := (.leaf ⟨((-189, 6552,
    -60), (-5352, -189, -3780), (-3780, -60, 5355)), 0, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0354 : BasePool := (.node gPool5p0_pool0Part0352
    gPool5p0_pool0Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0355 : BasePool := (.node gPool5p0_pool0Part0351
    gPool5p0_pool0Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0356 : BasePool := (.leaf ⟨((6165, -1020, -1980), (-1476,
    2493, -5880), (1668, 5976, 2115)), 0, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0357 : BasePool := (.leaf ⟨((-6501, -432, 720), (-432,
    -3099,
    -5760), (720, -5760, 3045)), 0, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0358 : BasePool := (.node gPool5p0_pool0Part0356
    gPool5p0_pool0Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0359 : BasePool := (.leaf ⟨((-6237, 2016, -60), (-1680,
    -5085,
    3780), (1116, 3612, 5355)), 0, 4, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0360 : BasePool := (.leaf ⟨((-5445, 1680, -3240), (3600,
    3429,
    -4272), (600, -5328, -3771)), 0, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0361 : BasePool := (.node gPool5p0_pool0Part0359
    gPool5p0_pool0Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0362 : BasePool := (.node gPool5p0_pool0Part0358
    gPool5p0_pool0Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0363 : BasePool := (.node gPool5p0_pool0Part0355
    gPool5p0_pool0Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0364 : BasePool := (.leaf ⟨((-3645, 36, -5448), (5340,
    1323,
    -3564), (1080, -6420, -765)), 0, 6,
    17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0365 : BasePool := (.leaf ⟨((2115, 6204, -72), (1980, -747,
    -6204), (-5880, 1980, -2115)), 0, 6, 18,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0366 : BasePool := (.node gPool5p0_pool0Part0364
    gPool5p0_pool0Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0367 : BasePool := (.leaf ⟨((-1155, -3240, -5580), (3240,
    4611, -3348), (5580, -3348, 789)), 0, 6,
    20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0368 : BasePool := (.leaf ⟨((-1945, -3250, -5350), (-6250,
    695, 1850), (-350, 5650, -3305)), 1, 0, 15,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0369 : BasePool := (.node gPool5p0_pool0Part0367
    gPool5p0_pool0Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0370 : BasePool := (.node gPool5p0_pool0Part0366
    gPool5p0_pool0Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0371 : BasePool := (.leaf ⟨((2855, -4030, 4310), (-5830,
    -2665, 1370), (910, -4430, -4745)),
    1, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0372 : BasePool := (.leaf ⟨((-4745, -4430, 910), (-1370,
    2665,
    5830), (-4310, 4030, -2855)), 1, 0,
    20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0373 : BasePool := (.node gPool5p0_pool0Part0371
    gPool5p0_pool0Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0374 : BasePool := (.leaf ⟨((-5945, -530, -2710), (2570,
    -3415, -4970), (-1010, -5570, 3305)), 2,
    0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0375 : BasePool := (.leaf ⟨((2105, 5990, 1630), (6190,
    -1895,
    -1030), (-470, 1870, -6265)), 2, 0, 3,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0376 : BasePool := (.node gPool5p0_pool0Part0374
    gPool5p0_pool0Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0377 : BasePool := (.node gPool5p0_pool0Part0373
    gPool5p0_pool0Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0378 : BasePool := (.node gPool5p0_pool0Part0370
    gPool5p0_pool0Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0379 : BasePool := (.node gPool5p0_pool0Part0363
    gPool5p0_pool0Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0380 : BasePool := (.node gPool5p0_pool0Part0348
    gPool5p0_pool0Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0381 : BasePool := (.node gPool5p0_pool0Part0317
    gPool5p0_pool0Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0382 : BasePool := (.leaf ⟨((3305, 5570, -1010), (4970,
    -3415, -2570), (-2710, 530, -5945)), 2, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0383 : BasePool := (.leaf ⟨((4825, 250, 4430), (-1570,
    -6025,
    2050), (4150, -2570, -4375)), 2, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0384 : BasePool := (.node gPool5p0_pool0Part0382
    gPool5p0_pool0Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0385 : BasePool := (.leaf ⟨((5545, -770, 3410), (1430,
    -5335, -3530), (3190, 3730, -4345)), 2, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0386 : BasePool := (.leaf ⟨((-4615, 4430, -1430), (2330,
    455,
    -6110), (-4030, -4810, -1895)), 2, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0387 : BasePool := (.node gPool5p0_pool0Part0385
    gPool5p0_pool0Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0388 : BasePool := (.node gPool5p0_pool0Part0384
    gPool5p0_pool0Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0389 : BasePool := (.leaf ⟨((-3305, -350, -5650),
    (5350, 1945, -3250), (1850, -6250, -695)), 2, 0, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0390 : BasePool := (.leaf ⟨((-55, 2750, 5950), (-250,
    5945, -2750), (-6550, -250, 55)), 2, 0, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0391 : BasePool := (.node gPool5p0_pool0Part0389
    gPool5p0_pool0Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0392 : BasePool := (.leaf ⟨((4105, -70, 5110), (-4130,
    3815, 3370), (-3010, -5330, 2345)), 3, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0393 : BasePool := (.leaf ⟨((5545, 770, -3410), (-1430,
    -5335,
    -3530), (-3190, 3730, -4345)), 3, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0394 : BasePool := (.node gPool5p0_pool0Part0392
    gPool5p0_pool0Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0395 : BasePool := (.node gPool5p0_pool0Part0391
    gPool5p0_pool0Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0396 : BasePool := (.node gPool5p0_pool0Part0388
    gPool5p0_pool0Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0397 : BasePool := (.leaf ⟨((-1945, -6230,
    -610), (4030, -1735, 4870), (-4790, 1070, 4345)), 3, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0398 : BasePool := (.leaf ⟨((6455, 490, -1030),
    (1010, 295, 6470), (530, -6530, 215)), 3, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0399 : BasePool := (.node gPool5p0_pool0Part0397
    gPool5p0_pool0Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0400 : BasePool := (.leaf ⟨((3305, 3850, -4150),
    (2350, -5305, -3050), (-5150, 50, -4055)), 3, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0401 : BasePool := (.leaf ⟨((4105, 4130, 3010), (70,
    3815, -5330), (-5110, 3370, 2345)), 3, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0402 : BasePool := (.node gPool5p0_pool0Part0400
    gPool5p0_pool0Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0403 : BasePool := (.node gPool5p0_pool0Part0399
    gPool5p0_pool0Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0404 : BasePool := (.leaf ⟨((-4585, 370,
    4670), (-1030, 6295, -1510), (-4570, -1790, -4345)), 3, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0405 : BasePool := (.leaf ⟨((5661, -3060,
    1248), (2220, 5355, 3060), (-2448, -2220, 5661)), 0, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0406 : BasePool := (.node gPool5p0_pool0Part0404
    gPool5p0_pool0Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0407 : BasePool := (.leaf ⟨((4125, 4320,
    2700), (-432, -3165, 5724), (5076, -3780, -1707)), 0, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0408 : BasePool := (.leaf ⟨((-4515, -1980,
    -4320), (4572, -3435, -3204), (-1296, -5220, 3747)), 0, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0409 : BasePool := (.node gPool5p0_pool0Part0407
    gPool5p0_pool0Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0410 : BasePool := (.node gPool5p0_pool0Part0406
    gPool5p0_pool0Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0411 : BasePool := (.node gPool5p0_pool0Part0403
    gPool5p0_pool0Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0412 : BasePool := (.node gPool5p0_pool0Part0396
    gPool5p0_pool0Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0413 : BasePool := (.leaf ⟨((5475, -180, 3600), (2988,
    -3435,
    -4716), (2016, 5580, -2787)), 0, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0414 : BasePool := (.leaf ⟨((2709, 5940, -588), (5460,
    -2205,
    2880), (2412, -1680, -5859)), 0, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0415 : BasePool := (.node gPool5p0_pool0Part0413
    gPool5p0_pool0Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0416 : BasePool := (.leaf ⟨((4293, 3960, -2976), (2424,
    1755,
    5832), (4320, -4920, -315)), 0, 2, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0417 : BasePool := (.leaf ⟨((-6147, 1260, -1896), (-2004,
    -405, 6228), (1080, 6420, 765)), 0, 2, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0418 : BasePool := (.node gPool5p0_pool0Part0416
    gPool5p0_pool0Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0419 : BasePool := (.node gPool5p0_pool0Part0415
    gPool5p0_pool0Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0420 : BasePool := (.leaf ⟨((-4677, 1080, -4464), (4536,
    2085,
    -4248), (720, -6120, -2235)), 0, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0421 : BasePool := (.leaf ⟨((6165, -2220, 180), (-972,
    -2205,
    6096), (-2004, -5760, -2403)), 0, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0422 : BasePool := (.node gPool5p0_pool0Part0420
    gPool5p0_pool0Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0423 : BasePool := (.leaf ⟨((4989, 180, 4248), (-3060,
    -4395,
    3780), (2952, -4860, -3261)), 0, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0424 : BasePool := (.leaf ⟨((5157, -1800, 3624), (2424,
    6075,
    -432), (-3240, 1680, 5445)), 0, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0425 : BasePool := (.node gPool5p0_pool0Part0423
    gPool5p0_pool0Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0426 : BasePool := (.node gPool5p0_pool0Part0422
    gPool5p0_pool0Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0427 : BasePool := (.node gPool5p0_pool0Part0419
    gPool5p0_pool0Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0428 : BasePool := (.leaf ⟨((6237, -1980, 384), (-1884,
    -6165,
    -1188), (720, 1020, -6435)), 0, 3,
    10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0429 : BasePool := (.leaf ⟨((5691, -2880, 1512), (2880,
    3045,
    -5040), (1512, 5040, 3909)), 0, 3, 11,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0430 : BasePool := (.node gPool5p0_pool0Part0428
    gPool5p0_pool0Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0431 : BasePool := (.leaf ⟨((315, -4920, -4320), (-5832,
    1755,
    -2424), (2976, 3960, -4293)), 0, 3,
    13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0432 : BasePool := (.leaf ⟨((2115, 5880, 1980), (-72, 2115,
    -6204), (-6204, 1980, 747)), 0, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0433 : BasePool := (.node gPool5p0_pool0Part0431
    gPool5p0_pool0Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0434 : BasePool := (.node gPool5p0_pool0Part0430
    gPool5p0_pool0Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0435 : BasePool := (.leaf ⟨((-5085, 1680, 3780), (4032,
    675,
    5124), (924, 6300, -1557)), 0, 3, 17,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0436 : BasePool := (.leaf ⟨((-4635, -4320, 1680), (-1248,
    -1125, -6336), (4464, -4800, -27)), 0, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0437 : BasePool := (.node gPool5p0_pool0Part0435
    gPool5p0_pool0Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0438 : BasePool := (.leaf ⟨((3099, 5760, -432), (-5760,
    3045,
    -720), (-432, 720, 6501)), 0, 3, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0439 : BasePool := (.leaf ⟨((5859, -1680, -2412), (-2880,
    -2205, -5460), (588, 5940, -2709)), 0, 3, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0440 : BasePool := (.node gPool5p0_pool0Part0438
    gPool5p0_pool0Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0441 : BasePool := (.node gPool5p0_pool0Part0437
    gPool5p0_pool0Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0442 : BasePool := (.node gPool5p0_pool0Part0434
    gPool5p0_pool0Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0443 : BasePool := (.node gPool5p0_pool0Part0427
    gPool5p0_pool0Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0444 : BasePool := (.node gPool5p0_pool0Part0412
    gPool5p0_pool0Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0445 : BasePool := (.leaf ⟨((-6237, 60, 2016), (-1116,
    5355,
    -3612), (-1680,
    -3780, -5085)), 0, 3, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0446 : BasePool := (.leaf ⟨((4125, 2700, 4320), (1836,
    -5973,
    1980), (4752, -36,
    -4515)), 0, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0447 : BasePool := (.node gPool5p0_pool0Part0445
    gPool5p0_pool0Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0448 : BasePool := (.leaf ⟨((1917, -1356, 6120), (5580,
    3285,
    -1020), (-2856,
    5508, 2115)), 0, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0449 : BasePool := (.leaf ⟨((-3645, -5340, 1080), (-36,
    1323,
    6420), (-5448, 3564,
    -765)), 0, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0450 : BasePool := (.node gPool5p0_pool0Part0448
    gPool5p0_pool0Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0451 : BasePool := (.node gPool5p0_pool0Part0447
    gPool5p0_pool0Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0452 : BasePool := (.leaf ⟨((6075, -1800, -1680), (264,
    4923,
    -4320),
    (2448, 3936, 4635)), 0, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0453 : BasePool := (.leaf ⟨((-3261, -2952, -4860), (-4248,
    4989, -180), (3780,
    3060, -4395)), 0, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0454 : BasePool := (.node gPool5p0_pool0Part0452
    gPool5p0_pool0Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0455 : BasePool := (.leaf ⟨((4395, -3060, 3780), (4716,
    1437,
    -4320), (1188,
    5616, 3165)), 0, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0456 : BasePool := (.leaf ⟨((-4923, -3936, -1800), (4320,
    -4635, -1680), (-264,
    -2448, 6075)), 0, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0457 : BasePool := (.node gPool5p0_pool0Part0455
    gPool5p0_pool0Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0458 : BasePool := (.node gPool5p0_pool0Part0454
    gPool5p0_pool0Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0459 : BasePool := (.node gPool5p0_pool0Part0451
    gPool5p0_pool0Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0460 : BasePool := (.leaf ⟨((-3285, -5220, -2220), (4164,
    -477, -5040), (3852, -3936, 3555)), 0, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0461 : BasePool := (.leaf ⟨((-1317, -5544, -3240), (-6120,
    2085, -1080), (1944, 2808, -5595)), 0, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0462 : BasePool := (.node gPool5p0_pool0Part0460
    gPool5p0_pool0Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0463 : BasePool := (.leaf ⟨((-2493, -1476, -5880),
    (-1020, -6165, 1980), (-5976, 1668, 2115)), 0, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0464 : BasePool := (.leaf ⟨((3435, -180, 5580),
    (-5364, -1923, 3240), (1548, -6264, -1155)), 0, 4, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0465 : BasePool := (.node gPool5p0_pool0Part0463
    gPool5p0_pool0Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0466 : BasePool := (.node gPool5p0_pool0Part0462
    gPool5p0_pool0Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0467 : BasePool := (.leaf ⟨((2205,
    5460, 2880), (3276, 1557, -5460), (-5232, 3276, -2205)), 0, 4, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0468 : BasePool := (.leaf ⟨((4395, 3996,
    2772), (4860, -3747, -2304), (180, 3600, -5475)), 0, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0469 : BasePool := (.node gPool5p0_pool0Part0467
    gPool5p0_pool0Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0470 : BasePool := (.leaf ⟨((3555, -4800,
    2700), (-720, 2781, 5892), (-5460, -3492, 981)), 0, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0471 : BasePool := (.leaf ⟨((6435, 36, -1248),
    (1020, 3627, 5364), (720, -5460, 3555)), 0, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0472 : BasePool := (.node gPool5p0_pool0Part0470
    gPool5p0_pool0Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0473 : BasePool := (.node gPool5p0_pool0Part0469
    gPool5p0_pool0Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0474 : BasePool := (.node gPool5p0_pool0Part0466
    gPool5p0_pool0Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0475 : BasePool := (.node gPool5p0_pool0Part0459
    gPool5p0_pool0Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0476 : BasePool := (.leaf ⟨((4125, 1836, 4752), (2700,
    -5973,
    -36), (4320, 1980, -4515)), 0, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0477 : BasePool := (.leaf ⟨((-6165,
    -372, 2196), (-180, 6525, 600), (-2220, 504, -6147)), 0, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0478 : BasePool := (.node gPool5p0_pool0Part0476
    gPool5p0_pool0Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0479 : BasePool := (.leaf ⟨((-2205,
    -6096, -972), (5760, -2403, 2004), (-2220, -180, 6165)), 0, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0480 : BasePool := (.leaf ⟨((-3435, 1548,
    -5364), (5580, 1155, -3240), (180, -6264, -1923)), 0, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0481 : BasePool := (.node gPool5p0_pool0Part0479
    gPool5p0_pool0Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0482 : BasePool := (.node gPool5p0_pool0Part0478
    gPool5p0_pool0Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0483 : BasePool := (.leaf ⟨((4125, -432, 5076), (4320,
    -3165,
    -3780), (2700, 5724, -1707)), 0, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0484 : BasePool := (.leaf ⟨((-1125, -1248, -6336), (-4320,
    -4635, 1680), (-4800, 4464, -27)), 0, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0485 : BasePool := (.node gPool5p0_pool0Part0483
    gPool5p0_pool0Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0486 : BasePool := (.leaf ⟨((-5475, -2016, 2988), (-3600,
    2787, -4716), (180, -5580, -3435)), 0, 6, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0487 : BasePool := (.leaf ⟨((-5733, 2880, -1344), (-1344,
    315,
    6408), (2880, 5880, 315)), 0, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0488 : BasePool := (.node gPool5p0_pool0Part0486
    gPool5p0_pool0Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0489 : BasePool := (.node gPool5p0_pool0Part0485
    gPool5p0_pool0Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0490 : BasePool := (.node gPool5p0_pool0Part0482
    gPool5p0_pool0Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0491 : BasePool := (.leaf ⟨((-2115, -3780, -4920), (-5892,
    -405, 2844), (-1944, 5340, -3267)), 0,
    2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0492 : BasePool := (.leaf ⟨((-4677, -720, -4536), (4464,
    -2235, -4248), (-1080, -6120, 2085)), 0, 2,
    16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0493 : BasePool := (.node gPool5p0_pool0Part0491
    gPool5p0_pool0Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0494 : BasePool := (.leaf ⟨((-6165, -1020, 1980), (-1188,
    6435, -384), (-1884, -720, -6237)), 0,
    2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0495 : BasePool := (.leaf ⟨((-4893, -1260, 4176), (-3276,
    5205, -2268), (-2880, -3780, -4515)), 0, 2,
    17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0496 : BasePool := (.node gPool5p0_pool0Part0494
    gPool5p0_pool0Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0497 : BasePool := (.node gPool5p0_pool0Part0493
    gPool5p0_pool0Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0498 : BasePool := (.leaf ⟨((-1317, -6120, -1944), (-5544,
    2085, -2808), (3240, 1080,
    -5595)), 0, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0499 : BasePool := (.leaf ⟨((-5973, 1980, -1836), (-36,
    -4515,
    -4752), (-2700, -4320,
    4125)), 0, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0500 : BasePool := (.node gPool5p0_pool0Part0498
    gPool5p0_pool0Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0501 : BasePool := (.leaf ⟨((5595, -1080, 3240), (-2808,
    2085,
    5544), (-1944, -6120,
    1317)), 0, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0502 : BasePool := (.leaf ⟨((-3435, -5220, 1980), (3492,
    -195,
    5544), (-4356, 3960, 2883)),
    0, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0503 : BasePool := (.node gPool5p0_pool0Part0501
    gPool5p0_pool0Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0504 : BasePool := (.node gPool5p0_pool0Part0500
    gPool5p0_pool0Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0505 : BasePool := (.node gPool5p0_pool0Part0497
    gPool5p0_pool0Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0506 : BasePool := (.node gPool5p0_pool0Part0490
    gPool5p0_pool0Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0507 : BasePool := (.node gPool5p0_pool0Part0475
    gPool5p0_pool0Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0508 : BasePool := (.node gPool5p0_pool0Part0444
    gPool5p0_pool0Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0509 : BasePool := (.node gPool5p0_pool0Part0381
    gPool5p0_pool0Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p0_pool0Part0510 : BasePool := (.node gPool5p0_pool0Part0254
    gPool5p0_pool0Part0509)

/-- Generated certificate root. -/
noncomputable def pool0 : BasePool := gPool5p0_pool0Part0510

theorem pool0_ok : poolValid 19 23 dirs19 dirs23 pool0 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
