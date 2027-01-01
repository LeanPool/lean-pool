/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p20 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool20` for the quad geo pool8p20 case. -/
noncomputable abbrev gPool8p20_pool20_part_0000 : BasePool := (.leaf ⟨((-7315, -6520, 2020), (-280,
    3245, 9460), (-6820, 6860, -2555)), 2, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0001 : BasePool := (.leaf ⟨((-6355, -4360, -6380),
    (-6040,
    7955, 580), (4820, 4220, -7685)), 2, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0002 : BasePool := (.node gPool8p20_pool20_part_0000
    gPool8p20_pool20_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0003 : BasePool := (.leaf ⟨((-1555, -9640, -2180), (3560,
    -2605, 8980), (-9220, 620, 3835)), 2, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0004 : BasePool := (.leaf ⟨((-1555, 3560, 9220), (9640,
    2605,
    620), (-2180, 8980, -3835)), 2, 0, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0005 : BasePool := (.node gPool8p20_pool20_part_0003
    gPool8p20_pool20_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0006 : BasePool := (.node gPool8p20_pool20_part_0002
    gPool8p20_pool20_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0007 : BasePool := (.leaf ⟨((4205, 8120, 4060),
    (-8680, 2285, 4420), (2660, -5380, 8005)), 2, 0, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0008 : BasePool := (.leaf ⟨((-9715, 2020, 1280), (580,
    -3205, 9460), (2320, 9260, 2995)), 3, 0, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0009 : BasePool := (.node gPool8p20_pool20_part_0007
    gPool8p20_pool20_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0010 : BasePool := (.leaf ⟨((8525, 5200, 620), (5120,
    -8525, 1100), (1100, -620, -9925)), 3, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0011 : BasePool := (.leaf ⟨((8845, -2320, 4060), (-4480,
    -1715,
    8780), (-1340, -9580, -2555)), 3, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0012 : BasePool := (.node gPool8p20_pool20_part_0010
    gPool8p20_pool20_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0013 : BasePool := (.node gPool8p20_pool20_part_0009
    gPool8p20_pool20_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0014 : BasePool := (.node gPool8p20_pool20_part_0006
    gPool8p20_pool20_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0015 : BasePool := (.leaf ⟨((-9005, 20,
    4360), (-4180, -2885, -8620), (1240, -9580, 2605)), 3, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0016 : BasePool := (.leaf ⟨((8645, 4060,
    -2980), (-4540, 8845, -1120), (2180, 2320, 9485)), 3, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0017 : BasePool := (.node gPool8p20_pool20_part_0015
    gPool8p20_pool20_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0018 : BasePool := (.leaf ⟨((2605, 620,
    9640), (8980, -3835, -2180), (3560, 9220, -1555)), 3, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0019 : BasePool := (.leaf ⟨((-7675, 3100,
    -5620), (3620, 9325, 200), (5300, -1880, -8275)), 3, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0020 : BasePool := (.node gPool8p20_pool20_part_0018
    gPool8p20_pool20_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0021 : BasePool := (.node gPool8p20_pool20_part_0017
    gPool8p20_pool20_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0022 : BasePool := (.leaf ⟨((3245, 9100, 2600), (-9100,
    2245, 3500), (2600, -3500, 9005)), 3, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0023 : BasePool := (.leaf ⟨((2995, -3700, 8800), (6700,
    -5755, -4700), (6800, 7300, 755)), 3, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0024 : BasePool := (.node gPool8p20_pool20_part_0022
    gPool8p20_pool20_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0025 : BasePool := (.leaf ⟨((-5365, -8120, -2320), (4280,
    -245, -9040), (7280, -5840, 3605)), 3, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0026 : BasePool := (.leaf ⟨((-9205, 2320, -3160), (3920,
    5365, -7480), (-40, -8120, -5845)), 3, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0027 : BasePool := (.node gPool8p20_pool20_part_0025
    gPool8p20_pool20_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0028 : BasePool := (.node gPool8p20_pool20_part_0024
    gPool8p20_pool20_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0029 : BasePool := (.node gPool8p20_pool20_part_0021
    gPool8p20_pool20_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0030 : BasePool := (.node gPool8p20_pool20_part_0014
    gPool8p20_pool20_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0031 : BasePool := (.leaf ⟨((-4805, -5620, -6740),
    (-1420,
    -7085, 6920), (-8660, 4280,
    2605)), 3, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0032 : BasePool := (.leaf ⟨((-5165, 5720, -6380), (5720,
    -3245, -7540), (-6380, -7540,
    -1595)), 3, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0033 : BasePool := (.node gPool8p20_pool20_part_0031
    gPool8p20_pool20_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0034 : BasePool := (.leaf ⟨((-6395, -6460, 4180), (-6460,
    1555, -7480), (4180,
    -7480, -5165)), 3, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0035 : BasePool := (.leaf ⟨((-5555, -7540, 3520), (-6740,
    1595, -7220), (4880,
    -6380, -5965)), 3, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0036 : BasePool := (.node gPool8p20_pool20_part_0034
    gPool8p20_pool20_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0037 : BasePool := (.node gPool8p20_pool20_part_0033
    gPool8p20_pool20_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0038 : BasePool := (.leaf ⟨((5435, -3620, 7580), (580,
    -8845,
    -4640), (8380, 2960, -4595)), 3, 0, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0039 : BasePool := (.leaf ⟨((9205, 1880, -3440), (-3880,
    3115,
    -8680), (-560, 9320, 3595)), 3, 0, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0040 : BasePool := (.node gPool8p20_pool20_part_0038
    gPool8p20_pool20_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0041 : BasePool := (.leaf ⟨((-2245, -9380, 2660), (-5180,
    -1165, -8480), (8260, -3280, -4595)), 3, 0, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0042 : BasePool := (.leaf ⟨((-7675, 5380, 3500), (700,
    6125,
    -7880), (-6380, -5800, -5075)), 3, 0, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0043 : BasePool := (.node gPool8p20_pool20_part_0041
    gPool8p20_pool20_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0044 : BasePool := (.node gPool8p20_pool20_part_0040
    gPool8p20_pool20_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0045 : BasePool := (.node gPool8p20_pool20_part_0037
    gPool8p20_pool20_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0046 : BasePool := (.leaf ⟨((-8075, 1880,
    -5600), (5800, 725, -8120), (-1120, -9800, -1675)), 3, 0, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0047 : BasePool := (.leaf ⟨((-395, -8680,
    -4960), (-8680, -2165, 4480), (-4960, 4480, -7445)), 4, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0048 : BasePool := (.node gPool8p20_pool20_part_0046
    gPool8p20_pool20_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0049 : BasePool := (.leaf ⟨((8435,
    5380, -80), (-2980, 4795, 8260), (4480, -6940, 5645)), 4, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0050 : BasePool := (.leaf ⟨((7795, -6160,
    -1180), (1760, 3955, -9020), (6020, 6820, 4165)), 4, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0051 : BasePool := (.node gPool8p20_pool20_part_0049
    gPool8p20_pool20_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0052 : BasePool := (.node gPool8p20_pool20_part_0048
    gPool8p20_pool20_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0053 : BasePool := (.leaf ⟨((-6355, 6040, -4820), (-4360,
    -7955, -4220), (-6380, -580, 7685)), 4, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0054 : BasePool := (.leaf ⟨((2765, -4820, 8320), (-8780,
    -4795, 140), (3920, -7340, -5555)), 4, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0055 : BasePool := (.node gPool8p20_pool20_part_0053
    gPool8p20_pool20_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0056 : BasePool := (.leaf ⟨((-2605, -9320, -2540),
    (-6280,
    -365, 7780), (-7340, 3620, -5755)), 4, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0057 : BasePool := (.leaf ⟨((8525, -620, 5200), (-1100,
    -9925, 620), (5120, -1100, -8525)), 4, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0058 : BasePool := (.node gPool8p20_pool20_part_0056
    gPool8p20_pool20_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0059 : BasePool := (.node gPool8p20_pool20_part_0055
    gPool8p20_pool20_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0060 : BasePool := (.node gPool8p20_pool20_part_0052
    gPool8p20_pool20_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0061 : BasePool := (.node gPool8p20_pool20_part_0045
    gPool8p20_pool20_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0062 : BasePool := (.node gPool8p20_pool20_part_0030
    gPool8p20_pool20_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0063 : BasePool := (.leaf ⟨((3115, 9320, 1880), (-8680,
    3595, -3440), (-3880,
    -560, 9205)), 4, 0, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0064 : BasePool := (.leaf ⟨((685, 8180, 5720), (-1420,
    5755,
    -8060), (-9880, -260,
    1555)), 4, 0, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0065 : BasePool := (.node gPool8p20_pool20_part_0063
    gPool8p20_pool20_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0066 : BasePool := (.leaf ⟨((-5075, 200, -8620), (-8120,
    -3475, 4700), (-2900,
    9380, 1925)), 4, 0, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0067 : BasePool := (.leaf ⟨((8845, -4540, -1120), (4060,
    8645, -2980), (2320, 2180,
    9485)), 4, 0, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0068 : BasePool := (.node gPool8p20_pool20_part_0066
    gPool8p20_pool20_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0069 : BasePool := (.node gPool8p20_pool20_part_0065
    gPool8p20_pool20_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0070 : BasePool := (.leaf ⟨((-5145, -3510, -7830), (7506,
    2583, -6090),
    (4158, -9006, 1305)), 0, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0071 : BasePool := (.leaf ⟨((5577, 7686, -3150), (8190,
    -4455, 3630), (1386,
    -4602, -8775)), 0, 1, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0072 : BasePool := (.node gPool8p20_pool20_part_0070
    gPool8p20_pool20_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0073 : BasePool := (.leaf ⟨((-1719, 2358, -9570), (-8658,
    4281, 2610),
    (4710, 8730, 1305)), 0, 1, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0074 : BasePool := (.leaf ⟨((5481, 2958, -7830), (-8358,
    1431, -5310), (-450,
    9450, 3255)), 0, 1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0075 : BasePool := (.node gPool8p20_pool20_part_0073
    gPool8p20_pool20_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0076 : BasePool := (.node gPool8p20_pool20_part_0072
    gPool8p20_pool20_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0077 : BasePool := (.node gPool8p20_pool20_part_0069
    gPool8p20_pool20_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0078 : BasePool := (.leaf ⟨((7641, -3762, 5250), (4662,
    8841,
    -450), (-4470, 2790, 8505)), 0, 1, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0079 : BasePool := (.leaf ⟨((-6489, 7290, -2202), (450,
    3255, 9450),
    (7602, 6030, -2439)), 0, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0080 : BasePool := (.node gPool8p20_pool20_part_0078
    gPool8p20_pool20_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0081 : BasePool := (.leaf ⟨((-7785, 1770, -6030), (5982,
    -855,
    -7974), (-1926, -9810, -393)), 0, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0082 : BasePool := (.leaf ⟨((-5463, 5250, -6534), (8166,
    1575,
    -5562), (-1890, -8370, -5145)), 0, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0083 : BasePool := (.node gPool8p20_pool20_part_0081
    gPool8p20_pool20_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0084 : BasePool := (.node gPool8p20_pool20_part_0080
    gPool8p20_pool20_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0085 : BasePool := (.leaf ⟨((-5481, -6090, 5742),
    (-7710, 6345, -630), (-3258, -4770, -8169)), 0, 2, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0086 : BasePool := (.leaf ⟨((6327, 6390, 4386),
    (4014, -7545, 5202), (6630, -1530, -7335)), 0, 2, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0087 : BasePool := (.node gPool8p20_pool20_part_0085
    gPool8p20_pool20_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0088 : BasePool := (.leaf ⟨((-9, -9870, 1638),
    (6090, -1305, -7830), (7938, 990, 6009)), 0, 2, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0089 : BasePool := (.leaf ⟨((5415, 6930, -4770), (3654,
    -7047, -6090), (-7578, 1554, -6345)), 0, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0090 : BasePool := (.node gPool8p20_pool20_part_0088
    gPool8p20_pool20_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0091 : BasePool := (.node gPool8p20_pool20_part_0087
    gPool8p20_pool20_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0092 : BasePool := (.node gPool8p20_pool20_part_0084
    gPool8p20_pool20_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0093 : BasePool := (.node gPool8p20_pool20_part_0077
    gPool8p20_pool20_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0094 : BasePool := (.leaf ⟨((-8841, -4662, -450), (3762,
    -7641, 5250), (-2790, 4470, 8505)), 0, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0095 : BasePool := (.leaf ⟨((7335, 1770, -6570), (6654,
    153,
    7470), (1422, -9846, -1065)), 0, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0096 : BasePool := (.node gPool8p20_pool20_part_0094
    gPool8p20_pool20_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0097 : BasePool := (.leaf ⟨((2871, 522, 9570), (8478,
    4521,
    -2790), (-4470, 8910, 855)), 0, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0098 : BasePool := (.leaf ⟨((8775,
    2850, -3870), (-4794, 4617, -7470), (-342, 8406, 5415)), 0, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0099 : BasePool := (.node gPool8p20_pool20_part_0097
    gPool8p20_pool20_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0100 : BasePool := (.node gPool8p20_pool20_part_0096
    gPool8p20_pool20_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0101 : BasePool := (.leaf ⟨((-9705, 90, -2430), (-2430,
    -729, 9678), (-90, 9978, 729)), 0, 5, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0102 : BasePool := (.leaf ⟨((5415,
    -1386, 8298), (-4770, 7623, 4386), (-6930, -6330, 3465)), 0, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0103 : BasePool := (.node gPool8p20_pool20_part_0101
    gPool8p20_pool20_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0104 : BasePool := (.leaf ⟨((5895, 2430, 7710), (7830,
    -4089, -4698), (2010, 8802, -4311)), 0, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0105 : BasePool := (.leaf ⟨((2605, 8620, 4360), (9580,
    -2885, -20), (1240, 4180, -9005)), 1, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0106 : BasePool := (.node gPool8p20_pool20_part_0104
    gPool8p20_pool20_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0107 : BasePool := (.node gPool8p20_pool20_part_0103
    gPool8p20_pool20_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0108 : BasePool := (.node gPool8p20_pool20_part_0100
    gPool8p20_pool20_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0109 : BasePool := (.leaf ⟨((-3205, -580, -9460), (-2020,
    -9715, 1280), (-9260, 2320, 2995)), 1, 0, 18,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0110 : BasePool := (.leaf ⟨((-9715, -2320, -580), (-2080,
    9395, -2740), (1180, -2540, -9605)), 1, 0, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0111 : BasePool := (.node gPool8p20_pool20_part_0109
    gPool8p20_pool20_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0112 : BasePool := (.leaf ⟨((-8845, 3620, -2960), (580,
    -5435, -8380), (-4640, -7580, 4595)), 2, 0,
    3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0113 : BasePool := (.leaf ⟨((755, 6800, 7300), (8800,
    2995,
    -3700), (-4700, 6700, -5755)), 2, 0, 19,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0114 : BasePool := (.node gPool8p20_pool20_part_0112
    gPool8p20_pool20_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0115 : BasePool := (.node gPool8p20_pool20_part_0111
    gPool8p20_pool20_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0116 : BasePool := (.leaf ⟨((9595, -2660, 980), (1540,
    7795,
    6080), (-2380, -5680, 7885)),
    2, 0, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0117 : BasePool := (.leaf ⟨((-7795, -6020, 1760), (1180,
    -4165, -9020), (6160, -6820, 3955)), 3,
    0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0118 : BasePool := (.node gPool8p20_pool20_part_0116
    gPool8p20_pool20_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0119 : BasePool := (.leaf ⟨((3245, 6520, 6860), (-280,
    7315,
    -6820), (-9460, 2020, 2555)), 3,
    0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0120 : BasePool := (.leaf ⟨((-7885, -6080, 980), (5680,
    -7795, -2660), (2380, -1540, 9595)), 3, 0, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0121 : BasePool := (.node gPool8p20_pool20_part_0119
    gPool8p20_pool20_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0122 : BasePool := (.node gPool8p20_pool20_part_0118
    gPool8p20_pool20_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0123 : BasePool := (.node gPool8p20_pool20_part_0115
    gPool8p20_pool20_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0124 : BasePool := (.node gPool8p20_pool20_part_0108
    gPool8p20_pool20_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0125 : BasePool := (.node gPool8p20_pool20_part_0093
    gPool8p20_pool20_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0126 : BasePool := (.node gPool8p20_pool20_part_0062
    gPool8p20_pool20_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0127 : BasePool := (.leaf ⟨((9275, 3700, 620), (-2380,
    4525,
    8600), (2900, -8120, 5075)), 3, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0128 : BasePool := (.leaf ⟨((-1915, -20, -9820), (-3380,
    9395, 640),
    (9220, 3440, -1805)), 3, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0129 : BasePool := (.node gPool8p20_pool20_part_0127
    gPool8p20_pool20_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0130 : BasePool := (.leaf ⟨((3725, 8380, -4000), (7900,
    -5125,
    -3380), (-4880, -1900, -8525)), 3, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0131 : BasePool := (.leaf ⟨((4795, -2980, 8260), (5380,
    8435,
    -80), (-6940, 4480, 5645)), 3, 0, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0132 : BasePool := (.node gPool8p20_pool20_part_0130
    gPool8p20_pool20_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0133 : BasePool := (.node gPool8p20_pool20_part_0129
    gPool8p20_pool20_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0134 : BasePool := (.leaf ⟨((725, 9880, 1400), (5800,
    725, -8120), (-8120, 1400, -5675)), 3, 0, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0135 : BasePool := (.leaf ⟨((4045, 8240, 3980), (-6560,
    5645,
    -5020), (-6380, -580, 7685)), 4, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0136 : BasePool := (.node gPool8p20_pool20_part_0134
    gPool8p20_pool20_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0137 : BasePool := (.leaf ⟨((6085, 5180, 6020), (-6020,
    7955,
    -760), (-5180, -3160, 7955)), 4, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0138 : BasePool := (.leaf ⟨((-7977, 4914, 3510), (-3510,
    -8505, 3930),
    (4914, 1902, 8505)), 0, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0139 : BasePool := (.node gPool8p20_pool20_part_0137
    gPool8p20_pool20_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0140 : BasePool := (.node gPool8p20_pool20_part_0136
    gPool8p20_pool20_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0141 : BasePool := (.node gPool8p20_pool20_part_0133
    gPool8p20_pool20_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0142 : BasePool := (.leaf ⟨((-5193, -7974, 3090),
    (-3870, 5415, 7470), (-7626, 2682, -5895)), 0, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0143 : BasePool := (.leaf ⟨((-855, -2790, -9570),
    (6786, 6873, -2610), (7302, -6714, 1305)), 0, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0144 : BasePool := (.node gPool8p20_pool20_part_0142
    gPool8p20_pool20_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0145 : BasePool := (.leaf ⟨((-7335, -5130,
    4470), (4194, 1767, 8910), (-5358, 8406, 855)), 0, 1, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0146 : BasePool := (.leaf ⟨((5415, 7470, -3870),
    (8406, -4617, 2850), (342, -4794, -8775)), 0, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0147 : BasePool := (.node gPool8p20_pool20_part_0145
    gPool8p20_pool20_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0148 : BasePool := (.node gPool8p20_pool20_part_0144
    gPool8p20_pool20_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0149 : BasePool := (.leaf ⟨((7335,
    6630, -1530), (4386, -6327, -6390), (-5202, 4014, -7545)), 0, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0150 : BasePool := (.leaf ⟨((6201,
    2418, 7470), (-582, -9351, 3510), (7830, -2610, -5655)), 0, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0151 : BasePool := (.node gPool8p20_pool20_part_0149
    gPool8p20_pool20_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0152 : BasePool := (.leaf ⟨((8361, -5202, 1770), (-4698,
    -8439, -2610), (2850, 1350, -9495)), 0, 1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0153 : BasePool := (.leaf ⟨((4311, 8898, 1530), (7302,
    -2439, -6390), (-5310, 3870, -7545)), 0, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0154 : BasePool := (.node gPool8p20_pool20_part_0152
    gPool8p20_pool20_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0155 : BasePool := (.node gPool8p20_pool20_part_0151
    gPool8p20_pool20_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0156 : BasePool := (.node gPool8p20_pool20_part_0148
    gPool8p20_pool20_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0157 : BasePool := (.node gPool8p20_pool20_part_0141
    gPool8p20_pool20_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0158 : BasePool := (.leaf ⟨((-1959, -9162, -3510), (162,
    -3609, 9330), (-9810, 1770, 855)),
    0, 1, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0159 : BasePool := (.leaf ⟨((-6873, 6786, -2610), (-2790,
    855, 9570), (6714, 7302, 1305)), 0, 1,
    20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0160 : BasePool := (.node gPool8p20_pool20_part_0158
    gPool8p20_pool20_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0161 : BasePool := (.leaf ⟨((7929, -378, 6090), (-5922,
    1929, 7830), (-1470, -9810, 1305)), 0, 1,
    21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0162 : BasePool := (.leaf ⟨((-9225, 150, 3870), (3714,
    3177,
    8730), (-1098, 9486, -2985)), 0, 1, 21,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0163 : BasePool := (.node gPool8p20_pool20_part_0161
    gPool8p20_pool20_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0164 : BasePool := (.node gPool8p20_pool20_part_0160
    gPool8p20_pool20_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0165 : BasePool := (.leaf ⟨((-5895, -2010, -7830), (-174,
    -9657, 2610), (-8082, 1674, 5655)),
    0, 1, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0166 : BasePool := (.leaf ⟨((3255, 1890, 9270), (-1494,
    9783, -1470), (-9342, -906, 3465)), 0, 1,
    23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0167 : BasePool := (.node gPool8p20_pool20_part_0165
    gPool8p20_pool20_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0168 : BasePool := (.leaf ⟨((7785, -6030, -1770), (-6282,
    -7545, -1926), (-174, 2610, -9657)),
    0, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0169 : BasePool := (.leaf ⟨((6615, 3630, 6570), (42,
    -8775,
    4806), (7506, -3150, -5817)), 0, 2, 2,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0170 : BasePool := (.node gPool8p20_pool20_part_0168
    gPool8p20_pool20_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0171 : BasePool := (.node gPool8p20_pool20_part_0167
    gPool8p20_pool20_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0172 : BasePool := (.node gPool8p20_pool20_part_0164
    gPool8p20_pool20_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0173 : BasePool := (.leaf ⟨((-9801, -2010, -18), (930,
    -4455, -8910), (1782, -8730,
    4551)), 0, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0174 : BasePool := (.leaf ⟨((8439, -2610, -4698), (-5130,
    -1305, -8490), (1602, 9570,
    -2439)), 0, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0175 : BasePool := (.node gPool8p20_pool20_part_0173
    gPool8p20_pool20_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0176 : BasePool := (.leaf ⟨((4599, 8370, 2982), (-8550,
    3255, 4050), (2418, -4410,
    8649)), 0, 2, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0177 : BasePool := (.leaf ⟨((-7143, -2790, 6426), (-1026,
    9495, 2982), (-6930, 1470,
    -7065)), 0, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0178 : BasePool := (.node gPool8p20_pool20_part_0176
    gPool8p20_pool20_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0179 : BasePool := (.node gPool8p20_pool20_part_0175
    gPool8p20_pool20_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0180 : BasePool := (.leaf ⟨((2439, -150, 9702), (-3090,
    -9495, 630),
    (9198, -3150, -2361)), 0, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0181 : BasePool := (.leaf ⟨((5817, -3150, 7506), (-4806,
    -8775, 42), (6570,
    -3630, -6615)), 0, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0182 : BasePool := (.node gPool8p20_pool20_part_0180
    gPool8p20_pool20_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0183 : BasePool := (.leaf ⟨((8841, 2790, -3762), (-450,
    8505, 5250), (4662,
    -4470, 7641)), 0, 2, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0184 : BasePool := (.leaf ⟨((-3225, 630, -9450), (-7182,
    6345, 2874), (6174, 7710,
    -1593)), 0, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0185 : BasePool := (.node gPool8p20_pool20_part_0183
    gPool8p20_pool20_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0186 : BasePool := (.node gPool8p20_pool20_part_0182
    gPool8p20_pool20_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0187 : BasePool := (.node gPool8p20_pool20_part_0179
    gPool8p20_pool20_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0188 : BasePool := (.node gPool8p20_pool20_part_0172
    gPool8p20_pool20_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0189 : BasePool := (.node gPool8p20_pool20_part_0157
    gPool8p20_pool20_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0190 : BasePool := (.leaf ⟨((-7335, -1770, 6570),
    (-498, -9495, -3114), (6786, -2610, 6873)), 0, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0191 : BasePool := (.leaf ⟨((9495, 1470, -2790),
    (-2982, 7065, -6426), (1026, 6930, 7143)), 0, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0192 : BasePool := (.node gPool8p20_pool20_part_0190
    gPool8p20_pool20_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0193 : BasePool := (.leaf ⟨((-7065, -6930,
    -1470), (4662, -2985, -8334), (5334, -6570, 5337)), 0, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0194 : BasePool := (.leaf ⟨((-6345, -630,
    -7710), (-7182, -3225, 6174), (-2874, 9450, 1593)), 0, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0195 : BasePool := (.node gPool8p20_pool20_part_0193
    gPool8p20_pool20_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0196 : BasePool := (.node gPool8p20_pool20_part_0192
    gPool8p20_pool20_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0197 : BasePool := (.leaf ⟨((-9975, -630, 450), (18,
    5625,
    8274), (-774, 8250, -5607)), 0, 2, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0198 : BasePool := (.leaf ⟨((4617,
    2850, 8406), (4794, -8775, 342), (7470, 3870, -5415)), 0, 2, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0199 : BasePool := (.node gPool8p20_pool20_part_0197
    gPool8p20_pool20_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0200 : BasePool := (.leaf ⟨((6615,
    -6030, 4470), (-3078, 3255, 8946), (-6846, -7290, 297)), 0, 2, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0201 : BasePool := (.leaf ⟨((-7929,
    -1470, 5922), (6090, -1305, 7830), (-378, 9810, 1929)), 0, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0202 : BasePool := (.node gPool8p20_pool20_part_0200
    gPool8p20_pool20_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0203 : BasePool := (.node gPool8p20_pool20_part_0199
    gPool8p20_pool20_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0204 : BasePool := (.node gPool8p20_pool20_part_0196
    gPool8p20_pool20_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0205 : BasePool := (.leaf ⟨((3879, 3630, 8478), (8250,
    2745,
    -4950), (-4122, 8910, -1929)), 0, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0206 : BasePool := (.leaf ⟨((-279, 7830, 6222), (-3870,
    5655, -7290), (-9222, -2610, 2871)), 0, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0207 : BasePool := (.node gPool8p20_pool20_part_0205
    gPool8p20_pool20_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0208 : BasePool := (.leaf ⟨((-585, -1530, -9870), (1998,
    -9705, 1386), (-9786, -1890, 873)), 0, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0209 : BasePool := (.leaf ⟨((-2313, -9450, 2334), (5166,
    -3225, -7938), (8250, -630, 5625)), 0, 3, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0210 : BasePool := (.node gPool8p20_pool20_part_0208
    gPool8p20_pool20_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0211 : BasePool := (.node gPool8p20_pool20_part_0207
    gPool8p20_pool20_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0212 : BasePool := (.leaf ⟨((-7305, 1890, -6570), (3654,
    -7047, -6090), (-5778, -6846, 4455)), 0,
    4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0213 : BasePool := (.leaf ⟨((-4455, -8910, 930), (4374,
    -1257, 8910), (-7818, 4374, 4455)), 0, 4, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0214 : BasePool := (.node gPool8p20_pool20_part_0212
    gPool8p20_pool20_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0215 : BasePool := (.leaf ⟨((-1305, -4710, -8730), (174,
    8793, -4770), (9918, -774, -1065)), 0, 4,
    7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0216 : BasePool := (.leaf ⟨((9369, -42, -3510), (-2958,
    -5481, -7830), (-1890, 8370, -5145)), 0, 4, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0217 : BasePool := (.node gPool8p20_pool20_part_0215
    gPool8p20_pool20_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0218 : BasePool := (.node gPool8p20_pool20_part_0214
    gPool8p20_pool20_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0219 : BasePool := (.node gPool8p20_pool20_part_0211
    gPool8p20_pool20_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0220 : BasePool := (.node gPool8p20_pool20_part_0204
    gPool8p20_pool20_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0221 : BasePool := (.leaf ⟨((-5481, -5742, -6090),
    (-3258,
    8169, -4770),
    (7710, -630, -6345)), 0, 4, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0222 : BasePool := (.leaf ⟨((9657, 174, 2610), (2010,
    5895,
    -7830), (-1674,
    8082, 5655)), 0, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0223 : BasePool := (.node gPool8p20_pool20_part_0221
    gPool8p20_pool20_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0224 : BasePool := (.leaf ⟨((7641, -6138, 2010), (-2862,
    -6009, -7470),
    (5790, 5130, -6345)), 0, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0225 : BasePool := (.leaf ⟨((2295, 5790, 7830), (-9654,
    297,
    2610), (1278,
    -8154, 5655)), 0, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0226 : BasePool := (.node gPool8p20_pool20_part_0224
    gPool8p20_pool20_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0227 : BasePool := (.node gPool8p20_pool20_part_0223
    gPool8p20_pool20_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0228 : BasePool := (.leaf ⟨((-3879, 4122, -8250), (8478,
    -1929,
    -4950), (-3630, -8910, -2745)), 0, 4, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0229 : BasePool := (.leaf ⟨((-5193, -7626, 3870), (3090,
    -5895,
    -7470), (7974, -2682, 5415)), 0, 4, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0230 : BasePool := (.node gPool8p20_pool20_part_0228
    gPool8p20_pool20_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0231 : BasePool := (.leaf ⟨((9351, -2418, -2610), (-582,
    6201, -7830), (3510, 7470, 5655)), 0, 4, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0232 : BasePool := (.leaf ⟨((6345, 2874, 7182), (-7710,
    1593,
    6174), (630, -9450, 3225)), 0, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0233 : BasePool := (.node gPool8p20_pool20_part_0231
    gPool8p20_pool20_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0234 : BasePool := (.node gPool8p20_pool20_part_0230
    gPool8p20_pool20_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0235 : BasePool := (.node gPool8p20_pool20_part_0227
    gPool8p20_pool20_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0236 : BasePool := (.leaf ⟨((7575, 6318, 1674),
    (-5130, 7335, -4470), (-4050, 2526, 8793)), 0, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0237 : BasePool := (.leaf ⟨((-5655, 3870, -7290),
    (-7830, 279, 6222), (2610, 9222, 2871)), 0, 5, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0238 : BasePool := (.node gPool8p20_pool20_part_0236
    gPool8p20_pool20_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0239 : BasePool := (.leaf ⟨((-9705, 1998, -1386),
    (-1530, -585, 9870), (1890, 9786, 873)), 0, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0240 : BasePool := (.leaf ⟨((5655, -3510, 7470), (2610,
    9351, 2418), (-7830, 582, 6201)), 0, 5, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0241 : BasePool := (.node gPool8p20_pool20_part_0239
    gPool8p20_pool20_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0242 : BasePool := (.node gPool8p20_pool20_part_0238
    gPool8p20_pool20_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0243 : BasePool := (.leaf ⟨((1305, 4710, 8730),
    (-9570, -1719, 2358), (2610, -8658, 4281)), 0, 5, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0244 : BasePool := (.leaf ⟨((-9705, 1890, -1530),
    (1530, 9639, 2202), (1890, 1902, -9639)), 0, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0245 : BasePool := (.node gPool8p20_pool20_part_0243
    gPool8p20_pool20_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0246 : BasePool := (.leaf ⟨((3465, -906, 9342),
    (1470, -9783, -1494), (9270, 1890, -3255)), 0, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0247 : BasePool := (.leaf ⟨((-9225, -2094, 3258),
    (150, 8217, 5706), (-3870, 5310, -7545)), 0, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0248 : BasePool := (.node gPool8p20_pool20_part_0246
    gPool8p20_pool20_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0249 : BasePool := (.node gPool8p20_pool20_part_0245
    gPool8p20_pool20_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0250 : BasePool := (.node gPool8p20_pool20_part_0242
    gPool8p20_pool20_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0251 : BasePool := (.node gPool8p20_pool20_part_0235
    gPool8p20_pool20_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0252 : BasePool := (.node gPool8p20_pool20_part_0220
    gPool8p20_pool20_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0253 : BasePool := (.node gPool8p20_pool20_part_0189
    gPool8p20_pool20_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0254 : BasePool := (.node gPool8p20_pool20_part_0126
    gPool8p20_pool20_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0255 : BasePool := (.leaf ⟨((-5655, -7830, 2610), (-3870,
    -279, -9222), (7290, -6222,
    -2871)), 0, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0256 : BasePool := (.leaf ⟨((-1065, 774, -9918), (-4770,
    -8793, -174), (-8730, 4710,
    1305)), 0, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0257 : BasePool := (.node gPool8p20_pool20_part_0255
    gPool8p20_pool20_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0258 : BasePool := (.leaf ⟨((-9705, 594, -2358), (90,
    9783,
    2094), (2430, 2010,
    -9495)), 0, 5, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0259 : BasePool := (.leaf ⟨((-7305, -1890, -6570),
    (-6570,
    4599, 5982), (1890, 8682,
    -4599)), 0, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0260 : BasePool := (.node gPool8p20_pool20_part_0258
    gPool8p20_pool20_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0261 : BasePool := (.node gPool8p20_pool20_part_0257
    gPool8p20_pool20_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0262 : BasePool := (.leaf ⟨((-5655, -8082, 1674), (-7830,
    5895, 2010),
    (-2610, -174, -9657)), 0, 5, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0263 : BasePool := (.leaf ⟨((5625, 7938, 2334), (-630,
    3225,
    -9450),
    (-8250, 5166, 2313)), 0, 5, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0264 : BasePool := (.node gPool8p20_pool20_part_0262
    gPool8p20_pool20_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0265 : BasePool := (.leaf ⟨((8505, 1902, -4914), (-3930,
    8505,
    -3510), (3510, 4914, 7977)), 0, 5, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0266 : BasePool := (.leaf ⟨((-5655, -4698, 6786), (7470,
    585, 6630),
    (-3510, 8814, 3177)), 0, 5, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0267 : BasePool := (.node gPool8p20_pool20_part_0265
    gPool8p20_pool20_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0268 : BasePool := (.node gPool8p20_pool20_part_0264
    gPool8p20_pool20_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0269 : BasePool := (.node gPool8p20_pool20_part_0261
    gPool8p20_pool20_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0270 : BasePool := (.leaf ⟨((2295, -1278, 9654),
    (-7830, 5655, 2610), (-5790, -8154, 297)), 0, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0271 : BasePool := (.leaf ⟨((-7335, 2526, -6318),
    (-4470, -8793, 1674), (-5130, 4050, 7575)), 0, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0272 : BasePool := (.node gPool8p20_pool20_part_0270
    gPool8p20_pool20_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0273 : BasePool := (.leaf ⟨((-9495, -1770,
    2610), (-2850, 8361, -4698), (-1350, -5202, -8439)), 0, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0274 : BasePool := (.leaf ⟨((-9495, 2610,
    1770), (1350, 8439, -5202), (-2850, -4698, -8361)), 0, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0275 : BasePool := (.node gPool8p20_pool20_part_0273
    gPool8p20_pool20_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0276 : BasePool := (.node gPool8p20_pool20_part_0272
    gPool8p20_pool20_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0277 : BasePool := (.leaf ⟨((7065, 5334, -4662), (-1470,
    -5337, -8334), (-6930, 6570, -2985)), 0, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0278 : BasePool := (.leaf ⟨((-9705, 2358, -594), (2430,
    9495, -2010), (90, -2094, -9783)), 0, 6, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0279 : BasePool := (.node gPool8p20_pool20_part_0277
    gPool8p20_pool20_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0280 : BasePool := (.leaf ⟨((-9705, -1530, 1890), (-1890,
    9639, -1902), (-1530, -2202, -9639)), 0, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0281 : BasePool := (.leaf ⟨((3465, 9342, -906), (-9270,
    3255, -1890), (-1470, 1494, 9783)), 0, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0282 : BasePool := (.node gPool8p20_pool20_part_0280
    gPool8p20_pool20_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0283 : BasePool := (.node gPool8p20_pool20_part_0279
    gPool8p20_pool20_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0284 : BasePool := (.node gPool8p20_pool20_part_0276
    gPool8p20_pool20_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0285 : BasePool := (.node gPool8p20_pool20_part_0269
    gPool8p20_pool20_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0286 : BasePool := (.leaf ⟨((-7785, 2202, -5886), (3630,
    9225, -1350), (5130, -3186,
    -7977)), 0, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0287 : BasePool := (.leaf ⟨((7785, -6282, -174), (-6030,
    -7545, 2610), (-1770, -1926,
    -9657)), 0, 6, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0288 : BasePool := (.node gPool8p20_pool20_part_0286
    gPool8p20_pool20_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0289 : BasePool := (.leaf ⟨((3255, 7290, 6030), (450,
    -6489,
    7602), (9450, -2202,
    -2439)), 0, 6, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0290 : BasePool := (.leaf ⟨((7575, -6318, 1674), (5130,
    7335, 4470), (-4050, -2526,
    8793)), 0, 6, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0291 : BasePool := (.node gPool8p20_pool20_part_0289
    gPool8p20_pool20_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0292 : BasePool := (.node gPool8p20_pool20_part_0288
    gPool8p20_pool20_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0293 : BasePool := (.leaf ⟨((4455, 8730, 2010), (8910,
    -4551, 18), (930,
    1782, -9801)), 0, 6, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0294 : BasePool := (.leaf ⟨((9495, 1026, 2982), (2790,
    -7143, -6426), (1470, 6930,
    -7065)), 0, 6, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0295 : BasePool := (.node gPool8p20_pool20_part_0293
    gPool8p20_pool20_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0296 : BasePool := (.leaf ⟨((5655, 3510, 7470), (-2610,
    9351, -2418), (-7830,
    -582, 6201)), 0, 6, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0297 : BasePool := (.leaf ⟨((3115, 3880, 8680), (-1880,
    9205, -3440), (-9320, -560,
    3595)), 1, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0298 : BasePool := (.node gPool8p20_pool20_part_0296
    gPool8p20_pool20_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0299 : BasePool := (.node gPool8p20_pool20_part_0295
    gPool8p20_pool20_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0300 : BasePool := (.node gPool8p20_pool20_part_0292
    gPool8p20_pool20_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0301 : BasePool := (.leaf ⟨((-4595, -8480, 2660), (-3280,
    -1165,
    -9380), (8260, -5180, -2245)), 2, 0, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0302 : BasePool := (.leaf ⟨((-2675, -8000, -5380),
    (-7120,
    -2125,
    6700), (-6500, 5620, -5125)), 2, 0, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0303 : BasePool := (.node gPool8p20_pool20_part_0301
    gPool8p20_pool20_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0304 : BasePool := (.leaf ⟨((2245, 3500, 9100), (-3500,
    9005, -2600), (-9100, -2600, 3245)), 3, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0305 : BasePool := (.leaf ⟨((-6327, 4014, -6630), (6390,
    7545, -1530), (4386, -5202, -7335)), 0, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0306 : BasePool := (.node gPool8p20_pool20_part_0304
    gPool8p20_pool20_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0307 : BasePool := (.node gPool8p20_pool20_part_0303
    gPool8p20_pool20_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0308 : BasePool := (.leaf ⟨((-5481, 42, -8370),
    (2958, 9369, -1890), (7830, -3510, -5145)), 0, 1, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0309 : BasePool := (.leaf ⟨((5481, 2958, 7830), (-8358,
    1431, 5310), (450, -9450, 3255)), 0, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0310 : BasePool := (.node gPool8p20_pool20_part_0308
    gPool8p20_pool20_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0311 : BasePool := (.leaf ⟨((-6345, -2010, -7470), (6546,
    3753, -6570), (4122, -9054, -1065)), 0, 1, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0312 : BasePool := (.leaf ⟨((5895, 4710, 6570), (6306,
    -7767,
    -90), (5058, 4194, -7545)), 0, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0313 : BasePool := (.node gPool8p20_pool20_part_0311
    gPool8p20_pool20_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0314 : BasePool := (.node gPool8p20_pool20_part_0310
    gPool8p20_pool20_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0315 : BasePool := (.node gPool8p20_pool20_part_0307
    gPool8p20_pool20_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0316 : BasePool := (.node gPool8p20_pool20_part_0300
    gPool8p20_pool20_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0317 : BasePool := (.node gPool8p20_pool20_part_0285
    gPool8p20_pool20_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0318 : BasePool := (.leaf ⟨((5655, -2610, 7830), (-8154,
    -297, 5790), (-1278, -9654, -2295)), 0, 1, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0319 : BasePool := (.leaf ⟨((6087, 5166, 6030), (2790,
    -8505, 4470), (7434, -1038, -6615)), 0, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0320 : BasePool := (.node gPool8p20_pool20_part_0318
    gPool8p20_pool20_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0321 : BasePool := (.leaf ⟨((-5193, 1026, -8490), (8550,
    825, -5130), (174, -9918, -1305)), 0, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0322 : BasePool := (.leaf ⟨((-9783, -1494, 1470), (1890,
    -3255, 9270), (-906, 9342, 3465)), 0, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0323 : BasePool := (.node gPool8p20_pool20_part_0321
    gPool8p20_pool20_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0324 : BasePool := (.node gPool8p20_pool20_part_0320
    gPool8p20_pool20_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0325 : BasePool := (.leaf ⟨((-9, 1638, 9870), (7938,
    6009,
    -990), (-6090, 7830, -1305)), 0, 1, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0326 : BasePool := (.leaf ⟨((9657, -1674, -2010), (-2610,
    -5655, -7830), (174, 8082, -5895)), 0, 1, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0327 : BasePool := (.node gPool8p20_pool20_part_0325
    gPool8p20_pool20_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0328 : BasePool := (.leaf ⟨((3177, 6786, 6630), (3510,
    5655,
    -7470), (-8814, 4698, -585)), 0, 1, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0329 : BasePool := (.leaf ⟨((9975, 630, 450), (738,
    -9495,
    -3066), (234, 3090, -9513)), 0, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0330 : BasePool := (.node gPool8p20_pool20_part_0328
    gPool8p20_pool20_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0331 : BasePool := (.node gPool8p20_pool20_part_0327
    gPool8p20_pool20_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0332 : BasePool := (.node gPool8p20_pool20_part_0324
    gPool8p20_pool20_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0333 : BasePool := (.leaf ⟨((-7575, 5130, 4050), (-162,
    -6345, 7734), (6534, 5790, 4887)), 0, 2, 7,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0334 : BasePool := (.leaf ⟨((9495, -1470, -2790), (2982,
    7065, 6426), (1026, -6930, 7143)), 0, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0335 : BasePool := (.node gPool8p20_pool20_part_0333
    gPool8p20_pool20_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0336 : BasePool := (.leaf ⟨((8169, 2790, -5058), (-3150,
    9495, 150), (4842, 1470, 8631)), 0, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0337 : BasePool := (.leaf ⟨((5625, 6630, -4950), (6222,
    -7335, -2754), (-5454, -1530, -8247)), 0, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0338 : BasePool := (.node gPool8p20_pool20_part_0336
    gPool8p20_pool20_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0339 : BasePool := (.node gPool8p20_pool20_part_0335
    gPool8p20_pool20_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0340 : BasePool := (.leaf ⟨((9657, 2610, -174), (-1926,
    7545, 6282), (1770, -6030, 7785)), 0, 2,
    13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0341 : BasePool := (.leaf ⟨((4311, 7710, 4698), (2010,
    -5895, 7830), (8802, -2430, -4089)), 0, 2, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0342 : BasePool := (.node gPool8p20_pool20_part_0340
    gPool8p20_pool20_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0343 : BasePool := (.leaf ⟨((1929, 8910, 4122), (4950,
    2745,
    -8250), (-8478, 3630, -3879)), 0, 2, 17,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0344 : BasePool := (.leaf ⟨((5751, 2430, 7818), (6390,
    -7305, -2430), (5118, 6390, -5751)), 0, 2, 18,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0345 : BasePool := (.node gPool8p20_pool20_part_0343
    gPool8p20_pool20_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0346 : BasePool := (.node gPool8p20_pool20_part_0342
    gPool8p20_pool20_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0347 : BasePool := (.node gPool8p20_pool20_part_0339
    gPool8p20_pool20_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0348 : BasePool := (.node gPool8p20_pool20_part_0332
    gPool8p20_pool20_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0349 : BasePool := (.leaf ⟨((-9783, -1470, -1494), (906,
    3465, -9342),
    (1890, -9270, -3255)), 0, 2, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0350 : BasePool := (.leaf ⟨((-5415, -6930, 4770), (8298,
    -3465, 4386),
    (-1386, 6330, 7623)), 0, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0351 : BasePool := (.node gPool8p20_pool20_part_0349
    gPool8p20_pool20_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0352 : BasePool := (.leaf ⟨((1593, -7710, -6174), (2874,
    6345,
    -7182), (9450, -630, 3225)), 0, 3, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0353 : BasePool := (.leaf ⟨((-5751, 5250, -6282), (3930,
    8505, 3510),
    (7182, -450, -6951)), 0, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0354 : BasePool := (.node gPool8p20_pool20_part_0352
    gPool8p20_pool20_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0355 : BasePool := (.node gPool8p20_pool20_part_0351
    gPool8p20_pool20_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0356 : BasePool := (.leaf ⟨((6873, 6570, -3114), (6786,
    -7335, -498), (-2610, -1770, -9495)), 0, 3, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0357 : BasePool := (.leaf ⟨((585, -7470, -6630), (4698,
    -5655, 6786), (-8814, -3510, 3177)), 0, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0358 : BasePool := (.node gPool8p20_pool20_part_0356
    gPool8p20_pool20_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0359 : BasePool := (.leaf ⟨((-8217, 5310, -2094),
    (-5706, -7545, 3258), (150, 3870, 9225)), 0, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0360 : BasePool := (.leaf ⟨((-9225, 3870, -150), (-1098,
    -2985, -9486), (-3714, -8730, 3177)), 0, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0361 : BasePool := (.node gPool8p20_pool20_part_0359
    gPool8p20_pool20_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0362 : BasePool := (.node gPool8p20_pool20_part_0358
    gPool8p20_pool20_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0363 : BasePool := (.node gPool8p20_pool20_part_0355
    gPool8p20_pool20_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0364 : BasePool := (.leaf ⟨((-5751,
    -3930, -7182), (-5250, 8505, -450), (6282, 3510, -6951)), 0, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0365 : BasePool := (.leaf ⟨((2439, 9450,
    -2202), (-6030, 3255, 7290), (7602, -450, 6489)), 0, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0366 : BasePool := (.node gPool8p20_pool20_part_0364
    gPool8p20_pool20_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0367 : BasePool := (.leaf ⟨((6009, 7830,
    1638), (990, 1305, -9870), (-7938, 6090, 9)), 0, 3, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0368 : BasePool := (.leaf ⟨((-3321, -9330, -1422),
    (8490, -2295, -4770), (4122, -2790, 8679)), 0, 3, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0369 : BasePool := (.node gPool8p20_pool20_part_0367
    gPool8p20_pool20_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0370 : BasePool := (.node gPool8p20_pool20_part_0366
    gPool8p20_pool20_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0371 : BasePool := (.leaf ⟨((297,
    5790, 8154), (9654, -2295, 1278), (2610, 7830, -5655)), 0, 3, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0372 : BasePool := (.leaf ⟨((-3609, -9138,
    -1890), (3738, 441, -9270), (8550, -4050, 3255)), 0, 4, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0373 : BasePool := (.node gPool8p20_pool20_part_0371
    gPool8p20_pool20_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0374 : BasePool := (.leaf ⟨((-6873,
    -6786, -2610), (2790, 855, -9570), (6714, -7302, 1305)), 0, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0375 : BasePool := (.leaf ⟨((-9225, 150,
    -3870), (-2094, 8217, 5310), (3258, 5706, -7545)), 0, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0376 : BasePool := (.node gPool8p20_pool20_part_0374
    gPool8p20_pool20_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0377 : BasePool := (.node gPool8p20_pool20_part_0373
    gPool8p20_pool20_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0378 : BasePool := (.node gPool8p20_pool20_part_0370
    gPool8p20_pool20_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0379 : BasePool := (.node gPool8p20_pool20_part_0363
    gPool8p20_pool20_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0380 : BasePool := (.node gPool8p20_pool20_part_0348
    gPool8p20_pool20_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0381 : BasePool := (.node gPool8p20_pool20_part_0317
    gPool8p20_pool20_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0382 : BasePool := (.leaf ⟨((9801, 1782, -930), (18,
    4551,
    8910), (2010, -8730, 4455)), 0,
    4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0383 : BasePool := (.leaf ⟨((-5481, -5742, 6090), (-3258,
    8169, 4770), (-7710, 630, -6345)), 0, 4,
    12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0384 : BasePool := (.node gPool8p20_pool20_part_0382
    gPool8p20_pool20_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0385 : BasePool := (.leaf ⟨((8217, -5706, -150), (-5310,
    -7545, -3870), (2094, 3258, -9225)), 0,
    4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0386 : BasePool := (.leaf ⟨((9639, -1902, -1890), (-2202,
    -9639, -1530), (-1530, 1890, -9705)), 0, 4,
    18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0387 : BasePool := (.node gPool8p20_pool20_part_0385
    gPool8p20_pool20_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0388 : BasePool := (.node gPool8p20_pool20_part_0384
    gPool8p20_pool20_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0389 : BasePool := (.leaf ⟨((-7785, 3630, -5130), (5034,
    -1287, -8550), (-3762, -9234,
    -825)), 0, 4, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0390 : BasePool := (.leaf ⟨((-6327, -4014, -6630),
    (-6390,
    7545, 1530), (4386, 5202,
    -7335)), 0, 4, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0391 : BasePool := (.node gPool8p20_pool20_part_0389
    gPool8p20_pool20_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0392 : BasePool := (.leaf ⟨((-7143, -6426, 2790), (6930,
    -7065, 1470), (1026,
    2982, 9495)), 0, 4, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0393 : BasePool := (.leaf ⟨((-5481, -42, -8370), (-2958,
    9369, 1890), (7830, 3510,
    -5145)), 0, 4, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0394 : BasePool := (.node gPool8p20_pool20_part_0392
    gPool8p20_pool20_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0395 : BasePool := (.node gPool8p20_pool20_part_0391
    gPool8p20_pool20_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0396 : BasePool := (.node gPool8p20_pool20_part_0388
    gPool8p20_pool20_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0397 : BasePool := (.leaf ⟨((5415, 6930, 4770), (3654,
    -7047,
    6090), (7578, -1554, -6345)), 0, 4, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0398 : BasePool := (.leaf ⟨((3255, 6030, 7290), (-9450,
    2439, 2202),
    (-450, -7602, 6489)), 0, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0399 : BasePool := (.node gPool8p20_pool20_part_0397
    gPool8p20_pool20_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0400 : BasePool := (.leaf ⟨((-2745, -990, -9570), (4950,
    -8679, -522),
    (-8250, -4878, 2871)), 0, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0401 : BasePool := (.leaf ⟨((3465, -1746, 9222), (-9270,
    903, 3654), (-1470,
    -9810, -1305)), 0, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0402 : BasePool := (.node gPool8p20_pool20_part_0400
    gPool8p20_pool20_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0403 : BasePool := (.node gPool8p20_pool20_part_0399
    gPool8p20_pool20_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0404 : BasePool := (.leaf ⟨((9495, 2094, -2358), (2010,
    -9783,
    -594), (-2430, 90, -9705)), 0, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0405 : BasePool := (.leaf ⟨((-1305, 7830, 6090), (9810,
    1929, -378),
    (-1470, 5922, -7929)), 0, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0406 : BasePool := (.node gPool8p20_pool20_part_0404
    gPool8p20_pool20_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0407 : BasePool := (.leaf ⟨((5895, 6306, 5058), (4710,
    -7767, 4194),
    (6570, -90, -7545)), 0, 5, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0408 : BasePool := (.leaf ⟨((-7545, 4014, 5202), (6390,
    6327, 4386), (-1530,
    6630, -7335)), 0, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0409 : BasePool := (.node gPool8p20_pool20_part_0407
    gPool8p20_pool20_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0410 : BasePool := (.node gPool8p20_pool20_part_0406
    gPool8p20_pool20_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0411 : BasePool := (.node gPool8p20_pool20_part_0403
    gPool8p20_pool20_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0412 : BasePool := (.node gPool8p20_pool20_part_0396
    gPool8p20_pool20_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0413 : BasePool := (.leaf ⟨((-8775, 1014, -4698),
    (-2850, 6777, 6786), (3870, 7290, -5655)), 0, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0414 : BasePool := (.leaf ⟨((-3255, -9198, -2214),
    (-7830, 1305, 6090), (-5310, 3714, -7623)), 0, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0415 : BasePool := (.node gPool8p20_pool20_part_0413
    gPool8p20_pool20_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0416 : BasePool := (.leaf ⟨((9495, -1350,
    2850), (2610, 8439, -4698), (-1770, 5202, 8361)), 0, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0417 : BasePool := (.leaf ⟨((-7545, -6390,
    1530), (-3870, 2439, -8898), (5310, -7302, -4311)), 0, 5, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0418 : BasePool := (.node gPool8p20_pool20_part_0416
    gPool8p20_pool20_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0419 : BasePool := (.node gPool8p20_pool20_part_0415
    gPool8p20_pool20_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0420 : BasePool := (.leaf ⟨((585, -822, 9954), (9870,
    1575,
    -450), (-1530, 9846, 903)), 0, 5, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0421 : BasePool := (.leaf ⟨((9495,
    150, 3150), (-1470, -8631, 4842), (2790, -5058, -8169)), 0, 5, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0422 : BasePool := (.node gPool8p20_pool20_part_0420
    gPool8p20_pool20_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0423 : BasePool := (.leaf ⟨((-3225, -6174, -7182), (9450,
    -1593, -2874), (630, -7710, 6345)), 0, 5, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0424 : BasePool := (.leaf ⟨((-6345, -4122, -6546),
    (-7470,
    1065, 6570), (-2010, 9054, -3753)), 0, 5, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0425 : BasePool := (.node gPool8p20_pool20_part_0423
    gPool8p20_pool20_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0426 : BasePool := (.node gPool8p20_pool20_part_0422
    gPool8p20_pool20_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0427 : BasePool := (.node gPool8p20_pool20_part_0419
    gPool8p20_pool20_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0428 : BasePool := (.leaf ⟨((3255, 450, 9450), (7290,
    -6489,
    -2202), (6030, 7602, -2439)), 0, 5,
    24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0429 : BasePool := (.leaf ⟨((7545, 1926, 6282), (-2610,
    9657, 174), (-6030, -1770, 7785)), 0, 6, 3,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0430 : BasePool := (.node gPool8p20_pool20_part_0428
    gPool8p20_pool20_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0431 : BasePool := (.leaf ⟨((9495, -3150, -150), (2790,
    8169, 5058), (-1470, -4842, 8631)), 0, 6, 3,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0432 : BasePool := (.leaf ⟨((-2295, 3366, -9138), (-8910,
    3063, 3366), (3930, 8910, 2295)), 0, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0433 : BasePool := (.node gPool8p20_pool20_part_0431
    gPool8p20_pool20_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0434 : BasePool := (.node gPool8p20_pool20_part_0430
    gPool8p20_pool20_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0435 : BasePool := (.leaf ⟨((3255, -450, 9450), (-7290,
    -6489, 2202), (6030, -7602, -2439)), 0, 6,
    7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0436 : BasePool := (.leaf ⟨((3255, 4410, 8370), (4050,
    -8649, 2982), (8550, 2418, -4599)), 0, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0437 : BasePool := (.node gPool8p20_pool20_part_0435
    gPool8p20_pool20_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0438 : BasePool := (.leaf ⟨((585, 822, 9954), (-9870,
    1575,
    450), (-1530, -9846, 903)), 0, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0439 : BasePool := (.leaf ⟨((-5655, -2610, 7830), (3510,
    -9351, -582), (7470, 2418, 6201)), 0, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0440 : BasePool := (.node gPool8p20_pool20_part_0438
    gPool8p20_pool20_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0441 : BasePool := (.node gPool8p20_pool20_part_0437
    gPool8p20_pool20_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0442 : BasePool := (.node gPool8p20_pool20_part_0434
    gPool8p20_pool20_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0443 : BasePool := (.node gPool8p20_pool20_part_0427
    gPool8p20_pool20_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0444 : BasePool := (.node gPool8p20_pool20_part_0412
    gPool8p20_pool20_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0445 : BasePool := (.leaf ⟨((-825, -3762, -9234), (-5130,
    -7785, 3630),
    (-8550, 5034, -1287)), 0, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0446 : BasePool := (.leaf ⟨((-2745, -3630, -8910),
    (-8250,
    -3879, 4122),
    (-4950, 8478, -1929)), 0, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0447 : BasePool := (.node gPool8p20_pool20_part_0445
    gPool8p20_pool20_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0448 : BasePool := (.leaf ⟨((3255, 8550, 4050), (-8370,
    4599,
    -2982), (-4410, -2418, 8649)), 0, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0449 : BasePool := (.leaf ⟨((5145, -7506, 4158), (-3510,
    2583,
    9006), (-7830, -6090, -1305)), 0, 6, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0450 : BasePool := (.node gPool8p20_pool20_part_0448
    gPool8p20_pool20_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0451 : BasePool := (.node gPool8p20_pool20_part_0447
    gPool8p20_pool20_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0452 : BasePool := (.leaf ⟨((-9225, 3714, 1098),
    (150, 3177, -9486), (-3870, -8730, -2985)), 0, 6, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0453 : BasePool := (.leaf ⟨((-7445, -1280, -6560),
    (1280, 9365, -3280), (6560, -3280, -6805)), 1, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0454 : BasePool := (.node gPool8p20_pool20_part_0452
    gPool8p20_pool20_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0455 : BasePool := (.leaf ⟨((-9715, -1180,
    -2080), (-580, 9605, -2740), (2320, -2540, -9395)), 1, 0, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0456 : BasePool := (.leaf ⟨((-8793, -174,
    -4770), (4710, 1305, -8730), (774, -9918, -1065)), 0, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0457 : BasePool := (.node gPool8p20_pool20_part_0455
    gPool8p20_pool20_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0458 : BasePool := (.node gPool8p20_pool20_part_0454
    gPool8p20_pool20_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0459 : BasePool := (.node gPool8p20_pool20_part_0451
    gPool8p20_pool20_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0460 : BasePool := (.leaf ⟨((-5337, 5334, -6570), (-1470,
    7065, 6930), (8334, 4662, -2985)), 0, 1, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0461 : BasePool := (.leaf ⟨((-9225, -150, -3870), (2094,
    8217, -5310), (3258, -5706, -7545)), 0, 1, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0462 : BasePool := (.node gPool8p20_pool20_part_0460
    gPool8p20_pool20_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0463 : BasePool := (.leaf ⟨((-4743, -5250, -7074), (7626,
    1575, -6282), (4410, -8370, 3255)), 0, 2, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0464 : BasePool := (.leaf ⟨((-5655, -7470, -3510),
    (-4698,
    -585, 8814), (-6786, 6630, -3177)), 0, 3, 3,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0465 : BasePool := (.node gPool8p20_pool20_part_0463
    gPool8p20_pool20_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0466 : BasePool := (.node gPool8p20_pool20_part_0462
    gPool8p20_pool20_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0467 : BasePool := (.leaf ⟨((9783, 90, -2094), (594,
    -9705,
    2358), (-2010, -2430, -9495)),
    0, 3, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0468 : BasePool := (.leaf ⟨((-8775, 3630, 3150), (42,
    6615,
    -7506), (-4806, -6570, -5817)), 0, 3,
    23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0469 : BasePool := (.node gPool8p20_pool20_part_0467
    gPool8p20_pool20_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0470 : BasePool := (.leaf ⟨((-3609, -8550, -3738), (1890,
    3255, -9270), (9138, -4050, 441)), 0,
    3, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0471 : BasePool := (.leaf ⟨((-5337, -5334, -6570), (1470,
    7065, -6930), (8334, -4662, -2985)), 0, 4,
    4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0472 : BasePool := (.node gPool8p20_pool20_part_0470
    gPool8p20_pool20_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0473 : BasePool := (.node gPool8p20_pool20_part_0469
    gPool8p20_pool20_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0474 : BasePool := (.node gPool8p20_pool20_part_0466
    gPool8p20_pool20_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0475 : BasePool := (.node gPool8p20_pool20_part_0459
    gPool8p20_pool20_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0476 : BasePool := (.leaf ⟨((-4311, -8802, -2010),
    (-4698,
    4089, -7830),
    (7710, -2430, -5895)), 0, 4, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0477 : BasePool := (.leaf ⟨((5895, -4710, 6570), (-6306,
    -7767, 90), (5058,
    -4194, -7545)), 0, 4, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0478 : BasePool := (.node gPool8p20_pool20_part_0476
    gPool8p20_pool20_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0479 : BasePool := (.leaf ⟨((2295, 2790, 9330), (9486,
    1527,
    -2790),
    (-2202, 9486, -2295)), 0, 4, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0480 : BasePool := (.leaf ⟨((-9495, -150, 3150), (3090,
    -2439, 9198), (630,
    9702, 2361)), 0, 5, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0481 : BasePool := (.node gPool8p20_pool20_part_0479
    gPool8p20_pool20_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0482 : BasePool := (.node gPool8p20_pool20_part_0478
    gPool8p20_pool20_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0483 : BasePool := (.leaf ⟨((-5145, -5562, -6534),
    (-8370,
    1575,
    5250), (-1890, 8166, -5463)), 0, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0484 : BasePool := (.leaf ⟨((-1305, -174, -9918), (8490,
    -5193,
    -1026), (-5130, -8550, 825)), 0, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0485 : BasePool := (.node gPool8p20_pool20_part_0483
    gPool8p20_pool20_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0486 : BasePool := (.leaf ⟨((5625, 7938, -2334), (-630,
    3225,
    9450), (8250, -5166, 2313)), 0, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0487 : BasePool := (.leaf ⟨((5125, 1900, 8380), (4292,
    -9019, -580),
    (7444, 3892, -5435)), 1, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0488 : BasePool := (.node gPool8p20_pool20_part_0486
    gPool8p20_pool20_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0489 : BasePool := (.node gPool8p20_pool20_part_0485
    gPool8p20_pool20_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0490 : BasePool := (.node gPool8p20_pool20_part_0482
    gPool8p20_pool20_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0491 : BasePool := (.leaf ⟨((-3269, -7292, -6020),
    (-6860, -2555, 6820), (-6508, 6356, -4165)), 1, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0492 : BasePool := (.leaf ⟨((7829, -928, -6160),
    (-2080, -9715, -1180), (-5872, 2204, -7795)), 1, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0493 : BasePool := (.node gPool8p20_pool20_part_0491
    gPool8p20_pool20_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0494 : BasePool := (.leaf ⟨((9779, 1172,
    1760), (1900, -8525, -4880), (928, 5104, -8555)), 1, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0495 : BasePool := (.leaf ⟨((9677, 2036, 1520),
    (1036, -8627, 4960), (2320, -4640, -8555)), 1, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0496 : BasePool := (.node gPool8p20_pool20_part_0494
    gPool8p20_pool20_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0497 : BasePool := (.node gPool8p20_pool20_part_0493
    gPool8p20_pool20_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0498 : BasePool := (.leaf ⟨((-9715,
    1280, -2020), (-928, 5771, 8120), (2204, 8072, -5485)), 1, 1, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0499 : BasePool := (.leaf ⟨((-9197, -3896,
    580), (-3704, 8053, -4640), (1340, -4480, -8845)), 1, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0500 : BasePool := (.node gPool8p20_pool20_part_0498
    gPool8p20_pool20_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0501 : BasePool := (.leaf ⟨((5771, 4928,
    -6520), (4640, 4595, 7580), (6728, -7396, 365)), 1, 1, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0502 : BasePool := (.leaf ⟨((-1915, -9820, 20),
    (-2828, 571, 9580), (-9404, 1828, -2885)), 1, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0503 : BasePool := (.node gPool8p20_pool20_part_0501
    gPool8p20_pool20_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0504 : BasePool := (.node gPool8p20_pool20_part_0500
    gPool8p20_pool20_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0505 : BasePool := (.node gPool8p20_pool20_part_0497
    gPool8p20_pool20_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0506 : BasePool := (.node gPool8p20_pool20_part_0490
    gPool8p20_pool20_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0507 : BasePool := (.node gPool8p20_pool20_part_0475
    gPool8p20_pool20_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0508 : BasePool := (.node gPool8p20_pool20_part_0444
    gPool8p20_pool20_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0509 : BasePool := (.node gPool8p20_pool20_part_0381
    gPool8p20_pool20_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p20_pool20_part_0510 : BasePool := (.node gPool8p20_pool20_part_0254
    gPool8p20_pool20_part_0509)

/-- Generated certificate root. -/
noncomputable def pool20 : BasePool := gPool8p20_pool20_part_0510

theorem pool20_ok : poolValid 23 29 dirs23 dirs29 pool20 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
