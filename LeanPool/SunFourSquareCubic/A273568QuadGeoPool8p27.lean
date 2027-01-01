/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p27 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool27` for the quad geo pool8p27 case. -/
noncomputable abbrev gPool8p27_pool27Part0000 : BasePool := (.leaf ⟨((5755, 3700, 7300), (-7780,
    5243, 3476), (-2540, -7676, 5893)), 1, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0001 : BasePool := (.leaf ⟨((8429, 2372, 4840), (1660,
    7405,
    -6520), (-5128, 6296, 5845)), 2, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0002 : BasePool := (.node gPool8p27_pool27Part0000
    gPool8p27_pool27Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0003 : BasePool := (.leaf ⟨((-7987, -6016, 340), (-3616,
    5237, 7720), (-4820, 6040, -6355)), 2, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0004 : BasePool := (.leaf ⟨((-1363, 8120, -5684), (-1960,
    -5845, -7880), (-9716, 40, 2387)), 2, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0005 : BasePool := (.node gPool8p27_pool27Part0003
    gPool8p27_pool27Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0006 : BasePool := (.node gPool8p27_pool27Part0002
    gPool8p27_pool27Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0007 : BasePool := (.leaf ⟨((-1211, 1900,
    -9748), (8348, -5125, -2036), (-5380, -8380, -965)), 2, 2, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0008 : BasePool := (.leaf ⟨((-9485, 1120,
    -2980), (-3136, -1675, 9352), (548, 9800, 1939)), 2, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0009 : BasePool := (.node gPool8p27_pool27Part0007
    gPool8p27_pool27Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0010 : BasePool := (.leaf ⟨((1613, 6740,
    7216), (-8620, -2605, 4360), (4816, -6920, 5387)), 2, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0011 : BasePool := (.leaf ⟨((-1421, 4960,
    -8572), (-928, 8555, 5104), (9860, 1520, -755)), 2, 3, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0012 : BasePool := (.node gPool8p27_pool27Part0010
    gPool8p27_pool27Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0013 : BasePool := (.node gPool8p27_pool27Part0009
    gPool8p27_pool27Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0014 : BasePool := (.node gPool8p27_pool27Part0006
    gPool8p27_pool27Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0015 : BasePool := (.leaf ⟨((3451, -8780, 3332), (8932,
    4165, 1724), (-2900, 2380, 9275)), 2, 3, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0016 : BasePool := (.leaf ⟨((-59,
    580, -9988), (-6388, 7685, 484), (7700, 6380, 325)), 2, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0017 : BasePool := (.node gPool8p27_pool27Part0015
    gPool8p27_pool27Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0018 : BasePool := (.leaf ⟨((1291,
    4360, 8912), (-4088, -7955, 4484), (9040, -4220, 755)), 2, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0019 : BasePool := (.leaf ⟨((-955, -6460,
    -7580), (-6860, 5947, -4204), (7220, 4796, -4997)), 2, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0020 : BasePool := (.node gPool8p27_pool27Part0018
    gPool8p27_pool27Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0021 : BasePool := (.node gPool8p27_pool27Part0017
    gPool8p27_pool27Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0022 : BasePool := (.leaf ⟨((-7685, -6404, -172), (6380,
    -7675, 700), (-580, 428, 9979)), 2, 5, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0023 : BasePool := (.leaf ⟨((4805,
    -8764, -452), (-1420, -1285, 9820), (-8660, -4652, -1861)), 2, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0024 : BasePool := (.node gPool8p27_pool27Part0022
    gPool8p27_pool27Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0025 : BasePool := (.leaf ⟨((955, 1156, -9892), (-620,
    9925,
    1100), (9940, 508, 1019)), 2, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0026 : BasePool := (.leaf ⟨((7685,
    -484, 6388), (-6380, 325, 7700), (-580, -9988, -59)), 2, 5, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0027 : BasePool := (.node gPool8p27_pool27Part0025
    gPool8p27_pool27Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0028 : BasePool := (.node gPool8p27_pool27Part0024
    gPool8p27_pool27Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0029 : BasePool := (.node gPool8p27_pool27Part0021
    gPool8p27_pool27Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0030 : BasePool := (.node gPool8p27_pool27Part0014
    gPool8p27_pool27Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0031 : BasePool := (.leaf ⟨((-7795, -6244, 592), (5020,
    -5645, 6560), (-3760, 5408, 7531)), 2, 6, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0032 : BasePool := (.leaf ⟨((8635, -4364, -2548), (-2780,
    -8315, 4820), (-4220, -3452, -8389)), 2, 6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0033 : BasePool := (.node gPool8p27_pool27Part0031
    gPool8p27_pool27Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0034 : BasePool := (.leaf ⟨((-9205, 1880, -3440), (1880,
    -5587, -8084), (-3440, -8084, 4787)), 2, 6, 18,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0035 : BasePool := (.leaf ⟨((-955, 8852, 4564), (-6460,
    2939, -7052), (-7580, -3620, 5435)), 2, 6, 20,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0036 : BasePool := (.node gPool8p27_pool27Part0034
    gPool8p27_pool27Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0037 : BasePool := (.node gPool8p27_pool27Part0033
    gPool8p27_pool27Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0038 : BasePool := (.leaf ⟨((-10003, 196, -40), (196,
    9203,
    -3920), (-40, -3920, -9205)), 3,
    1, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0039 : BasePool := (.leaf ⟨((-9605, -340, -2780), (452,
    -9989, -340), (-2764, -452, 9605)), 3, 1, 22,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0040 : BasePool := (.node gPool8p27_pool27Part0038
    gPool8p27_pool27Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0041 : BasePool := (.leaf ⟨((-3443, 9020, -2624), (-9020,
    -3955, -1760), (-2624, 1760, 9493)), 3, 2,
    3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0042 : BasePool := (.leaf ⟨((-1165, -5180, 8480), (-3004,
    -7955, -5272), (9472, -3160, -629)), 3, 2, 23,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0043 : BasePool := (.node gPool8p27_pool27Part0041
    gPool8p27_pool27Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0044 : BasePool := (.node gPool8p27_pool27Part0040
    gPool8p27_pool27Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0045 : BasePool := (.node gPool8p27_pool27Part0037
    gPool8p27_pool27Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0046 : BasePool := (.leaf ⟨((-9797, 1940, -596), (2020,
    9605, -1940), (196, -2020,
    -9797)), 3, 2, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0047 : BasePool := (.leaf ⟨((5125, 6500, 5620), (-2132,
    7301, -6500), (-8324, 2132,
    5125)), 3, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0048 : BasePool := (.node gPool8p27_pool27Part0046
    gPool8p27_pool27Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0049 : BasePool := (.leaf ⟨((-4205, -4060, -8120),
    (-7588,
    -3341, 5600), (-4984,
    8512, -1675)), 3, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0050 : BasePool := (.leaf ⟨((-8005, -2660, -5380),
    (-5972,
    4421, 6700), (596, 8572,
    -5125)), 3, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0051 : BasePool := (.node gPool8p27_pool27Part0049
    gPool8p27_pool27Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0052 : BasePool := (.node gPool8p27_pool27Part0048
    gPool8p27_pool27Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0053 : BasePool := (.leaf ⟨((4795, 548, 8764), (-140,
    9989,
    -548),
    (-8780, 140, 4795)), 3, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0054 : BasePool := (.leaf ⟨((-7435, -6128, 2696), (2320,
    1421, 9628), (-6280,
    7780, 365)), 3, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0055 : BasePool := (.node gPool8p27_pool27Part0053
    gPool8p27_pool27Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0056 : BasePool := (.leaf ⟨((6355, 7724, 232), (6380,
    -5075,
    -5800), (-4360,
    3832, -8149)), 3, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0057 : BasePool := (.leaf ⟨((9205, -3160, -2320), (-3112,
    -9491, 580), (-2384, 188,
    -9715)), 4, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0058 : BasePool := (.node gPool8p27_pool27Part0056
    gPool8p27_pool27Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0059 : BasePool := (.node gPool8p27_pool27Part0055
    gPool8p27_pool27Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0060 : BasePool := (.node gPool8p27_pool27Part0052
    gPool8p27_pool27Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0061 : BasePool := (.node gPool8p27_pool27Part0045
    gPool8p27_pool27Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0062 : BasePool := (.node gPool8p27_pool27Part0030
    gPool8p27_pool27Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0063 : BasePool := (.leaf ⟨((-9901, 1432, -140),
    (680, 5515, 8320), (1268, 8224, -5555)), 4, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0064 : BasePool := (.leaf ⟨((5069, 7792, 3700), (-2320,
    5365, -8120), (-8308, 3256, 4525)), 4, 1, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0065 : BasePool := (.node gPool8p27_pool27Part0063
    gPool8p27_pool27Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0066 : BasePool := (.leaf ⟨((2605, 4280, 8660),
    (-9544, -245, 2992), (1492, -9040, 4019)), 4, 3, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0067 : BasePool := (.leaf ⟨((9677, -1520, -2036), (2320,
    8555, 4640), (1036, -4960, 8627)), 4, 3, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0068 : BasePool := (.node gPool8p27_pool27Part0066
    gPool8p27_pool27Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0069 : BasePool := (.node gPool8p27_pool27Part0065
    gPool8p27_pool27Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0070 : BasePool := (.leaf ⟨((-8149, 232, 5800),
    (-4040, -7405, -5380), (4168, -6724, 6125)), 4, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0071 : BasePool := (.leaf ⟨((10003, -4, 200), (-4,
    9997, 400), (-200, -400, 9995)), 4, 4, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0072 : BasePool := (.node gPool8p27_pool27Part0070
    gPool8p27_pool27Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0073 : BasePool := (.leaf ⟨((-9595, -2660, -980), (980,
    133, -9956), (2660, -9644, 133)), 4, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0074 : BasePool := (.leaf ⟨((9965, 196, -872), (-580,
    8845,
    -4640), (680, 4672, 8821)), 4, 5, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0075 : BasePool := (.node gPool8p27_pool27Part0073
    gPool8p27_pool27Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0076 : BasePool := (.node gPool8p27_pool27Part0072
    gPool8p27_pool27Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0077 : BasePool := (.node gPool8p27_pool27Part0069
    gPool8p27_pool27Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0078 : BasePool := (.leaf ⟨((5165, 8404, 1672),
    (-6380, 5075, -5800), (-5720, 1928, 7979)), 4, 5, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0079 : BasePool := (.leaf ⟨((955, -1156, -9892), (620,
    9925, -1100), (9940, -508, 1019)), 4, 6, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0080 : BasePool := (.node gPool8p27_pool27Part0078
    gPool8p27_pool27Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0081 : BasePool := (.leaf ⟨((-3335, -6670, 6670),
    (-6670, -3335, -6670), (6670, -6670, -3335)), 3, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0082 : BasePool := (.leaf ⟨((3335, -6670, 6670),
    (-1334, -7337, -6670), (9338, 1334, -3335)), 2, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0083 : BasePool := (.node gPool8p27_pool27Part0081
    gPool8p27_pool27Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0084 : BasePool := (.node gPool8p27_pool27Part0080
    gPool8p27_pool27Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0085 : BasePool := (.leaf ⟨((-9019,
    1508, -4060), (580, 9715, 2320), (4292, 1856, -8845)), 1, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0086 : BasePool := (.leaf ⟨((69, -9108,
    4140), (4140, 3795, 8280), (-9108, 1656, 3795)), 0, 1, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0087 : BasePool := (.node gPool8p27_pool27Part0085
    gPool8p27_pool27Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0088 : BasePool := (.leaf ⟨((-1495, 5750,
    -8050), (9430, 3289, 598), (2990, -7498, -5911)), 1, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0089 : BasePool := (.leaf ⟨((1495, -8050, 5750),
    (-9890, -1081, 1058), (-230, -5842, -8119)), 4, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0090 : BasePool := (.node gPool8p27_pool27Part0088
    gPool8p27_pool27Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0091 : BasePool := (.node gPool8p27_pool27Part0087
    gPool8p27_pool27Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0092 : BasePool := (.node gPool8p27_pool27Part0084
    gPool8p27_pool27Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0093 : BasePool := (.node gPool8p27_pool27Part0077
    gPool8p27_pool27Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0094 : BasePool := (.leaf ⟨((685, 9880, -1420), (5720,
    -1555, -8060), (-8180, -260, -5755)), 2, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0095 : BasePool := (.leaf ⟨((4953, -4446, 7470), (4950,
    -5625, -6630), (7146, 6978, -585)), 0, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0096 : BasePool := (.node gPool8p27_pool27Part0094
    gPool8p27_pool27Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0097 : BasePool := (.leaf ⟨((5995, -5120, 6160), (-4480,
    4235, 7880), (-6640, -7480, 245)), 1, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0098 : BasePool := (.leaf ⟨((1555, -9860, 680), (9860,
    1595,
    580), (-680, 580, 9965)), 2, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0099 : BasePool := (.node gPool8p27_pool27Part0097
    gPool8p27_pool27Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0100 : BasePool := (.node gPool8p27_pool27Part0096
    gPool8p27_pool27Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0101 : BasePool := (.leaf ⟨((-1915, 9220, -3380), (9820,
    1805, -640), (20, -3440, -9395)), 4, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0102 : BasePool := (.leaf ⟨((-5299, 8468, 560), (-7700,
    -5075, 3880), (3568, 1624, 9205)), 1, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0103 : BasePool := (.node gPool8p27_pool27Part0101
    gPool8p27_pool27Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0104 : BasePool := (.leaf ⟨((5555, -5104, 6572), (-3920,
    5365, 7480), (-7340, -6728, 979)), 1, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0105 : BasePool := (.leaf ⟨((-763, 9860, 1516), (7220,
    1595,
    -6740), (-6884, 580, -7237)), 2, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0106 : BasePool := (.node gPool8p27_pool27Part0104
    gPool8p27_pool27Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0107 : BasePool := (.node gPool8p27_pool27Part0103
    gPool8p27_pool27Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0108 : BasePool := (.node gPool8p27_pool27Part0100
    gPool8p27_pool27Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0109 : BasePool := (.leaf ⟨((-5365, 8336, -1352), (2320,
    2995, 9260), (8120, 4652, -3539)), 2, 5,
    20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0110 : BasePool := (.leaf ⟨((8845, 580, 4640), (580,
    9715,
    -2320), (-4640, 2320, 8555)), 2, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0111 : BasePool := (.node gPool8p27_pool27Part0109
    gPool8p27_pool27Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0112 : BasePool := (.leaf ⟨((-7015, -2530, -6670),
    (-4094,
    -6233, 6670), (-5842, 7406, 3335)), 1, 4, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0113 : BasePool := (.leaf ⟨((1305, 2610, -9570), (-174,
    9657, 2610), (9918, -174, 1305)), 0, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0114 : BasePool := (.node gPool8p27_pool27Part0112
    gPool8p27_pool27Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0115 : BasePool := (.node gPool8p27_pool27Part0111
    gPool8p27_pool27Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0116 : BasePool := (.leaf ⟨((-6003, -5520, -5796), (0,
    7245,
    -6900), (8004, -4140, -4347)), 0, 3,
    0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0117 : BasePool := (.leaf ⟨((-3245, -3380, -8840),
    (-3380,
    -8315, 4420), (-8840, 4420, 1555)), 1, 0, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0118 : BasePool := (.node gPool8p27_pool27Part0116
    gPool8p27_pool27Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0119 : BasePool := (.leaf ⟨((5607, 8250, 774), (-8274,
    5625,
    -18), (-450, -630, 9975)), 0, 3, 6,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0120 : BasePool := (.leaf ⟨((-585, -9870, 1530), (822,
    -1575, -9846), (9954, -450, 903)), 0, 3, 22,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0121 : BasePool := (.node gPool8p27_pool27Part0119
    gPool8p27_pool27Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0122 : BasePool := (.node gPool8p27_pool27Part0118
    gPool8p27_pool27Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0123 : BasePool := (.node gPool8p27_pool27Part0115
    gPool8p27_pool27Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0124 : BasePool := (.node gPool8p27_pool27Part0108
    gPool8p27_pool27Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0125 : BasePool := (.node gPool8p27_pool27Part0093
    gPool8p27_pool27Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0126 : BasePool := (.node gPool8p27_pool27Part0062
    gPool8p27_pool27Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0127 : BasePool := (.leaf ⟨((-5655, -2610, 7830), (-7290,
    -2871, -6222), (3870, -9222, -279)), 0, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0128 : BasePool := (.leaf ⟨((-855, 9330, 3510), (-8922,
    855,
    -4446), (-4446, -3510, 8247)), 0, 2, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0129 : BasePool := (.node gPool8p27_pool27Part0127
    gPool8p27_pool27Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0130 : BasePool := (.leaf ⟨((1719, -4710, 8658), (9570,
    -1305, -2610), (2358, 8730, 4281)), 0, 3, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0131 : BasePool := (.leaf ⟨((-1065, 1422, 9846), (-6570,
    7335,
    -1770), (-7470, -6654, 153)), 0, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0132 : BasePool := (.node gPool8p27_pool27Part0130
    gPool8p27_pool27Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0133 : BasePool := (.node gPool8p27_pool27Part0129
    gPool8p27_pool27Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0134 : BasePool := (.leaf ⟨((7065, -6426, 2982),
    (-6930, -7143, 1026), (1470, -2790, -9495)), 0, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0135 : BasePool := (.leaf ⟨((8939, -1120, 4352),
    (352, -9485, -3164), (4480, 2980, -8435)), 1, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0136 : BasePool := (.node gPool8p27_pool27Part0134
    gPool8p27_pool27Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0137 : BasePool := (.leaf ⟨((5459, -7480, 3788),
    (8312, 4235, -3616), (1100, 5120, 8525)), 1, 3, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0138 : BasePool := (.leaf ⟨((-2773, 7064, -6520),
    (-6136, 3923, 6860), (7400, 5900, 3245)), 1, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0139 : BasePool := (.node gPool8p27_pool27Part0137
    gPool8p27_pool27Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0140 : BasePool := (.node gPool8p27_pool27Part0136
    gPool8p27_pool27Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0141 : BasePool := (.node gPool8p27_pool27Part0133
    gPool8p27_pool27Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0142 : BasePool := (.leaf ⟨((-5645, -7748, -2864),
    (-8260,
    5261, 2048), (-80, 3520, -9365)), 1, 5, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0143 : BasePool := (.leaf ⟨((9541, -2900, 812), (1412,
    1925,
    -9716), (2660, 9380, 2245)), 2, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0144 : BasePool := (.node gPool8p27_pool27Part0142
    gPool8p27_pool27Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0145 : BasePool := (.leaf ⟨((-2549, 7832, -5680), (8600,
    4525, 2380), (4432, -4276, -7885)), 4, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0146 : BasePool := (.leaf ⟨((-2765, 3920, 8780), (-8848,
    2539, -3920), (-3764, -8848, 2765)), 4, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0147 : BasePool := (.node gPool8p27_pool27Part0145
    gPool8p27_pool27Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0148 : BasePool := (.node gPool8p27_pool27Part0144
    gPool8p27_pool27Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0149 : BasePool := (.leaf ⟨((-1595, 580, 9860), (-6380,
    -7685, -580), (7540, -6380, 1595)), 2, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0150 : BasePool := (.leaf ⟨((8855, 3910, 2530), (-1334,
    7337, -6670), (-4462, 5566, 7015)), 4, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0151 : BasePool := (.node gPool8p27_pool27Part0149
    gPool8p27_pool27Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0152 : BasePool := (.leaf ⟨((-585, 7470, -6630), (-9870,
    585, 1530), (1530, 6630, 7335)), 0, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0153 : BasePool := (.leaf ⟨((-6345, 5130, -5790), (-6090,
    1305, 7830), (4770, 8490, 2295)), 0, 0, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0154 : BasePool := (.node gPool8p27_pool27Part0152
    gPool8p27_pool27Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0155 : BasePool := (.node gPool8p27_pool27Part0151
    gPool8p27_pool27Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0156 : BasePool := (.node gPool8p27_pool27Part0148
    gPool8p27_pool27Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0157 : BasePool := (.node gPool8p27_pool27Part0141
    gPool8p27_pool27Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0158 : BasePool := (.leaf ⟨((4521, -522, -8910), (-8478,
    2871, -4470), (2790, 9570, 855)),
    0, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0159 : BasePool := (.leaf ⟨((-6035, 7480, 2780), (-7720,
    -6355, 340), (2020, -1940, 9605)), 2, 0, 5,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0160 : BasePool := (.node gPool8p27_pool27Part0158
    gPool8p27_pool27Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0161 : BasePool := (.leaf ⟨((-9, 7938, 6090), (-1638,
    -6009,
    7830), (9870, -990, 1305)), 0, 1, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0162 : BasePool := (.leaf ⟨((2631, -1350, 9558), (2430,
    -9495, -2010), (9342, 2850, -2169)), 0, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0163 : BasePool := (.node gPool8p27_pool27Part0161
    gPool8p27_pool27Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0164 : BasePool := (.node gPool8p27_pool27Part0160
    gPool8p27_pool27Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0165 : BasePool := (.leaf ⟨((403, -8996, 4360), (4004,
    -3853, -8320), (9160, 2080, 3445)), 1, 1, 3,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0166 : BasePool := (.leaf ⟨((4165, 2380, -8780), (1724,
    9275, 3332), (8932, -2900, 3451)), 1, 2, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0167 : BasePool := (.node gPool8p27_pool27Part0165
    gPool8p27_pool27Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0168 : BasePool := (.leaf ⟨((-2005, 2936, -9352), (7720,
    6355, 340), (6040, -7148, -3539)), 1, 5, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0169 : BasePool := (.leaf ⟨((2059, 2320, 9512), (9712,
    -1715, -1684), (1240, 9580, -2605)), 2, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0170 : BasePool := (.node gPool8p27_pool27Part0168
    gPool8p27_pool27Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0171 : BasePool := (.node gPool8p27_pool27Part0167
    gPool8p27_pool27Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0172 : BasePool := (.node gPool8p27_pool27Part0164
    gPool8p27_pool27Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0173 : BasePool := (.leaf ⟨((595, 4168, -9076), (-9160,
    3851, 1168), (3980, 8240, 4045)), 2,
    5, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0174 : BasePool := (.leaf ⟨((-6233, 2530, 7406), (-4094,
    7015, -5842), (-6670, -6670, -3335)), 2, 2,
    0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0175 : BasePool := (.node gPool8p27_pool27Part0173
    gPool8p27_pool27Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0176 : BasePool := (.leaf ⟨((-2185, 9062, 3634), (7130,
    4025, -5750), (-6670, 1334, -7337)), 2,
    6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0177 : BasePool := (.leaf ⟨((-1495, 6118, -7774), (-9430,
    1495, 2990), (2990, 7774, 5543)), 3, 6, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0178 : BasePool := (.node gPool8p27_pool27Part0176
    gPool8p27_pool27Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0179 : BasePool := (.node gPool8p27_pool27Part0175
    gPool8p27_pool27Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0180 : BasePool := (.leaf ⟨((-4885, 2080, 8480), (-8480,
    -3445, -4040), (2080, -9160,
    3445)), 3, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0181 : BasePool := (.leaf ⟨((1495, -9890, 230), (-9430,
    -1495, -2990), (2990, 230, -9545)),
    2, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0182 : BasePool := (.node gPool8p27_pool27Part0180
    gPool8p27_pool27Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0183 : BasePool := (.leaf ⟨((-8763, -4140, -2484),
    (-4140,
    3795, 8280), (-2484, 8280,
    -5037)), 0, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0184 : BasePool := (.leaf ⟨((-7659, 3312, -5520), (5520,
    -1035, -8280), (-3312, -9384,
    -1035)), 0, 4, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0185 : BasePool := (.node gPool8p27_pool27Part0183
    gPool8p27_pool27Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0186 : BasePool := (.node gPool8p27_pool27Part0182
    gPool8p27_pool27Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0187 : BasePool := (.node gPool8p27_pool27Part0179
    gPool8p27_pool27Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0188 : BasePool := (.node gPool8p27_pool27Part0172
    gPool8p27_pool27Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0189 : BasePool := (.node gPool8p27_pool27Part0157
    gPool8p27_pool27Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0190 : BasePool := (.leaf ⟨((1595, -9860, -580),
    (9628, 1421, 2320), (-2204, -928, 9715)), 3, 4, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0191 : BasePool := (.leaf ⟨((4843, 7424, -4640), (-7424,
    6293, 2320), (4640, 2320, 8555)), 3, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0192 : BasePool := (.node gPool8p27_pool27Part0190
    gPool8p27_pool27Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0193 : BasePool := (.leaf ⟨((-2185, -6026, 7682), (-7130,
    -4393, -5474), (6670, -6670, -3335)), 3, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0194 : BasePool := (.leaf ⟨((5497, 2254, 8050), (8050,
    -4025,
    -4370), (2254, 8878, -4025)), 1, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0195 : BasePool := (.node gPool8p27_pool27Part0193
    gPool8p27_pool27Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0196 : BasePool := (.node gPool8p27_pool27Part0192
    gPool8p27_pool27Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0197 : BasePool := (.leaf ⟨((-7015, -6670, 2530),
    (-5842, 3335, -7406), (4094, -6670, -6233)), 2, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0198 : BasePool := (.leaf ⟨((9545, 1610, 2530), (230,
    -8809, 4738), (2990, -4462, -8441)), 2, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0199 : BasePool := (.node gPool8p27_pool27Part0197
    gPool8p27_pool27Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0200 : BasePool := (.leaf ⟨((5365, 2320, -8120),
    (-2320, -8845, -4060), (-8120, 4060, -4205)), 1, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0201 : BasePool := (.leaf ⟨((-3289, -598, -9430),
    (-7498, -5911, 2990), (-5750, 8050, 1495)), 1, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0202 : BasePool := (.node gPool8p27_pool27Part0200
    gPool8p27_pool27Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0203 : BasePool := (.node gPool8p27_pool27Part0199
    gPool8p27_pool27Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0204 : BasePool := (.node gPool8p27_pool27Part0196
    gPool8p27_pool27Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0205 : BasePool := (.leaf ⟨((7015, 1978, -6854), (-230,
    -9545, -2990), (-7130, 2254, -6647)), 1, 6, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0206 : BasePool := (.leaf ⟨((2745, 8250, -4950), (4950,
    -5625, -6630), (-8250, -630, -5625)), 0, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0207 : BasePool := (.node gPool8p27_pool27Part0205
    gPool8p27_pool27Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0208 : BasePool := (.leaf ⟨((-3255, -7830, 5310), (7290,
    -5655, -3870), (6030, 2610, 7545)), 0, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0209 : BasePool := (.leaf ⟨((3225, -9450, 630), (-9450,
    -3255, -450), (630, -450, -9975)), 0, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0210 : BasePool := (.node gPool8p27_pool27Part0208
    gPool8p27_pool27Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0211 : BasePool := (.node gPool8p27_pool27Part0207
    gPool8p27_pool27Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0212 : BasePool := (.leaf ⟨((7545, 6570, 90), (-6390,
    7305,
    2430), (1530, -1890, 9705)), 0, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0213 : BasePool := (.leaf ⟨((-1235, 8680, -4820), (-9880,
    -595, 1460), (980, 4940, 8645)), 1, 0, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0214 : BasePool := (.node gPool8p27_pool27Part0212
    gPool8p27_pool27Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0215 : BasePool := (.leaf ⟨((4165, 6020, 6820), (-1180,
    7795, -6160), (-9020, 1760, 3955)), 3, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0216 : BasePool := (.leaf ⟨((2295, -9330, 2790), (-8910,
    -855, 4470), (-3930, -3510, -8505)), 0, 0, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0217 : BasePool := (.node gPool8p27_pool27Part0215
    gPool8p27_pool27Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0218 : BasePool := (.node gPool8p27_pool27Part0214
    gPool8p27_pool27Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0219 : BasePool := (.node gPool8p27_pool27Part0211
    gPool8p27_pool27Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0220 : BasePool := (.node gPool8p27_pool27Part0204
    gPool8p27_pool27Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0221 : BasePool := (.leaf ⟨((3245, 1100, -9400), (5900,
    -8005, 1100), (-7400, -5900,
    -3245)), 1, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0222 : BasePool := (.leaf ⟨((-3605, 9040, 2320), (5840,
    245,
    8120), (7280, 4280, -5365)),
    1, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0223 : BasePool := (.node gPool8p27_pool27Part0221
    gPool8p27_pool27Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0224 : BasePool := (.leaf ⟨((-4085, -5720, 7120), (-7720,
    -2005, -6040), (4880, -7960,
    -3595)), 1, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0225 : BasePool := (.leaf ⟨((8435, 2980, -4480), (5380,
    -4795, 6940), (-80, -8260,
    -5645)), 3, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0226 : BasePool := (.node gPool8p27_pool27Part0224
    gPool8p27_pool27Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0227 : BasePool := (.node gPool8p27_pool27Part0223
    gPool8p27_pool27Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0228 : BasePool := (.leaf ⟨((2605, -8620, 4360), (-9580,
    -2885, 20),
    (1240, -4180, -9005)), 3, 0, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0229 : BasePool := (.leaf ⟨((-365, 9320, -3620), (6280,
    -2605, -7340),
    (-7780, -2540, -5755)), 3, 0, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0230 : BasePool := (.node gPool8p27_pool27Part0228
    gPool8p27_pool27Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0231 : BasePool := (.leaf ⟨((-3177, -8730, 3714), (9486,
    -2985,
    1098), (150, 3870, 9225)), 0, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0232 : BasePool := (.leaf ⟨((3255, 7290, -6030), (-7830,
    5655, 2610),
    (5310, 3870, 7545)), 0, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0233 : BasePool := (.node gPool8p27_pool27Part0231
    gPool8p27_pool27Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0234 : BasePool := (.node gPool8p27_pool27Part0230
    gPool8p27_pool27Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0235 : BasePool := (.node gPool8p27_pool27Part0227
    gPool8p27_pool27Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0236 : BasePool := (.leaf ⟨((7785, 1770, -6030),
    (-5130, 7335, -4470), (3630, 6570, 6615)), 0, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0237 : BasePool := (.leaf ⟨((2295, 8910, -3930), (9330,
    -855, 3510), (2790, -4470, -8505)), 0, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0238 : BasePool := (.node gPool8p27_pool27Part0236
    gPool8p27_pool27Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0239 : BasePool := (.leaf ⟨((5895, -3090, 7470),
    (2430, 9495, 2010), (-7710, 630, 6345)), 0, 0, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0240 : BasePool := (.leaf ⟨((-7545, -5310, -3870), (6030,
    -3255, -7290), (2610, -7830, 5655)), 0, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0241 : BasePool := (.node gPool8p27_pool27Part0239
    gPool8p27_pool27Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0242 : BasePool := (.node gPool8p27_pool27Part0238
    gPool8p27_pool27Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0243 : BasePool := (.leaf ⟨((-9395, -20,
    -3440), (3380, -1915, -9220), (-640, -9820, 1805)), 1, 0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0244 : BasePool := (.leaf ⟨((3835, 9220, -620),
    (2180, -1555, -9640), (-8980, 3560, -2605)), 1, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0245 : BasePool := (.node gPool8p27_pool27Part0243
    gPool8p27_pool27Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0246 : BasePool := (.leaf ⟨((9275, -3700,
    620), (2380, 4525, -8600), (2900, 8120, 5075)), 1, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0247 : BasePool := (.leaf ⟨((1555, 9880, -260),
    (-5720, 685, -8180), (-8060, 1420, 5755)), 1, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0248 : BasePool := (.node gPool8p27_pool27Part0246
    gPool8p27_pool27Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0249 : BasePool := (.node gPool8p27_pool27Part0245
    gPool8p27_pool27Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0250 : BasePool := (.node gPool8p27_pool27Part0242
    gPool8p27_pool27Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0251 : BasePool := (.node gPool8p27_pool27Part0235
    gPool8p27_pool27Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0252 : BasePool := (.node gPool8p27_pool27Part0220
    gPool8p27_pool27Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0253 : BasePool := (.node gPool8p27_pool27Part0189
    gPool8p27_pool27Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0254 : BasePool := (.node gPool8p27_pool27Part0126
    gPool8p27_pool27Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0255 : BasePool := (.leaf ⟨((1555, 6460, -7480), (6460,
    -6395, -4180), (-7480, -4180,
    -5165)), 2, 0, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0256 : BasePool := (.leaf ⟨((-7685, -4220, 4820), (-580,
    7955, 6040), (-6380, 4360,
    -6355)), 2, 0, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0257 : BasePool := (.node gPool8p27_pool27Part0255
    gPool8p27_pool27Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0258 : BasePool := (.leaf ⟨((8435, -5380, -80), (2980,
    4795,
    -8260), (4480, 6940,
    5645)), 2, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0259 : BasePool := (.leaf ⟨((4045, 6380, -6560), (-3980,
    7685, 5020), (8240, 580, 5645)),
    3, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0260 : BasePool := (.node gPool8p27_pool27Part0258
    gPool8p27_pool27Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0261 : BasePool := (.node gPool8p27_pool27Part0257
    gPool8p27_pool27Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0262 : BasePool := (.leaf ⟨((-5485, -8120, -2020), (3080,
    -4205, 8540), (-7780,
    4060, 4805)), 3, 0, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0263 : BasePool := (.leaf ⟨((297, 8946, -4470), (7290,
    -3255, -6030), (-6846, -3078,
    -6615)), 0, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0264 : BasePool := (.node gPool8p27_pool27Part0262
    gPool8p27_pool27Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0265 : BasePool := (.leaf ⟨((2985, 8730, -3870), (9486,
    -3177, 150), (-1098,
    -3714, -9225)), 0, 1, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0266 : BasePool := (.leaf ⟨((-8793, 2526, -4050), (-4470,
    -7335, 5130), (-1674,
    6318, 7575)), 0, 1, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0267 : BasePool := (.node gPool8p27_pool27Part0265
    gPool8p27_pool27Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0268 : BasePool := (.node gPool8p27_pool27Part0264
    gPool8p27_pool27Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0269 : BasePool := (.node gPool8p27_pool27Part0261
    gPool8p27_pool27Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0270 : BasePool := (.leaf ⟨((-441, -3738, 9270), (9138,
    3609,
    1890), (-4050, 8550, 3255)), 0, 1, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0271 : BasePool := (.leaf ⟨((-6489, -450, -7602), (-7290,
    3255,
    6030), (2202, 9450, -2439)), 0, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0272 : BasePool := (.node gPool8p27_pool27Part0270
    gPool8p27_pool27Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0273 : BasePool := (.leaf ⟨((-4953, -4950, 7146), (4446,
    5625, 6978), (-7470, 6630, -585)), 0, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0274 : BasePool := (.leaf ⟨((297, -4470, -8946), (-6846,
    -6615,
    3078), (-7290, 6030, -3255)), 0, 3, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0275 : BasePool := (.node gPool8p27_pool27Part0273
    gPool8p27_pool27Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0276 : BasePool := (.node gPool8p27_pool27Part0272
    gPool8p27_pool27Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0277 : BasePool := (.leaf ⟨((1305, 4158, -9006),
    (-7830, -5145, -3510), (-6090, 7506, 2583)), 0, 5, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0278 : BasePool := (.leaf ⟨((-2985, 9486, -1098),
    (-8730, -3177, -3714), (-3870, -150, 9225)), 0, 6, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0279 : BasePool := (.node gPool8p27_pool27Part0277
    gPool8p27_pool27Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0280 : BasePool := (.leaf ⟨((-855, -8910,
    -4470), (-2790, 4521, -8478), (9570, 522, -2871)), 0, 6, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0281 : BasePool := (.leaf ⟨((-1305, 9570,
    -2610), (-4710, 1719, 8658), (8730, 2358, 4281)), 0, 6, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0282 : BasePool := (.node gPool8p27_pool27Part0280
    gPool8p27_pool27Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0283 : BasePool := (.node gPool8p27_pool27Part0279
    gPool8p27_pool27Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0284 : BasePool := (.node gPool8p27_pool27Part0276
    gPool8p27_pool27Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0285 : BasePool := (.node gPool8p27_pool27Part0269
    gPool8p27_pool27Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0286 : BasePool := (.leaf ⟨((3465, 9222, -1746), (1470,
    1305, 9810), (9270, -3654, -903)), 0, 6, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0287 : BasePool := (.leaf ⟨((725, 9800, 1880), (8120,
    -1675,
    5600), (5800, 1120, -8075)), 1, 0, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0288 : BasePool := (.node gPool8p27_pool27Part0286
    gPool8p27_pool27Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0289 : BasePool := (.leaf ⟨((9605, -1180, 2540), (-580,
    -9715, -2320), (2740, 2080, -9395)), 1, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0290 : BasePool := (.leaf ⟨((-8525, 1900, -4880), (3380,
    -5125, -7900), (-4000, -8380, 3725)), 1, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0291 : BasePool := (.node gPool8p27_pool27Part0289
    gPool8p27_pool27Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0292 : BasePool := (.node gPool8p27_pool27Part0288
    gPool8p27_pool27Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0293 : BasePool := (.leaf ⟨((-755, 8800, -4700), (6800,
    -2995, -6700), (-7300, -3700, -5755)), 1,
    0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0294 : BasePool := (.leaf ⟨((-2125, -6700, 7120), (-5620,
    -5125, -6500), (8000, -5380, -2675)), 2, 0,
    9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0295 : BasePool := (.node gPool8p27_pool27Part0293
    gPool8p27_pool27Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0296 : BasePool := (.leaf ⟨((-1165, 9380, 3280), (5180,
    -2245, 8260), (8480, 2660, -4595)), 2, 0,
    9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0297 : BasePool := (.leaf ⟨((-1925, -4700, -8620), (9380,
    -3475, -200), (-2900, -8120, 5075)), 2, 0, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0298 : BasePool := (.node gPool8p27_pool27Part0296
    gPool8p27_pool27Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0299 : BasePool := (.node gPool8p27_pool27Part0295
    gPool8p27_pool27Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0300 : BasePool := (.node gPool8p27_pool27Part0292
    gPool8p27_pool27Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0301 : BasePool := (.leaf ⟨((7795, 6160, -1180), (-1760,
    3955, 9020), (6020, -6820,
    4165)), 2, 0, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0302 : BasePool := (.leaf ⟨((4205, 8120, 4060), (-3080,
    5485, -7780), (-8540, 2020,
    4805)), 2, 0, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0303 : BasePool := (.node gPool8p27_pool27Part0301
    gPool8p27_pool27Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0304 : BasePool := (.leaf ⟨((-395, -1240, -9920), (1240,
    9845, -1280), (9920,
    -1280, -235)), 3, 0, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0305 : BasePool := (.leaf ⟨((6035, 2020, -7720), (2780,
    -9605, -340), (-7480, -1940,
    -6355)), 3, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0306 : BasePool := (.node gPool8p27_pool27Part0304
    gPool8p27_pool27Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0307 : BasePool := (.node gPool8p27_pool27Part0303
    gPool8p27_pool27Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0308 : BasePool := (.leaf ⟨((9395, 640, 3380), (3440,
    -1805,
    -9220), (20,
    9820, -1915)), 3, 0, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0309 : BasePool := (.leaf ⟨((825, -8550, 5130), (-1026,
    -5193, -8490), (9918, 174,
    -1305)), 0, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0310 : BasePool := (.node gPool8p27_pool27Part0308
    gPool8p27_pool27Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0311 : BasePool := (.leaf ⟨((-279, -6222, -7830), (9222,
    2871, -2610), (3870,
    -7290, 5655)), 0, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0312 : BasePool := (.leaf ⟨((4599, 5982, 6570), (8682,
    -4599, -1890), (1890, 6570,
    -7305)), 0, 1, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0313 : BasePool := (.node gPool8p27_pool27Part0311
    gPool8p27_pool27Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0314 : BasePool := (.node gPool8p27_pool27Part0310
    gPool8p27_pool27Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0315 : BasePool := (.node gPool8p27_pool27Part0307
    gPool8p27_pool27Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0316 : BasePool := (.node gPool8p27_pool27Part0300
    gPool8p27_pool27Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0317 : BasePool := (.node gPool8p27_pool27Part0285
    gPool8p27_pool27Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0318 : BasePool := (.leaf ⟨((-5481, 450, -8358),
    (-7830, 3255, 5310), (2958, 9450, -1431)), 0, 2, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0319 : BasePool := (.leaf ⟨((2439, 6390, 7302), (3870,
    -7545, 5310), (8898, 1530, -4311)), 0, 2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0320 : BasePool := (.node gPool8p27_pool27Part0318
    gPool8p27_pool27Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0321 : BasePool := (.leaf ⟨((-855, -9330, 3510),
    (8922, 855, 4446), (-4446, 3510, 8247)), 0, 2, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0322 : BasePool := (.leaf ⟨((1305, -7830, -6090), (-9198,
    -3255, 2214), (-3714, 5310, -7623)), 0, 3, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0323 : BasePool := (.node gPool8p27_pool27Part0321
    gPool8p27_pool27Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0324 : BasePool := (.node gPool8p27_pool27Part0320
    gPool8p27_pool27Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0325 : BasePool := (.leaf ⟨((-8793, 4770,
    174), (-774, -1065, -9918), (-4710, -8730, 1305)), 0, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0326 : BasePool := (.leaf ⟨((2727, 2010, 9414),
    (8814, -4455, -1602), (3870, 8730, -2985)), 0, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0327 : BasePool := (.node gPool8p27_pool27Part0325
    gPool8p27_pool27Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0328 : BasePool := (.leaf ⟨((1431, 9450,
    -2958), (-5310, 3255, 7830), (8358, 450, 5481)), 0, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0329 : BasePool := (.leaf ⟨((-2295, -3930, 8910),
    (-9138, -2295, -3366), (3366, -8910, -3063)), 0, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0330 : BasePool := (.node gPool8p27_pool27Part0328
    gPool8p27_pool27Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0331 : BasePool := (.node gPool8p27_pool27Part0327
    gPool8p27_pool27Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0332 : BasePool := (.node gPool8p27_pool27Part0324
    gPool8p27_pool27Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0333 : BasePool := (.leaf ⟨((5145, 8370, 1890), (-5562,
    1575, 8166), (6534, -5250, 5463)), 0, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0334 : BasePool := (.leaf ⟨((9495, -2430, -2010), (-2358,
    -9705, 594), (-2094, -90, -9783)), 0, 3, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0335 : BasePool := (.node gPool8p27_pool27Part0333
    gPool8p27_pool27Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0336 : BasePool := (.leaf ⟨((3255, 6030, -7290), (-3078,
    -6615, -6846), (-8946, 4470, -297)), 0, 3, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0337 : BasePool := (.leaf ⟨((8247, 1530, 5454), (-2754,
    -7335, 6222), (4950, -6630, -5625)), 0, 3, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0338 : BasePool := (.node gPool8p27_pool27Part0336
    gPool8p27_pool27Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0339 : BasePool := (.node gPool8p27_pool27Part0335
    gPool8p27_pool27Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0340 : BasePool := (.leaf ⟨((-5193, -3090, 7974), (7626,
    -5895, 2682), (3870, 7470, 5415)), 0, 3,
    24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0341 : BasePool := (.leaf ⟨((-6873, -2610, -6786),
    (-3114,
    9495, -498), (6570, 1770, -7335)), 0, 3, 24,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0342 : BasePool := (.node gPool8p27_pool27Part0340
    gPool8p27_pool27Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0343 : BasePool := (.leaf ⟨((-8679, 4122, -2790), (-1422,
    3321, 9330), (4770, 8490, -2295)), 0, 4,
    1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0344 : BasePool := (.leaf ⟨((-1287, -9234, 3630), (-8550,
    -825, -5130), (5034, -3762, -7785)), 0, 4, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0345 : BasePool := (.node gPool8p27_pool27Part0343
    gPool8p27_pool27Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0346 : BasePool := (.node gPool8p27_pool27Part0342
    gPool8p27_pool27Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0347 : BasePool := (.node gPool8p27_pool27Part0339
    gPool8p27_pool27Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0348 : BasePool := (.node gPool8p27_pool27Part0332
    gPool8p27_pool27Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0349 : BasePool := (.leaf ⟨((-8169, -3258, -4770),
    (-5742,
    5481, 6090),
    (630, 7710, -6345)), 0, 4, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0350 : BasePool := (.leaf ⟨((-7305, 1890, 6570), (3654,
    -7047, 6090), (5778,
    6846, 4455)), 0, 4, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0351 : BasePool := (.node gPool8p27_pool27Part0349
    gPool8p27_pool27Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0352 : BasePool := (.leaf ⟨((1575, 5562, 8166), (-8370,
    5145, -1890),
    (-5250, -6534, 5463)), 0, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0353 : BasePool := (.leaf ⟨((8505, -1038, 5166), (4470,
    6615, -6030),
    (-2790, 7434, 6087)), 0, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0354 : BasePool := (.node gPool8p27_pool27Part0352
    gPool8p27_pool27Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0355 : BasePool := (.node gPool8p27_pool27Part0351
    gPool8p27_pool27Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0356 : BasePool := (.leaf ⟨((1305, 9006, 4158), (-6090,
    -2583, 7506), (7830, -3510, 5145)), 0, 5, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0357 : BasePool := (.leaf ⟨((3255, 1890, -9270), (-8550,
    -3609, -3738), (-4050, 9138, 441)), 0, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0358 : BasePool := (.node gPool8p27_pool27Part0356
    gPool8p27_pool27Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0359 : BasePool := (.leaf ⟨((-9495, -3090, -630),
    (-150, 2439, -9702), (3150, -9198, -2361)), 0, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0360 : BasePool := (.leaf ⟨((4455, 7818, -4374), (-930,
    -4455, -8910), (-8910, 4374, -1257)), 0, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0361 : BasePool := (.node gPool8p27_pool27Part0359
    gPool8p27_pool27Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0362 : BasePool := (.node gPool8p27_pool27Part0358
    gPool8p27_pool27Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0363 : BasePool := (.node gPool8p27_pool27Part0355
    gPool8p27_pool27Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0364 : BasePool := (.leaf ⟨((-2295,
    -8490, 4770), (9330, -3321, -1422), (2790, 4122, 8679)), 0, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0365 : BasePool := (.leaf ⟨((-585, 7146,
    -6978), (7470, 4953, 4446), (6630, -4950, -5625)), 0, 6, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0366 : BasePool := (.node gPool8p27_pool27Part0364
    gPool8p27_pool27Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0367 : BasePool := (.leaf ⟨((-7545,
    5310, 3870), (-1530, 4311, -8898), (-6390, -7302, -2439)), 0, 6, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0368 : BasePool := (.leaf ⟨((-205,
    -9940, -1120), (-1708, -1069, 9800), (-9856, 392, -1675)), 1, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0369 : BasePool := (.node gPool8p27_pool27Part0367
    gPool8p27_pool27Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0370 : BasePool := (.node gPool8p27_pool27Part0366
    gPool8p27_pool27Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0371 : BasePool := (.leaf ⟨((365, 9320, 3620), (9992,
    -469,
    200), (356, 3608, -9325)), 1, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0372 : BasePool := (.leaf ⟨((1805, 3440, -9220), (7472,
    5621, 3560), (6404, -7528, -1555)), 1, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0373 : BasePool := (.node gPool8p27_pool27Part0371
    gPool8p27_pool27Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0374 : BasePool := (.leaf ⟨((4235, 7880, -4480), (392,
    4781,
    8780), (9056, -3892, 1715)), 1, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0375 : BasePool := (.leaf ⟨((-9989,
    -452, 340), (340, -9605, -2780), (452, -2764, 9605)), 1, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0376 : BasePool := (.node gPool8p27_pool27Part0374
    gPool8p27_pool27Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0377 : BasePool := (.node gPool8p27_pool27Part0373
    gPool8p27_pool27Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0378 : BasePool := (.node gPool8p27_pool27Part0370
    gPool8p27_pool27Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0379 : BasePool := (.node gPool8p27_pool27Part0363
    gPool8p27_pool27Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0380 : BasePool := (.node gPool8p27_pool27Part0348
    gPool8p27_pool27Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0381 : BasePool := (.node gPool8p27_pool27Part0317
    gPool8p27_pool27Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0382 : BasePool := (.leaf ⟨((8341, -5312, -1520), (-640,
    1805, -9820), (5488, 8284, 1165)),
    1, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0383 : BasePool := (.leaf ⟨((3277, -9164, 2320), (9164,
    2477, -3160), (2320, 3160, 9205)), 1, 1,
    17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0384 : BasePool := (.node gPool8p27_pool27Part0382
    gPool8p27_pool27Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0385 : BasePool := (.leaf ⟨((5435, 7580, 3620), (5492,
    -6469, 5300), (6356, -892, -7675)), 1, 1,
    18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0386 : BasePool := (.leaf ⟨((-187, 9884, -1540), (-9716,
    187, 2380), (2380, 1540, 9595)), 1, 1, 19,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0387 : BasePool := (.node gPool8p27_pool27Part0385
    gPool8p27_pool27Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0388 : BasePool := (.node gPool8p27_pool27Part0384
    gPool8p27_pool27Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0389 : BasePool := (.leaf ⟨((-2387, -9716, 40), (5684,
    -1363, 8120), (-7880, 1960, 5845)),
    1, 1, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0390 : BasePool := (.leaf ⟨((8525, 620, -5200), (3436,
    6835,
    6448), (3952, -7280, 5611)), 1, 2, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0391 : BasePool := (.node gPool8p27_pool27Part0389
    gPool8p27_pool27Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0392 : BasePool := (.leaf ⟨((-4205, -8120, 4060), (-4984,
    -1675, -8512), (7588, -5600, -3341)), 1,
    2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0393 : BasePool := (.leaf ⟨((-5845, -7480, -3160),
    (-4904,
    6355, -5972), (6472, -1940, -7379)), 1, 2,
    3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0394 : BasePool := (.node gPool8p27_pool27Part0392
    gPool8p27_pool27Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0395 : BasePool := (.node gPool8p27_pool27Part0391
    gPool8p27_pool27Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0396 : BasePool := (.node gPool8p27_pool27Part0388
    gPool8p27_pool27Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0397 : BasePool := (.leaf ⟨((325, -6380, -7700), (9724,
    -1595, 1732), (-2332,
    -7540, 6149)), 1, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0398 : BasePool := (.leaf ⟨((725, -9880, 1400), (-9976,
    -685, 332), (-232, -1420,
    -9901)), 1, 2, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0399 : BasePool := (.node gPool8p27_pool27Part0397
    gPool8p27_pool27Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0400 : BasePool := (.leaf ⟨((2699, -3520, -8968), (8032,
    5965, 76), (5320, -7220,
    4435)), 1, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0401 : BasePool := (.leaf ⟨((-595, -8680, 4940), (-7096,
    -3115, -6328), (7028, -3880,
    -5971)), 1, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0402 : BasePool := (.node gPool8p27_pool27Part0400
    gPool8p27_pool27Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0403 : BasePool := (.node gPool8p27_pool27Part0399
    gPool8p27_pool27Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0404 : BasePool := (.leaf ⟨((3539, 9260, 1352), (-4652,
    2995, -8336),
    (-8120, 2320, 5365)), 1, 2, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0405 : BasePool := (.leaf ⟨((8525, 620, -5200), (-4756,
    5075, -7192), (2192,
    8600, 4619)), 1, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0406 : BasePool := (.node gPool8p27_pool27Part0404
    gPool8p27_pool27Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0407 : BasePool := (.leaf ⟨((6443, 3560, 6776), (6280,
    2605,
    -7340), (-4376,
    8980, -557)), 1, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0408 : BasePool := (.leaf ⟨((-1613, -1760, -9716),
    (-4640,
    -8555, 2320), (-8716,
    4880, 563)), 1, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0409 : BasePool := (.node gPool8p27_pool27Part0407
    gPool8p27_pool27Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0410 : BasePool := (.node gPool8p27_pool27Part0406
    gPool8p27_pool27Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0411 : BasePool := (.node gPool8p27_pool27Part0403
    gPool8p27_pool27Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0412 : BasePool := (.node gPool8p27_pool27Part0396
    gPool8p27_pool27Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0413 : BasePool := (.leaf ⟨((-7675, -5620, -3100),
    (-284, 5125, -8588), (6412, -6500, -4091)), 1, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0414 : BasePool := (.leaf ⟨((403, 9160, -4004),
    (-4360, -3445, -8320), (-8996, 2080, 3853)), 1, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0415 : BasePool := (.node gPool8p27_pool27Part0413
    gPool8p27_pool27Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0416 : BasePool := (.leaf ⟨((1141, 9880,
    -1088), (3112, 685, 9484), (9440, -1420, -2995)), 1, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0417 : BasePool := (.leaf ⟨((8261, 4220, -3748),
    (-5452, 7685, -3364), (1460, 4820, 8645)), 1, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0418 : BasePool := (.node gPool8p27_pool27Part0416
    gPool8p27_pool27Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0419 : BasePool := (.node gPool8p27_pool27Part0415
    gPool8p27_pool27Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0420 : BasePool := (.leaf ⟨((5995,
    4480, 6640), (-1856, 8845, -4292), (-7792, 1340, 6131)), 1, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0421 : BasePool := (.leaf ⟨((-8645, -980,
    -4940), (-1724, -8645, 4732), (-4732, 4940, 7301)), 1, 3, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0422 : BasePool := (.node gPool8p27_pool27Part0420
    gPool8p27_pool27Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0423 : BasePool := (.leaf ⟨((4147,
    5104, 7540), (-304, -8203, 5720), (9100, -2600, -3245)), 1, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0424 : BasePool := (.leaf ⟨((-3541, -1912,
    -9160), (8600, -4525, -2380), (-3688, -8716, 3245)), 1, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0425 : BasePool := (.node gPool8p27_pool27Part0423
    gPool8p27_pool27Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0426 : BasePool := (.node gPool8p27_pool27Part0422
    gPool8p27_pool27Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0427 : BasePool := (.node gPool8p27_pool27Part0419
    gPool8p27_pool27Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0428 : BasePool := (.leaf ⟨((-6061, -52, -7960), (-7540,
    3245, 5720), (2552, 9464, -2005)), 1, 4, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0429 : BasePool := (.leaf ⟨((365, -6520, 7580), (-6728,
    -5771, -4640), (7396, -4928, -4595)), 1, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0430 : BasePool := (.node gPool8p27_pool27Part0428
    gPool8p27_pool27Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0431 : BasePool := (.leaf ⟨((-2285, 8680, 4420), (-568,
    -4651, 8840), (9724, 1768, 1555)), 1, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0432 : BasePool := (.leaf ⟨((8491, 3112, -4280), (200,
    -8275, -5620), (-5288, 4684, -7085)), 1, 4, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0433 : BasePool := (.node gPool8p27_pool27Part0431
    gPool8p27_pool27Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0434 : BasePool := (.node gPool8p27_pool27Part0430
    gPool8p27_pool27Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0435 : BasePool := (.leaf ⟨((-7381, -3592, 5720), (-4760,
    -3245, -8180), (4792, -8756, 685)), 1, 4, 22,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0436 : BasePool := (.leaf ⟨((6637, 6184, -4220), (-3784,
    7637, 5240), (6460, -1880, 7405)), 1, 4, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0437 : BasePool := (.node gPool8p27_pool27Part0435
    gPool8p27_pool27Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0438 : BasePool := (.leaf ⟨((2245, 7756, 5908), (-5180,
    6085, -6020), (-8260, -1708, 5381)), 1, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0439 : BasePool := (.leaf ⟨((965, 9932, -724), (-4220,
    -251,
    -9068), (-9020, 1180, 4165)), 1, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0440 : BasePool := (.node gPool8p27_pool27Part0438
    gPool8p27_pool27Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0441 : BasePool := (.node gPool8p27_pool27Part0437
    gPool8p27_pool27Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0442 : BasePool := (.node gPool8p27_pool27Part0434
    gPool8p27_pool27Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0443 : BasePool := (.node gPool8p27_pool27Part0427
    gPool8p27_pool27Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0444 : BasePool := (.node gPool8p27_pool27Part0412
    gPool8p27_pool27Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0445 : BasePool := (.leaf ⟨((2885, 5732, 7676), (-8620,
    5051, -532), (-4180,
    -6460, 6395)), 1, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0446 : BasePool := (.leaf ⟨((7405, 6520, 1660), (-4040,
    6283, -6656), (-5380, 4256,
    7283)), 1, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0447 : BasePool := (.node gPool8p27_pool27Part0445
    gPool8p27_pool27Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0448 : BasePool := (.leaf ⟨((1675, 9856, -392), (-1120,
    -205, -9940), (-9800,
    1708, 1069)), 1, 5, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0449 : BasePool := (.leaf ⟨((9325, -356, -3608), (3620,
    365,
    9320), (-200, -9992,
    469)), 1, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0450 : BasePool := (.node gPool8p27_pool27Part0448
    gPool8p27_pool27Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0451 : BasePool := (.node gPool8p27_pool27Part0447
    gPool8p27_pool27Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0452 : BasePool := (.leaf ⟨((-9485, -3056, 892), (-2320,
    8555, 4640),
    (-2180, 4192, -8819)), 1, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0453 : BasePool := (.leaf ⟨((365, -5284, -8488), (7780,
    5485, -3080),
    (6280, -6488, 4309)), 1, 6, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0454 : BasePool := (.node gPool8p27_pool27Part0452
    gPool8p27_pool27Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0455 : BasePool := (.leaf ⟨((-2261, -6248, -7480), (7480,
    -6035,
    2780), (-6248, -4964, 6035)), 2, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0456 : BasePool := (.leaf ⟨((-3595, 9320, -560), (-2456,
    -365,
    9692), (9008, 3620, 2419)), 2, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0457 : BasePool := (.node gPool8p27_pool27Part0455
    gPool8p27_pool27Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0458 : BasePool := (.node gPool8p27_pool27Part0454
    gPool8p27_pool27Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0459 : BasePool := (.node gPool8p27_pool27Part0451
    gPool8p27_pool27Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0460 : BasePool := (.leaf ⟨((7979, 5720,
    -1928), (-1672, 5165, 8404), (5800, -6380, 5075)), 2, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0461 : BasePool := (.leaf ⟨((3653, 9260,
    -1004), (-6140, 3205, 7220), (7004, -2020, 6853)), 2, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0462 : BasePool := (.node gPool8p27_pool27Part0460
    gPool8p27_pool27Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0463 : BasePool := (.leaf ⟨((5261,
    -8260, -2048), (-7748, -5645, 2864), (-3520, 80, -9365)), 2, 3, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0464 : BasePool := (.leaf ⟨((-1925,
    8620, 4700), (-9244, -3205, 2092), (3308, -3940, 8581)), 2, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0465 : BasePool := (.node gPool8p27_pool27Part0463
    gPool8p27_pool27Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0466 : BasePool := (.node gPool8p27_pool27Part0462
    gPool8p27_pool27Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0467 : BasePool := (.leaf ⟨((-3205, -8620, 3940), (9244,
    -1925, 3308), (-2092, 4700, 8581)), 2, 3, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0468 : BasePool := (.leaf ⟨((6643, 3280, -6724), (3280,
    6805, 6560), (6724, -6560, 3443)), 2, 3, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0469 : BasePool := (.node gPool8p27_pool27Part0467
    gPool8p27_pool27Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0470 : BasePool := (.leaf ⟨((8845, 196, -4672), (-580,
    9965,
    -680), (4640, 872, 8821)), 2, 5, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0471 : BasePool := (.leaf ⟨((-4595,
    -836, -8848), (-8380, 3725, 4000), (2960, 9248, -2411)), 2, 5, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0472 : BasePool := (.node gPool8p27_pool27Part0470
    gPool8p27_pool27Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0473 : BasePool := (.node gPool8p27_pool27Part0469
    gPool8p27_pool27Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0474 : BasePool := (.node gPool8p27_pool27Part0466
    gPool8p27_pool27Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0475 : BasePool := (.node gPool8p27_pool27Part0459
    gPool8p27_pool27Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0476 : BasePool := (.leaf ⟨((3605, 8624, 3568), (-7280,
    205,
    6860), (5840, -5068, 6349)), 2, 6, 11,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0477 : BasePool := (.leaf ⟨((-3973, 8236, -4060), (-7036,
    -5573, -4420), (-5900, 1100, 8005)), 3, 1, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0478 : BasePool := (.node gPool8p27_pool27Part0476
    gPool8p27_pool27Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0479 : BasePool := (.leaf ⟨((781, -9892, -1280), (9380,
    1165, -3280), (3392, -944, 9365)), 3, 1, 19,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0480 : BasePool := (.leaf ⟨((-9365, 80, 3520), (2768,
    6349,
    7220), (-2176, 7732, -5965)), 3, 1, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0481 : BasePool := (.node gPool8p27_pool27Part0479
    gPool8p27_pool27Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0482 : BasePool := (.node gPool8p27_pool27Part0478
    gPool8p27_pool27Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0483 : BasePool := (.leaf ⟨((-7283, 4256, 5380), (6656,
    6283, 4040), (-1660, 6520, -7405)), 3, 1,
    24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0484 : BasePool := (.leaf ⟨((6587, -4700, -5884), (7340,
    5755, 3620), (1684, -6700, 7237)), 3, 2, 3,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0485 : BasePool := (.node gPool8p27_pool27Part0483
    gPool8p27_pool27Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0486 : BasePool := (.leaf ⟨((-3115, -9320, 1880), (-2104,
    2605, 9428), (-9272, 2540, -2771)), 3, 2,
    14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0487 : BasePool := (.leaf ⟨((-3781, -2540, -8908), (2108,
    -9605, 1844), (-9020, -1180, 4165)), 3, 2, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0488 : BasePool := (.node gPool8p27_pool27Part0486
    gPool8p27_pool27Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0489 : BasePool := (.node gPool8p27_pool27Part0485
    gPool8p27_pool27Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0490 : BasePool := (.node gPool8p27_pool27Part0482
    gPool8p27_pool27Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0491 : BasePool := (.leaf ⟨((8525, -620, -5200), (-3436,
    6835, -6448), (3952, 7280,
    5611)), 3, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0492 : BasePool := (.leaf ⟨((-9605, -2020, -1940), (1396,
    2555, -9572), (2428, -9460,
    -2171)), 3, 2, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0493 : BasePool := (.node gPool8p27_pool27Part0491
    gPool8p27_pool27Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0494 : BasePool := (.leaf ⟨((4997, 4204, 7580), (4796,
    5947,
    -6460), (-7220, 6860,
    955)), 3, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0495 : BasePool := (.leaf ⟨((-3149, 9332, -1760), (9460,
    3245, 280), (832, -1576, -9845)),
    3, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0496 : BasePool := (.node gPool8p27_pool27Part0494
    gPool8p27_pool27Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0497 : BasePool := (.node gPool8p27_pool27Part0493
    gPool8p27_pool27Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0498 : BasePool := (.leaf ⟨((3443, 7876, 5120), (4924,
    -6157, 6160), (8000, 400,
    -5995)), 3, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0499 : BasePool := (.leaf ⟨((3605, 304, -9328), (-2320,
    9715, -580), (9040, 2372, 3571)),
    3, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0500 : BasePool := (.node gPool8p27_pool27Part0498
    gPool8p27_pool27Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0501 : BasePool := (.leaf ⟨((-1285, -9716, 2012), (-9820,
    955, -1660), (1420, -2188,
    -9659)), 3, 5, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0502 : BasePool := (.leaf ⟨((-1805, -9220, -3440), (5380,
    -3853, 7504), (-8240, -496,
    5653)), 3, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0503 : BasePool := (.node gPool8p27_pool27Part0501
    gPool8p27_pool27Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0504 : BasePool := (.node gPool8p27_pool27Part0500
    gPool8p27_pool27Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0505 : BasePool := (.node gPool8p27_pool27Part0497
    gPool8p27_pool27Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0506 : BasePool := (.node gPool8p27_pool27Part0490
    gPool8p27_pool27Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0507 : BasePool := (.node gPool8p27_pool27Part0475
    gPool8p27_pool27Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0508 : BasePool := (.node gPool8p27_pool27Part0444
    gPool8p27_pool27Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0509 : BasePool := (.node gPool8p27_pool27Part0381
    gPool8p27_pool27Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p27_pool27Part0510 : BasePool := (.node gPool8p27_pool27Part0254
    gPool8p27_pool27Part0509)

/-- Generated certificate root. -/
noncomputable def pool27 : BasePool := gPool8p27_pool27Part0510

theorem pool27_ok : poolValid 23 29 dirs23 dirs29 pool27 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
