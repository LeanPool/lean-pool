/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p60 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool60` for the quad geo pool8p60 case. -/
noncomputable abbrev gPool8p60_pool60_part_0000 : BasePool := (.leaf ⟨((-1229, 428, -9920), (-8620,
    4915, 1280), (4928, 8704, -235)), 3, 1, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0001 : BasePool := (.leaf ⟨((7693, 1724, 6160), (-6076,
    -1043,
    7880), (2000, -9800, 245)), 3, 1, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0002 : BasePool := (.node gPool8p60_pool60_part_0000
    gPool8p60_pool60_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0003 : BasePool := (.leaf ⟨((8645, 4060, -2980), (4468,
    -3451,
    8260), (2324, -8468, -4795)), 3, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0004 : BasePool := (.leaf ⟨((2387, -8984, -3700), (-2216,
    -4213,
    8800), (-9460, -1280, -2995)), 3, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0005 : BasePool := (.node gPool8p60_pool60_part_0003
    gPool8p60_pool60_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0006 : BasePool := (.node gPool8p60_pool60_part_0002
    gPool8p60_pool60_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0007 : BasePool := (.leaf ⟨((4309, -8488, -3080),
    (-6280, -365, -7780), (6488, 5284, -5485)), 3, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0008 : BasePool := (.leaf ⟨((-811, -5048, 8600),
    (9640, -2605, -620), (2552, 8236, 5075)), 3, 1, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0009 : BasePool := (.node gPool8p60_pool60_part_0007
    gPool8p60_pool60_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0010 : BasePool := (.leaf ⟨((-563, 4880, 8716),
    (2320, 8555, -4640), (-9716, 1760, -1613)), 3, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0011 : BasePool := (.leaf ⟨((1747, -7960, -5804),
    (9800, 2005, 200), (1004, -5720, 8147)), 3, 2, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0012 : BasePool := (.node gPool8p60_pool60_part_0010
    gPool8p60_pool60_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0013 : BasePool := (.node gPool8p60_pool60_part_0009
    gPool8p60_pool60_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0014 : BasePool := (.node gPool8p60_pool60_part_0006
    gPool8p60_pool60_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0015 : BasePool := (.leaf ⟨((4235,
    4480, 7880), (9056, -1715, -3892), (-392, 8780, -4781)), 3, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0016 : BasePool := (.leaf ⟨((8845, -580,
    -4640), (196, 9965, -872), (4672, 680, 8821)), 3, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0017 : BasePool := (.node gPool8p60_pool60_part_0015
    gPool8p60_pool60_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0018 : BasePool := (.leaf ⟨((4717, 4040,
    -7844), (-7160, -3445, -6080), (-5156, 8480, 1267)), 3, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0019 : BasePool := (.leaf ⟨((-517, 7540,
    -6556), (-9820, -1595, -1060), (-1844, 6380, 7483)), 3, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0020 : BasePool := (.node gPool8p60_pool60_part_0018
    gPool8p60_pool60_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0021 : BasePool := (.node gPool8p60_pool60_part_0017
    gPool8p60_pool60_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0022 : BasePool := (.leaf ⟨((1709, -5300, 8312), (3212,
    8275, 4616), (-9320, 1880, 3115)), 3, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0023 : BasePool := (.leaf ⟨((8627, -3500, -3664), (-4180,
    -9005, -1240), (-2864, 2600, -9227)), 3, 2, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0024 : BasePool := (.node gPool8p60_pool60_part_0022
    gPool8p60_pool60_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0025 : BasePool := (.leaf ⟨((-3853, -6140, 6896), (-1540,
    7795, 6080), (-9104, 1280, -3947)), 3, 2, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0026 : BasePool := (.leaf ⟨((245, 7480, -6640), (-9656,
    -1555, -2108), (-2608, 6460, 7181)), 3, 2, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0027 : BasePool := (.node gPool8p60_pool60_part_0025
    gPool8p60_pool60_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0028 : BasePool := (.node gPool8p60_pool60_part_0024
    gPool8p60_pool60_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0029 : BasePool := (.node gPool8p60_pool60_part_0021
    gPool8p60_pool60_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0030 : BasePool := (.node gPool8p60_pool60_part_0014
    gPool8p60_pool60_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0031 : BasePool := (.leaf ⟨((-7085, -5620, -4280),
    (-4684,
    8275, -3112), (5288, -200,
    -8491)), 3, 2, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0032 : BasePool := (.leaf ⟨((-7675, -3620, 5300), (6356,
    -5435, 5492), (892, 7580,
    6469)), 3, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0033 : BasePool := (.node gPool8p60_pool60_part_0031
    gPool8p60_pool60_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0034 : BasePool := (.leaf ⟨((2605, 6920, -6740), (9496,
    -3115, 472), (-1772, -6520,
    -7379)), 3, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0035 : BasePool := (.leaf ⟨((-1453, -9800, -1396), (7720,
    -2005, 6040), (-6196, -200,
    7853)), 3, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0036 : BasePool := (.node gPool8p60_pool60_part_0034
    gPool8p60_pool60_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0037 : BasePool := (.node gPool8p60_pool60_part_0033
    gPool8p60_pool60_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0038 : BasePool := (.leaf ⟨((-725, 1880, -9800), (-9976,
    -365, 668),
    (-232, 9820, 1901)), 3, 3, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0039 : BasePool := (.leaf ⟨((4973, 6040, 6236), (8680,
    -3595, -3440), (164,
    7120, -7027)), 3, 3, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0040 : BasePool := (.node gPool8p60_pool60_part_0038
    gPool8p60_pool60_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0041 : BasePool := (.leaf ⟨((757, 8840, 4624), (8840,
    1555,
    -4420), (-4624,
    4420, -7693)), 3, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0042 : BasePool := (.leaf ⟨((-9523, -1100, 2864), (-2380,
    -3245, -9160), (1936,
    -9400, 2827)), 3, 3, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0043 : BasePool := (.node gPool8p60_pool60_part_0041
    gPool8p60_pool60_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0044 : BasePool := (.node gPool8p60_pool60_part_0040
    gPool8p60_pool60_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0045 : BasePool := (.node gPool8p60_pool60_part_0037
    gPool8p60_pool60_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0046 : BasePool := (.leaf ⟨((-1235, 4820, 8680), (-7316,
    -6355, 2488), (6712, -6040, 4309)), 3, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0047 : BasePool := (.leaf ⟨((-2555, -6820, -6860),
    (-6356,
    -4165, 6508), (-7292, 6020, -3269)), 3, 3, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0048 : BasePool := (.node gPool8p60_pool60_part_0046
    gPool8p60_pool60_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0049 : BasePool := (.leaf ⟨((1613, 7216, 6740),
    (-4816, -5387, 6920), (8620, -4360, 2605)), 3, 4, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0050 : BasePool := (.leaf ⟨((-4805, 3788, -7916),
    (-8540, 59, 5212), (2020, 9260, 3205)), 3, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0051 : BasePool := (.node gPool8p60_pool60_part_0049
    gPool8p60_pool60_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0052 : BasePool := (.node gPool8p60_pool60_part_0048
    gPool8p60_pool60_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0053 : BasePool := (.leaf ⟨((965, -3476,
    9332), (4220, 8635, 2780), (-9020, 3668, 2299)), 3, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0054 : BasePool := (.leaf ⟨((-955, 4564, 8852),
    (-7580, 5435, -3620), (-6460, -7052, 2939)), 3, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0055 : BasePool := (.node gPool8p60_pool60_part_0053
    gPool8p60_pool60_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0056 : BasePool := (.leaf ⟨((2005, 2552,
    -9464), (-7960, 6061, -52), (5720, 7540, 3245)), 3, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0057 : BasePool := (.leaf ⟨((-4595, -7396, -4928),
    (-7580, 365, 6520), (-4640, 6728, -5771)), 3, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0058 : BasePool := (.node gPool8p60_pool60_part_0056
    gPool8p60_pool60_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0059 : BasePool := (.node gPool8p60_pool60_part_0055
    gPool8p60_pool60_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0060 : BasePool := (.node gPool8p60_pool60_part_0052
    gPool8p60_pool60_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0061 : BasePool := (.node gPool8p60_pool60_part_0045
    gPool8p60_pool60_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0062 : BasePool := (.node gPool8p60_pool60_part_0030
    gPool8p60_pool60_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0063 : BasePool := (.leaf ⟨((1555, -8380, -5240), (2180,
    -4883, 8456), (-9640, -2456, 1067)), 3, 5, 6,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0064 : BasePool := (.leaf ⟨((7795, -6268, -224), (-6140,
    -7699, 1768), (-1280, -1240, -9845)), 3, 5, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0065 : BasePool := (.node gPool8p60_pool60_part_0063
    gPool8p60_pool60_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0066 : BasePool := (.leaf ⟨((-1555, -680, 9860), (7480,
    6443, 1624), (-6460, 7624, -493)), 3, 5, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0067 : BasePool := (.leaf ⟨((-3725, -1828, -9104),
    (-7900,
    5779, 2072), (4880, 7960, -3595)), 3, 5, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0068 : BasePool := (.node gPool8p60_pool60_part_0066
    gPool8p60_pool60_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0069 : BasePool := (.node gPool8p60_pool60_part_0065
    gPool8p60_pool60_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0070 : BasePool := (.leaf ⟨((4165, 1724, 8932), (2380,
    9275,
    -2900), (-8780, 3332, 3451)),
    3, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0071 : BasePool := (.leaf ⟨((-2005, 9352, 2936), (-6040,
    -3539, 7148), (7720, -340, 6355)), 3, 5,
    23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0072 : BasePool := (.node gPool8p60_pool60_part_0070
    gPool8p60_pool60_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0073 : BasePool := (.leaf ⟨((-2605, 1240, -9580), (4280,
    -8747, -2296), (-8660, -4696, 1747)),
    3, 5, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0074 : BasePool := (.leaf ⟨((-1555, -5720, 8060), (-5720,
    -6133, -5456), (8060, -5456, -2317)), 3,
    6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0075 : BasePool := (.node gPool8p60_pool60_part_0073
    gPool8p60_pool60_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0076 : BasePool := (.node gPool8p60_pool60_part_0072
    gPool8p60_pool60_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0077 : BasePool := (.node gPool8p60_pool60_part_0069
    gPool8p60_pool60_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0078 : BasePool := (.leaf ⟨((-2765, 1136, -9548), (-3920,
    -9205, 40), (-8780,
    3752, 2989)), 3, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0079 : BasePool := (.leaf ⟨((-9595, 2716, 812), (2380,
    9275,
    -2900), (-1540, -2588,
    -9541)), 3, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0080 : BasePool := (.node gPool8p60_pool60_part_0078
    gPool8p60_pool60_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0081 : BasePool := (.leaf ⟨((1525, 8144, 5608), (4880,
    -5555, 6740), (8600, 1708,
    -4819)), 3, 6, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0082 : BasePool := (.leaf ⟨((-4205, -1624, 8932), (-8680,
    -2165, -4480), (2660, -9632,
    -499)), 3, 6, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0083 : BasePool := (.node gPool8p60_pool60_part_0081
    gPool8p60_pool60_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0084 : BasePool := (.node gPool8p60_pool60_part_0080
    gPool8p60_pool60_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0085 : BasePool := (.leaf ⟨((-7885, -980, -6080), (5972,
    -3629, -7160),
    (-1504, -9272, 3445)), 4, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0086 : BasePool := (.leaf ⟨((-5365, -3920, 7480), (7888,
    -5491, 2780),
    (3016, 7388, 6035)), 4, 1, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0087 : BasePool := (.node gPool8p60_pool60_part_0085
    gPool8p60_pool60_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0088 : BasePool := (.leaf ⟨((-1421, 5372, -8320), (9860,
    1555, -680),
    (928, -8296, -5515)), 4, 1, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0089 : BasePool := (.leaf ⟨((2059, 1712, -9640), (-2320,
    -9485, -2180),
    (-9512, 2684, -1555)), 4, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0090 : BasePool := (.node gPool8p60_pool60_part_0088
    gPool8p60_pool60_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0091 : BasePool := (.node gPool8p60_pool60_part_0087
    gPool8p60_pool60_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0092 : BasePool := (.node gPool8p60_pool60_part_0084
    gPool8p60_pool60_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0093 : BasePool := (.node gPool8p60_pool60_part_0077
    gPool8p60_pool60_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0094 : BasePool := (.leaf ⟨((4819, -1708,
    8600), (6740, -5555, -4880), (5608, 8144, -1525)), 4, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0095 : BasePool := (.leaf ⟨((5771, 928, -8120),
    (8000, -2675, 5380), (-1672, -9596, -2285)), 4, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0096 : BasePool := (.node gPool8p60_pool60_part_0094
    gPool8p60_pool60_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0097 : BasePool := (.leaf ⟨((4907, -824,
    8680), (-3176, 9107, 2660), (-8120, -4060, 4205)), 4, 1, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0098 : BasePool := (.leaf ⟨((1019, -8708,
    -4820), (8980, -1285, 4220), (-4292, -4756, 7685)), 4, 1, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0099 : BasePool := (.node gPool8p60_pool60_part_0097
    gPool8p60_pool60_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0100 : BasePool := (.node gPool8p60_pool60_part_0096
    gPool8p60_pool60_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0101 : BasePool := (.leaf ⟨((-5779, -2072, 7900), (7960,
    -3595, 4880), (1828, 9104, 3725)), 4, 1, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0102 : BasePool := (.leaf ⟨((-8051, 4700, 3632), (-5468,
    -3475, -7624), (-2320, -8120, 5365)), 4, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0103 : BasePool := (.node gPool8p60_pool60_part_0101
    gPool8p60_pool60_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0104 : BasePool := (.leaf ⟨((5645, 580, -8240), (2236,
    -9715, 848), (-7952, -2320, -5611)), 4, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0105 : BasePool := (.leaf ⟨((-5491, 8260, 1312), (-5188,
    -4595, 7216), (6560, 3280, 6805)), 4, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0106 : BasePool := (.node gPool8p60_pool60_part_0104
    gPool8p60_pool60_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0107 : BasePool := (.node gPool8p60_pool60_part_0103
    gPool8p60_pool60_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0108 : BasePool := (.node gPool8p60_pool60_part_0100
    gPool8p60_pool60_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0109 : BasePool := (.leaf ⟨((4309, -8680, -2488), (-6712,
    -1235, -7316), (6040, 4820, -6355)), 4,
    2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0110 : BasePool := (.leaf ⟨((-7493, -1420, 6476), (-4700,
    -5755, -6700), (4676, -8060, 3643)), 4, 2,
    18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0111 : BasePool := (.node gPool8p60_pool60_part_0109
    gPool8p60_pool60_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0112 : BasePool := (.leaf ⟨((3947, -1280, -9104), (-6080,
    -7795, -1540), (-6896, 6140, -3853)),
    4, 2, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0113 : BasePool := (.leaf ⟨((-5387, -4360, -7216), (6920,
    2605, -6740), (4816, -8620, 1613)), 4,
    2, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0114 : BasePool := (.node gPool8p60_pool60_part_0112
    gPool8p60_pool60_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0115 : BasePool := (.node gPool8p60_pool60_part_0111
    gPool8p60_pool60_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0116 : BasePool := (.leaf ⟨((-5771, 5240, 6272), (6728,
    7405, 4), (-4640, 4220,
    -7795)), 4, 2, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0117 : BasePool := (.leaf ⟨((-5387, 8240, 1784), (-6800,
    -2995, -6700), (-4984, -4820,
    7213)), 4, 2, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0118 : BasePool := (.node gPool8p60_pool60_part_0116
    gPool8p60_pool60_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0119 : BasePool := (.leaf ⟨((629, -6560, 7528), (-8128,
    4045, 4204), (-5800,
    -6380, -5075)), 4, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0120 : BasePool := (.leaf ⟨((-3781, 3700, -8492), (-892,
    -9275, -3644), (-9220,
    -620, 3835)), 4, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0121 : BasePool := (.node gPool8p60_pool60_part_0119
    gPool8p60_pool60_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0122 : BasePool := (.node gPool8p60_pool60_part_0118
    gPool8p60_pool60_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0123 : BasePool := (.node gPool8p60_pool60_part_0115
    gPool8p60_pool60_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0124 : BasePool := (.node gPool8p60_pool60_part_0108
    gPool8p60_pool60_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0125 : BasePool := (.node gPool8p60_pool60_part_0093
    gPool8p60_pool60_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0126 : BasePool := (.node gPool8p60_pool60_part_0062
    gPool8p60_pool60_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0127 : BasePool := (.leaf ⟨((-4843,
    -1760, -8576), (-4640, -7795, 4220), (-7424, 6020, 2957)), 4, 3, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0128 : BasePool := (.leaf ⟨((2885, 4180,
    8620), (-7676, 6395, -532), (-5732, -6460, 5051)), 4, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0129 : BasePool := (.node gPool8p60_pool60_part_0127
    gPool8p60_pool60_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0130 : BasePool := (.leaf ⟨((5125,
    -8380, -1900), (7444, 5435, -3892), (4292, 580, 9019)), 4, 3, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0131 : BasePool := (.leaf ⟨((571, -9820,
    -1828), (2828, 1915, -9404), (9580, 20, 2885)), 4, 3, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0132 : BasePool := (.node gPool8p60_pool60_part_0130
    gPool8p60_pool60_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0133 : BasePool := (.node gPool8p60_pool60_part_0129
    gPool8p60_pool60_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0134 : BasePool := (.leaf ⟨((-2797, 1960, -9404), (-7160,
    -6955, 680), (-6404, 6920, 3347)), 4, 3, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0135 : BasePool := (.leaf ⟨((9611, -1880, -2048), (2152,
    365, 9764), (-1760, -9820, 755)), 4, 3, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0136 : BasePool := (.node gPool8p60_pool60_part_0134
    gPool8p60_pool60_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0137 : BasePool := (.leaf ⟨((7795, 224, -6268), (1280,
    -9845, 1240), (-6140, -1768, -7699)), 4, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0138 : BasePool := (.leaf ⟨((-2285, -568, -9724), (-8680,
    4651, 1768), (4420, 8840, -1555)), 4, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0139 : BasePool := (.node gPool8p60_pool60_part_0137
    gPool8p60_pool60_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0140 : BasePool := (.node gPool8p60_pool60_part_0136
    gPool8p60_pool60_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0141 : BasePool := (.node gPool8p60_pool60_part_0133
    gPool8p60_pool60_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0142 : BasePool := (.leaf ⟨((-7675, 6412, -284), (-3100,
    -4091, -8588), (-5620, -6500, 5125)), 4,
    5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0143 : BasePool := (.leaf ⟨((955, -9892, -1156), (9940,
    1019, -508), (620, -1100, 9925)), 4, 5, 16,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0144 : BasePool := (.node gPool8p60_pool60_part_0142
    gPool8p60_pool60_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0145 : BasePool := (.leaf ⟨((-5995, 4480, 6640), (8000,
    3763, 4684), (-400, 8116, -5837)), 4, 5, 23,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0146 : BasePool := (.leaf ⟨((-3595, 7120, 6040), (-3440,
    -7027, 6236), (8680, 164, 4973)), 4, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0147 : BasePool := (.node gPool8p60_pool60_part_0145
    gPool8p60_pool60_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0148 : BasePool := (.node gPool8p60_pool60_part_0144
    gPool8p60_pool60_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0149 : BasePool := (.leaf ⟨((965, 4684, 8788), (5380,
    -7675,
    3500), (8380, 4388, -3259)), 4, 6, 1,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0150 : BasePool := (.leaf ⟨((1165, -7108, 6944), (-580,
    6931, 7192), (-9920, -1240, 395)), 4, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0151 : BasePool := (.node gPool8p60_pool60_part_0149
    gPool8p60_pool60_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0152 : BasePool := (.leaf ⟨((6125, -824, -7868), (7880,
    -245, 6160), (-700, -9968, 499)), 4, 6, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0153 : BasePool := (.leaf ⟨((7795, -4144, -4708), (4880,
    8725, 400), (3940, -2608, 8819)), 4, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0154 : BasePool := (.node gPool8p60_pool60_part_0152
    gPool8p60_pool60_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0155 : BasePool := (.node gPool8p60_pool60_part_0151
    gPool8p60_pool60_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0156 : BasePool := (.node gPool8p60_pool60_part_0148
    gPool8p60_pool60_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0157 : BasePool := (.node gPool8p60_pool60_part_0141
    gPool8p60_pool60_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0158 : BasePool := (.leaf ⟨((7315, 4004, 5528), (6820,
    -3955, -6160), (-280, 8272,
    -5621)), 4, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0159 : BasePool := (.leaf ⟨((205, -1120, -9940), (-1120,
    9877, -1136), (9940, 1136, 77)),
    4, 6, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0160 : BasePool := (.node gPool8p60_pool60_part_0158
    gPool8p60_pool60_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0161 : BasePool := (.leaf ⟨((1421, 2320, 9628), (-928,
    9715,
    -2204), (-9860, -580, 1595)),
    4, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0162 : BasePool := (.leaf ⟨((7955, 580, -6040), (4220,
    -7685, 4820), (-4360, -6380, -6355)), 3, 0,
    6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0163 : BasePool := (.node gPool8p60_pool60_part_0161
    gPool8p60_pool60_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0164 : BasePool := (.node gPool8p60_pool60_part_0160
    gPool8p60_pool60_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0165 : BasePool := (.leaf ⟨((-9965, -680, 580), (680,
    -1555,
    9860), (-580, 9860, 1595)),
    1, 0, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0166 : BasePool := (.leaf ⟨((-4311, 2010, -8802), (-7710,
    -5895, 2430), (-4698, 7830, 4089)), 0, 3,
    6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0167 : BasePool := (.node gPool8p60_pool60_part_0165
    gPool8p60_pool60_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0168 : BasePool := (.leaf ⟨((3255, 3078, -8946), (6030,
    6615, 4470), (7290, -6846, 297)), 0, 5,
    8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0169 : BasePool := (.leaf ⟨((685, 8180, -5720), (-1420,
    5755, 8060), (9880, 260, 1555)), 3, 0, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0170 : BasePool := (.node gPool8p60_pool60_part_0168
    gPool8p60_pool60_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0171 : BasePool := (.node gPool8p60_pool60_part_0167
    gPool8p60_pool60_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0172 : BasePool := (.node gPool8p60_pool60_part_0164
    gPool8p60_pool60_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0173 : BasePool := (.leaf ⟨((-7545, -2610, 6030), (1926,
    -9657, -1770), (6282, -174, 7785)),
    0, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0174 : BasePool := (.leaf ⟨((5625, 4950, -6630), (-4446,
    -4953, -7470), (-6978, 7146, -585)), 0, 1,
    9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0175 : BasePool := (.node gPool8p60_pool60_part_0173
    gPool8p60_pool60_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0176 : BasePool := (.leaf ⟨((1305, -6090, 7830), (3714,
    7623, 5310), (-9198, 2214, 3255)), 0, 4,
    2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0177 : BasePool := (.leaf ⟨((5895, 6306, -5058), (4710,
    -7767, -4194), (-6570, 90, -7545)), 0, 6, 21,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0178 : BasePool := (.node gPool8p60_pool60_part_0176
    gPool8p60_pool60_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0179 : BasePool := (.node gPool8p60_pool60_part_0175
    gPool8p60_pool60_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0180 : BasePool := (.leaf ⟨((-8429, 328, 5380), (-440,
    -9995, -80), (5372, -304, 8435)), 1,
    1, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0181 : BasePool := (.leaf ⟨((2125, 6700, 7120), (-9772,
    1229, 1760), (304, -7328, 6805)), 1, 1, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0182 : BasePool := (.node gPool8p60_pool60_part_0180
    gPool8p60_pool60_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0183 : BasePool := (.leaf ⟨((2245, 8260, -5180), (-5908,
    5381, 6020), (7756, 1708, 6085)), 1, 1, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0184 : BasePool := (.leaf ⟨((6587, 4700, -5884), (-7340,
    5755, -3620), (1684, 6700, 7237)), 1, 2, 20,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0185 : BasePool := (.node gPool8p60_pool60_part_0183
    gPool8p60_pool60_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0186 : BasePool := (.node gPool8p60_pool60_part_0182
    gPool8p60_pool60_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0187 : BasePool := (.node gPool8p60_pool60_part_0179
    gPool8p60_pool60_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0188 : BasePool := (.node gPool8p60_pool60_part_0172
    gPool8p60_pool60_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0189 : BasePool := (.node gPool8p60_pool60_part_0157
    gPool8p60_pool60_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0190 : BasePool := (.leaf ⟨((-9709, -700, 2312), (-1412,
    -6125,
    -7784), (1960, -7880, 5845)), 1, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0191 : BasePool := (.leaf ⟨((3451, 4060, -8468), (4468,
    -8645,
    -2324), (-8260, -2980, -4795)), 1, 3, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0192 : BasePool := (.node gPool8p60_pool60_part_0190
    gPool8p60_pool60_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0193 : BasePool := (.leaf ⟨((3851, 8240, -4168), (1168,
    4045, 9076), (9160, -3980, 595)), 1, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0194 : BasePool := (.leaf ⟨((-9715, -2320, -580), (304,
    -3605,
    9328), (-2372, 9040, 3571)), 1, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0195 : BasePool := (.node gPool8p60_pool60_part_0193
    gPool8p60_pool60_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0196 : BasePool := (.node gPool8p60_pool60_part_0192
    gPool8p60_pool60_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0197 : BasePool := (.leaf ⟨((4165, 6820, -6020),
    (6356, 2555, 7292), (6508, -6860, -3269)), 1, 3, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0198 : BasePool := (.leaf ⟨((-8917, -4360, 1256),
    (-3160, 7955, 5180), (-3256, 4220, -8467)), 1, 3, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0199 : BasePool := (.node gPool8p60_pool60_part_0197
    gPool8p60_pool60_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0200 : BasePool := (.leaf ⟨((-4499, 8932,
    280), (-8540, -4205, -3080), (-2632, -1624, 9515)), 1, 4, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0201 : BasePool := (.leaf ⟨((-7955, 5992,
    -956), (-6040, -7669, 2192), (580, 2320, 9715)), 1, 6, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0202 : BasePool := (.node gPool8p60_pool60_part_0200
    gPool8p60_pool60_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0203 : BasePool := (.node gPool8p60_pool60_part_0199
    gPool8p60_pool60_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0204 : BasePool := (.node gPool8p60_pool60_part_0196
    gPool8p60_pool60_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0205 : BasePool := (.leaf ⟨((-5333, 7256, 4360), (8056,
    5933, -20), (-2600, 3500, -9005)), 3, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0206 : BasePool := (.leaf ⟨((-5741, -5788, 5800), (4700,
    3475, 8120), (-6712, 7384, 725)), 3, 1, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0207 : BasePool := (.node gPool8p60_pool60_part_0205
    gPool8p60_pool60_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0208 : BasePool := (.leaf ⟨((77, 8236, -5680), (8236,
    -3277,
    -4640), (-5680, -4640, -6805)), 3, 1, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0209 : BasePool := (.leaf ⟨((1723, -9820, -836), (620,
    955,
    -9940), (9836, 1660, 773)), 3, 2, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0210 : BasePool := (.node gPool8p60_pool60_part_0208
    gPool8p60_pool60_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0211 : BasePool := (.node gPool8p60_pool60_part_0207
    gPool8p60_pool60_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0212 : BasePool := (.leaf ⟨((1165, -3280, -9380), (944,
    -9365, 3392), (-9892, -1280, -781)), 3, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0213 : BasePool := (.leaf ⟨((-4843, -4640, 7424), (-8480,
    4595, -2660), (-2176, -7580, -6157)), 3, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0214 : BasePool := (.node gPool8p60_pool60_part_0212
    gPool8p60_pool60_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0215 : BasePool := (.leaf ⟨((2995, 6800, 6700), (-8240,
    5387, -1784), (-4820, -4984, 7213)), 3, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0216 : BasePool := (.leaf ⟨((4885, -8032, 3424), (8480,
    5299, 332), (-2080, 2740, 9395)), 3, 5, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0217 : BasePool := (.node gPool8p60_pool60_part_0215
    gPool8p60_pool60_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0218 : BasePool := (.node gPool8p60_pool60_part_0214
    gPool8p60_pool60_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0219 : BasePool := (.node gPool8p60_pool60_part_0211
    gPool8p60_pool60_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0220 : BasePool := (.node gPool8p60_pool60_part_0204
    gPool8p60_pool60_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0221 : BasePool := (.leaf ⟨((3595, 872, -9296), (-6040,
    -7379, -3028), (-7120, 6700,
    -2125)), 3, 6, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0222 : BasePool := (.leaf ⟨((1805, 3364, 9248), (2780,
    8845,
    -3760), (-9440, 3248, 661)),
    3, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0223 : BasePool := (.node gPool8p60_pool60_part_0221
    gPool8p60_pool60_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0224 : BasePool := (.leaf ⟨((563, 2320, -9716), (4880,
    -8555, -1760), (-8716, -4640,
    -1613)), 4, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0225 : BasePool := (.leaf ⟨((4165, -6820, 6020), (-6356,
    2555, 7292), (-6508, -6860,
    -3269)), 4, 2, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0226 : BasePool := (.node gPool8p60_pool60_part_0224
    gPool8p60_pool60_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0227 : BasePool := (.node gPool8p60_pool60_part_0223
    gPool8p60_pool60_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0228 : BasePool := (.leaf ⟨((-7237, -6740, 1516), (580,
    1595, 9860),
    (-6884, 7220, -763)), 4, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0229 : BasePool := (.leaf ⟨((-6413, -7300, 2384), (-4220,
    755, -9040), (6416,
    -6800, -3563)), 4, 3, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0230 : BasePool := (.node gPool8p60_pool60_part_0228
    gPool8p60_pool60_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0231 : BasePool := (.leaf ⟨((-8635, 4756, 1708), (-5020,
    -7685, -3980),
    (-580, -4292, 9019)), 4, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0232 : BasePool := (.leaf ⟨((-8845, 2320, 4060), (4640,
    3277, 8236), (580,
    9164, -3973)), 4, 5, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0233 : BasePool := (.node gPool8p60_pool60_part_0231
    gPool8p60_pool60_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0234 : BasePool := (.node gPool8p60_pool60_part_0230
    gPool8p60_pool60_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0235 : BasePool := (.node gPool8p60_pool60_part_0227
    gPool8p60_pool60_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0236 : BasePool := (.leaf ⟨((-8275, -200, 5620), (-1880,
    -9325, -3100), (5300, -3620, 7675)), 4, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0237 : BasePool := (.leaf ⟨((2827, 4880, -8264), (-5680,
    7795,
    2660), (7736, 3940, 4973)), 3, 2, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0238 : BasePool := (.node gPool8p60_pool60_part_0236
    gPool8p60_pool60_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0239 : BasePool := (.leaf ⟨((-8005, -596, -5972), (-5380,
    5125,
    6700), (2660, 8572, -4421)), 4, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0240 : BasePool := (.leaf ⟨((1595, -8236, -5452), (6380,
    5075, -5800),
    (7540, -2552, 6061)), 1, 6, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0241 : BasePool := (.node gPool8p60_pool60_part_0239
    gPool8p60_pool60_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0242 : BasePool := (.node gPool8p60_pool60_part_0238
    gPool8p60_pool60_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0243 : BasePool := (.leaf ⟨((-4595, 8480, 2660), (3280,
    -1165, 9380), (8260, 5180, -2245)), 4, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0244 : BasePool := (.leaf ⟨((-6035, -7720, 2020), (-2264,
    4085,
    8848), (-7652, 4880, -4211)), 3, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0245 : BasePool := (.node gPool8p60_pool60_part_0243
    gPool8p60_pool60_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0246 : BasePool := (.leaf ⟨((8275, -3532, -4376), (-5300,
    -7501, -3968), (-1880, 5600, -8075)), 3, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0247 : BasePool := (.leaf ⟨((5125, 3380, -7900), (7844,
    1915,
    5908), (3508, -9220, -1669)), 4, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0248 : BasePool := (.node gPool8p60_pool60_part_0246
    gPool8p60_pool60_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0249 : BasePool := (.node gPool8p60_pool60_part_0245
    gPool8p60_pool60_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0250 : BasePool := (.node gPool8p60_pool60_part_0242
    gPool8p60_pool60_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0251 : BasePool := (.node gPool8p60_pool60_part_0235
    gPool8p60_pool60_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0252 : BasePool := (.node gPool8p60_pool60_part_0220
    gPool8p60_pool60_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0253 : BasePool := (.node gPool8p60_pool60_part_0189
    gPool8p60_pool60_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0254 : BasePool := (.node gPool8p60_pool60_part_0126
    gPool8p60_pool60_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0255 : BasePool := (.leaf ⟨((-3289, -9430, -598), (-5750,
    1495, 8050), (-7498, 2990, -5911)), 1, 3, 0,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0256 : BasePool := (.leaf ⟨((-4025, 1334, -9062), (-5750,
    7337, 3634), (7130, 6670, -2185)), 3, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0257 : BasePool := (.node gPool8p60_pool60_part_0255
    gPool8p60_pool60_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0258 : BasePool := (.leaf ⟨((-1165, 8480, 5180), (3280,
    -4595, 8260), (9380, 2660, -2245)), 1, 0, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0259 : BasePool := (.leaf ⟨((-8525, -1100, -5120), (620,
    -9925, 1100), (-5200, 620, 8525)), 1, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0260 : BasePool := (.node gPool8p60_pool60_part_0258
    gPool8p60_pool60_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0261 : BasePool := (.node gPool8p60_pool60_part_0257
    gPool8p60_pool60_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0262 : BasePool := (.leaf ⟨((4411, 4540, -7748), (-52,
    8645,
    5036), (8980, -2180, 3835)), 1, 3, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0263 : BasePool := (.leaf ⟨((4147, 5104, 7540), (-9104,
    2197, 3520), (140, -8320, 5555)), 1, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0264 : BasePool := (.node gPool8p60_pool60_part_0262
    gPool8p60_pool60_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0265 : BasePool := (.leaf ⟨((-1595, 6740, -7220), (9628,
    -571, -2660), (-2204, -7372, -6395)), 3, 1, 7,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0266 : BasePool := (.leaf ⟨((-3115, 2104, -9272), (-9320,
    -2605, 2540), (-1880, 9428, 2771)), 4, 6, 18,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0267 : BasePool := (.node gPool8p60_pool60_part_0265
    gPool8p60_pool60_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0268 : BasePool := (.node gPool8p60_pool60_part_0264
    gPool8p60_pool60_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0269 : BasePool := (.node gPool8p60_pool60_part_0261
    gPool8p60_pool60_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0270 : BasePool := (.leaf ⟨((7245, 6624, 1932), (-5520,
    7245, -4140), (-4140, 1932,
    8901)), 0, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0271 : BasePool := (.leaf ⟨((-5543, -7774, -2990), (2990,
    1495, -9430), (7774, -6118,
    1495)), 3, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0272 : BasePool := (.node gPool8p60_pool60_part_0270
    gPool8p60_pool60_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0273 : BasePool := (.leaf ⟨((1081, 1058, -9890), (5842,
    -8119, -230), (-8050, -5750,
    -1495)), 3, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0274 : BasePool := (.leaf ⟨((7795, 4220, -4640), (5020,
    -8635, 580), (-3760, -2780,
    -8845)), 3, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0275 : BasePool := (.node gPool8p60_pool60_part_0273
    gPool8p60_pool60_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0276 : BasePool := (.node gPool8p60_pool60_part_0272
    gPool8p60_pool60_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0277 : BasePool := (.leaf ⟨((-5555, 7340, 3920), (-140,
    -4795, 8780),
    (8320, 4820, 2765)), 4, 0, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0278 : BasePool := (.leaf ⟨((-9225, 2202, -3186), (3630,
    7785, -5130), (1350,
    -5886, -7977)), 0, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0279 : BasePool := (.node gPool8p60_pool60_part_0277
    gPool8p60_pool60_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0280 : BasePool := (.leaf ⟨((-7623, -6330, -1386), (4386,
    -3465, -8298),
    (4770, -6930, 5415)), 0, 3, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0281 : BasePool := (.leaf ⟨((-2985, -9414, 1602), (-3870,
    2727, 8814),
    (-8730, 2010, -4455)), 0, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0282 : BasePool := (.node gPool8p60_pool60_part_0280
    gPool8p60_pool60_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0283 : BasePool := (.node gPool8p60_pool60_part_0279
    gPool8p60_pool60_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0284 : BasePool := (.node gPool8p60_pool60_part_0276
    gPool8p60_pool60_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0285 : BasePool := (.node gPool8p60_pool60_part_0269
    gPool8p60_pool60_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0286 : BasePool := (.leaf ⟨((3255, -8550,
    4050), (1890, -3609, -9138), (9270, 3738, 441)), 0, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0287 : BasePool := (.leaf ⟨((-5653, 3440, -7504),
    (-8240, -1805, 5380), (496, 9220, 3853)), 1, 2, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0288 : BasePool := (.node gPool8p60_pool60_part_0286
    gPool8p60_pool60_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0289 : BasePool := (.leaf ⟨((5677, 5036, 6520),
    (8236, -3277, -4640), (-200, 8000, -6005)), 3, 1, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0290 : BasePool := (.leaf ⟨((3731, 9160, 1508),
    (-9208, 3445, 1856), (1180, -2080, 9715)), 3, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0291 : BasePool := (.node gPool8p60_pool60_part_0289
    gPool8p60_pool60_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0292 : BasePool := (.node gPool8p60_pool60_part_0288
    gPool8p60_pool60_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0293 : BasePool := (.leaf ⟨((6355, 6380,
    4360), (7724, -5075, -3832), (-232, 5800, -8149)), 3, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0294 : BasePool := (.leaf ⟨((4795, -8260, 2980),
    (-140, 3323, 9436), (-8780, -4564, 1477)), 3, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0295 : BasePool := (.node gPool8p60_pool60_part_0293
    gPool8p60_pool60_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0296 : BasePool := (.leaf ⟨((-7315, -4316,
    -5288), (-2020, -6035, 7720), (-6520, 6712, 3541)), 4, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0297 : BasePool := (.leaf ⟨((7675, 5852,
    2636), (5300, -3461, -7748), (-3620, 7340, -5755)), 4, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0298 : BasePool := (.node gPool8p60_pool60_part_0296
    gPool8p60_pool60_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0299 : BasePool := (.node gPool8p60_pool60_part_0295
    gPool8p60_pool60_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0300 : BasePool := (.node gPool8p60_pool60_part_0292
    gPool8p60_pool60_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0301 : BasePool := (.leaf ⟨((-7015, 6670, 2530), (-230,
    3335, -9430), (-7130, -6670, -2185)), 4, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0302 : BasePool := (.leaf ⟨((955, -9820, 1660), (7580,
    -365,
    -6520), (6460, 1880, 7405)), 3, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0303 : BasePool := (.node gPool8p60_pool60_part_0301
    gPool8p60_pool60_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0304 : BasePool := (.leaf ⟨((3225, -630, -9450), (7938,
    5625, 2334), (5166, -8250, 2313)), 0, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0305 : BasePool := (.leaf ⟨((-9705, -1386, 1998), (-1890,
    -873, -9786), (1530, -9870, 585)), 0, 6, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0306 : BasePool := (.node gPool8p60_pool60_part_0304
    gPool8p60_pool60_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0307 : BasePool := (.node gPool8p60_pool60_part_0303
    gPool8p60_pool60_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0308 : BasePool := (.leaf ⟨((7785, 5130, -3630), (5886,
    -7977, 1350), (-2202, -3186, -9225)), 0, 1, 4,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0309 : BasePool := (.leaf ⟨((-7785, 5130, -3630), (3762,
    -825, -9234), (-5034, -8550, -1287)), 0, 2, 5,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0310 : BasePool := (.node gPool8p60_pool60_part_0308
    gPool8p60_pool60_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0311 : BasePool := (.leaf ⟨((5125, 8380, 1900), (-7444,
    5435, -3892), (-4292, 580, 9019)), 1, 2, 22,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0312 : BasePool := (.leaf ⟨((395, -4960, -8680), (3968,
    8051, -4420), (9176, -3268, 2285)), 1, 4, 19,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0313 : BasePool := (.node gPool8p60_pool60_part_0311
    gPool8p60_pool60_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0314 : BasePool := (.node gPool8p60_pool60_part_0310
    gPool8p60_pool60_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0315 : BasePool := (.node gPool8p60_pool60_part_0307
    gPool8p60_pool60_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0316 : BasePool := (.node gPool8p60_pool60_part_0300
    gPool8p60_pool60_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0317 : BasePool := (.node gPool8p60_pool60_part_0285
    gPool8p60_pool60_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0318 : BasePool := (.leaf ⟨((-2885, 9580, -20), (1828,
    571,
    9820),
    (9404, 2828, -1915)), 1, 4, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0319 : BasePool := (.leaf ⟨((2555, -4060, -8780), (-8468,
    3451, -4060),
    (4676, 8468, -2555)), 2, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0320 : BasePool := (.node gPool8p60_pool60_part_0318
    gPool8p60_pool60_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0321 : BasePool := (.leaf ⟨((-725, 5800, 8120), (4808,
    -6931, 5380),
    (8744, 4292, -2285)), 2, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0322 : BasePool := (.leaf ⟨((1901, -232, 9820), (-9800,
    -725, 1880), (668,
    -9976, -365)), 2, 1, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0323 : BasePool := (.node gPool8p60_pool60_part_0321
    gPool8p60_pool60_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0324 : BasePool := (.node gPool8p60_pool60_part_0320
    gPool8p60_pool60_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0325 : BasePool := (.leaf ⟨((1163, 584, -9920), (4616,
    8813,
    1060),
    (8800, -4700, 755)), 2, 1, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0326 : BasePool := (.leaf ⟨((-8909, -812, -4480), (3500,
    5075, -7880), (2912,
    -8584, -4235)), 2, 1, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0327 : BasePool := (.node gPool8p60_pool60_part_0325
    gPool8p60_pool60_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0328 : BasePool := (.leaf ⟨((-6955, -5320, 4840), (-2584,
    -4435, -8588),
    (6712, -7220, 1709)), 2, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0329 : BasePool := (.leaf ⟨((-6349, -7168, -2900),
    (-5600,
    1675, 8120),
    (-5332, 6776, -5075)), 2, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0330 : BasePool := (.node gPool8p60_pool60_part_0328
    gPool8p60_pool60_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0331 : BasePool := (.node gPool8p60_pool60_part_0327
    gPool8p60_pool60_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0332 : BasePool := (.node gPool8p60_pool60_part_0324
    gPool8p60_pool60_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0333 : BasePool := (.leaf ⟨((9205, 3160, -2320),
    (-3160, 2477, -9164), (-2320, 9164, 3277)), 2, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0334 : BasePool := (.leaf ⟨((1555, -9412, 3016), (260,
    3091, 9512), (-9880, -1400, 725)), 3, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0335 : BasePool := (.node gPool8p60_pool60_part_0333
    gPool8p60_pool60_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0336 : BasePool := (.leaf ⟨((6835, -5104, -5228), (7280,
    5365, 4280), (620, -6728, 7379)), 3, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0337 : BasePool := (.leaf ⟨((1595, -2204, -9628), (7220,
    -6395,
    2660), (-6740, -7372, 571)), 3, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0338 : BasePool := (.node gPool8p60_pool60_part_0336
    gPool8p60_pool60_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0339 : BasePool := (.node gPool8p60_pool60_part_0335
    gPool8p60_pool60_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0340 : BasePool := (.leaf ⟨((-3445, 9160, -2080),
    (-4360, 403, 8996), (8320, 4004, 3853)), 3, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0341 : BasePool := (.leaf ⟨((8315, 1420, 5380), (-5116,
    5755, 6388), (-2188, -8060, 5509)), 4, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0342 : BasePool := (.node gPool8p60_pool60_part_0340
    gPool8p60_pool60_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0343 : BasePool := (.leaf ⟨((-4045, -6128, 6796),
    (-9040, 3829, -1928), (-1420, -6920, -7085)), 4, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0344 : BasePool := (.leaf ⟨((5075, 4756, -7192),
    (6380, -7685, -580), (-5800, -4292, -6931)), 3, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0345 : BasePool := (.node gPool8p60_pool60_part_0343
    gPool8p60_pool60_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0346 : BasePool := (.node gPool8p60_pool60_part_0342
    gPool8p60_pool60_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0347 : BasePool := (.node gPool8p60_pool60_part_0339
    gPool8p60_pool60_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0348 : BasePool := (.node gPool8p60_pool60_part_0332
    gPool8p60_pool60_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0349 : BasePool := (.leaf ⟨((-9677, -2540, 64), (-620,
    2605,
    9640), (-2464, 9320, -2677)), 1, 2, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0350 : BasePool := (.leaf ⟨((-5365, -5104, -6728), (2320,
    -8555, 4640), (-8120, 928, 5771)), 2, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0351 : BasePool := (.node gPool8p60_pool60_part_0349
    gPool8p60_pool60_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0352 : BasePool := (.leaf ⟨((-7335, 6786, -498), (6570,
    6873, -3114), (-1770, -2610, -9495)), 0, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0353 : BasePool := (.leaf ⟨((-4805, 2020, 8540), (-7916,
    3205, -5212), (-3788, -9260, 59)), 2, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0354 : BasePool := (.node gPool8p60_pool60_part_0352
    gPool8p60_pool60_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0355 : BasePool := (.node gPool8p60_pool60_part_0351
    gPool8p60_pool60_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0356 : BasePool := (.leaf ⟨((-8793, -2526, -4050), (4470,
    -7335, -5130), (-1674, -6318, 7575)), 0, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0357 : BasePool := (.leaf ⟨((-6523, -580, -7564), (7540,
    -1595, -6380), (-836, -9860, 1477)), 1, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0358 : BasePool := (.node gPool8p60_pool60_part_0356
    gPool8p60_pool60_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0359 : BasePool := (.leaf ⟨((-8813, -4700, -584), (1060,
    -755, -9920), (4616, -8800, 1163)), 1, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0360 : BasePool := (.leaf ⟨((8627, 3500, -3664), (4180,
    -9005, 1240), (-2864, -2600, -9227)), 1, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0361 : BasePool := (.node gPool8p60_pool60_part_0359
    gPool8p60_pool60_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0362 : BasePool := (.node gPool8p60_pool60_part_0358
    gPool8p60_pool60_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0363 : BasePool := (.node gPool8p60_pool60_part_0355
    gPool8p60_pool60_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0364 : BasePool := (.leaf ⟨((-245, -5840, -8120), (8848,
    3661, -2900), (4664, -7252, 5075)),
    1, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0365 : BasePool := (.leaf ⟨((4795, 6940, 5380), (7340,
    197,
    -6796), (-4820, 7204, -4997)), 1, 6, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0366 : BasePool := (.node gPool8p60_pool60_part_0364
    gPool8p60_pool60_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0367 : BasePool := (.leaf ⟨((389, 9860, -1652), (5452,
    -1595, -8236), (-8380, -580, -5435)), 2, 3,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0368 : BasePool := (.leaf ⟨((-9083, -3244, -2660), (-356,
    6917, -7220), (4180, -6460, -6395)), 3, 1, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0369 : BasePool := (.node gPool8p60_pool60_part_0367
    gPool8p60_pool60_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0370 : BasePool := (.node gPool8p60_pool60_part_0366
    gPool8p60_pool60_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0371 : BasePool := (.leaf ⟨((4595, -4640, 7580), (-4928,
    5771, 6520), (-7396, -6728, 365)),
    3, 1, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0372 : BasePool := (.leaf ⟨((-4205, -7336, -5348), (8120,
    -5675, 1400), (-4060, -3752, 8339)), 3,
    5, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0373 : BasePool := (.node gPool8p60_pool60_part_0371
    gPool8p60_pool60_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0374 : BasePool := (.leaf ⟨((-3335, 5474, 7682), (-6670,
    4393, -6026), (-6670, -7130, 2185)),
    4, 5, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0375 : BasePool := (.leaf ⟨((-5365, 5104, 6728), (-2320,
    -8555, 4640), (8120, 928, 5771)), 3, 6, 1,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0376 : BasePool := (.node gPool8p60_pool60_part_0374
    gPool8p60_pool60_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0377 : BasePool := (.node gPool8p60_pool60_part_0373
    gPool8p60_pool60_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0378 : BasePool := (.node gPool8p60_pool60_part_0370
    gPool8p60_pool60_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0379 : BasePool := (.node gPool8p60_pool60_part_0363
    gPool8p60_pool60_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0380 : BasePool := (.node gPool8p60_pool60_part_0348
    gPool8p60_pool60_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0381 : BasePool := (.node gPool8p60_pool60_part_0317
    gPool8p60_pool60_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0382 : BasePool := (.leaf ⟨((-4393, -5474, 7130), (-6670,
    -3335, -6670), (6026, -7682, -2185)), 3, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0383 : BasePool := (.leaf ⟨((-2059, 7888, -5800), (2320,
    -5365, -8120), (-9512, -3016, -725)), 3, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0384 : BasePool := (.node gPool8p60_pool60_part_0382
    gPool8p60_pool60_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0385 : BasePool := (.leaf ⟨((-1595, 7540, -6380),
    (-6740, -5555, -4880), (-7220, 3520, 5965)), 1, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0386 : BasePool := (.leaf ⟨((-2005, 6040, -7720),
    (7960, -3595, -4880), (-5720, -7120, -4085)), 3, 0, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0387 : BasePool := (.node gPool8p60_pool60_part_0385
    gPool8p60_pool60_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0388 : BasePool := (.node gPool8p60_pool60_part_0384
    gPool8p60_pool60_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0389 : BasePool := (.leaf ⟨((-8845,
    3620, 2960), (580, -5435, 8380), (4640, 7580, 4595)), 1, 0, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0390 : BasePool := (.leaf ⟨((-1595, -7540,
    6380), (6740, -5555, -4880), (7220, 3520, 5965)), 4, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0391 : BasePool := (.node gPool8p60_pool60_part_0389
    gPool8p60_pool60_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0392 : BasePool := (.leaf ⟨((-8525, 1100,
    5120), (-620, -9925, 1100), (5200, 620, 8525)), 4, 0, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0393 : BasePool := (.leaf ⟨((-2871, -4470, 8478),
    (-9570, 855, -2790), (522, -8910, -4521)), 0, 3, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0394 : BasePool := (.node gPool8p60_pool60_part_0392
    gPool8p60_pool60_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0395 : BasePool := (.node gPool8p60_pool60_part_0391
    gPool8p60_pool60_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0396 : BasePool := (.node gPool8p60_pool60_part_0388
    gPool8p60_pool60_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0397 : BasePool := (.leaf ⟨((-153, 1770, -9846), (6654,
    -7335, -1422), (-7470, -6570, -1065)), 0, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0398 : BasePool := (.leaf ⟨((-3245, -8180, -4760), (8756,
    -685, -4792), (3592, -5720, 7381)), 1, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0399 : BasePool := (.node gPool8p60_pool60_part_0397
    gPool8p60_pool60_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0400 : BasePool := (.leaf ⟨((-1595, 580, -9860), (8236,
    -5435, -1652), (-5452, -8380, 389)), 1, 2, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0401 : BasePool := (.leaf ⟨((6931, -7160, 892), (-7192,
    -6955, 56), (580, -680, -9965)), 1, 3, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0402 : BasePool := (.node gPool8p60_pool60_part_0400
    gPool8p60_pool60_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0403 : BasePool := (.node gPool8p60_pool60_part_0399
    gPool8p60_pool60_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0404 : BasePool := (.leaf ⟨((-3605, 2320, 9040), (-304,
    -9715, 2372), (9328, 580, 3571)), 1, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0405 : BasePool := (.leaf ⟨((1133, 2780, -9544), (9820,
    -1805, 640), (-1544, -9440, -2933)), 1, 3, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0406 : BasePool := (.node gPool8p60_pool60_part_0404
    gPool8p60_pool60_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0407 : BasePool := (.leaf ⟨((-5771, -5240, -6272),
    (-6728,
    7405, 4), (4640, 4220, -7795)), 1, 3, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0408 : BasePool := (.leaf ⟨((2509, -7280, 6388), (-7888,
    -5365, -3016), (5620, -4280, -7085)), 1, 3, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0409 : BasePool := (.node gPool8p60_pool60_part_0407
    gPool8p60_pool60_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0410 : BasePool := (.node gPool8p60_pool60_part_0406
    gPool8p60_pool60_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0411 : BasePool := (.node gPool8p60_pool60_part_0403
    gPool8p60_pool60_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0412 : BasePool := (.node gPool8p60_pool60_part_0396
    gPool8p60_pool60_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0413 : BasePool := (.leaf ⟨((-725, -4376, 8968), (-8120,
    5485, 2020), (-5800, -7132,
    -3949)), 1, 6, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0414 : BasePool := (.leaf ⟨((-6587, 5684, -4940), (6916,
    7163, -980), (2980, -4060,
    -8645)), 3, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0415 : BasePool := (.node gPool8p60_pool60_part_0413
    gPool8p60_pool60_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0416 : BasePool := (.leaf ⟨((2773, -6136, -7400), (7064,
    -3923, 5900), (-6520,
    -6860, 3245)), 3, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0417 : BasePool := (.leaf ⟨((-6899, -1060, 7168), (-7132,
    -755, -6976), (1280,
    -9920, -235)), 3, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0418 : BasePool := (.node gPool8p60_pool60_part_0416
    gPool8p60_pool60_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0419 : BasePool := (.node gPool8p60_pool60_part_0415
    gPool8p60_pool60_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0420 : BasePool := (.leaf ⟨((-4805, -2020, -8540), (7916,
    3205,
    -5212), (3788, -9260, 59)), 3, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0421 : BasePool := (.leaf ⟨((1747, 8660, 4696), (9580,
    -2605, 1240),
    (2296, 4280, -8747)), 3, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0422 : BasePool := (.node gPool8p60_pool60_part_0420
    gPool8p60_pool60_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0423 : BasePool := (.leaf ⟨((-2285, -4420, 8680), (-9724,
    1555,
    -1768), (-568, -8840, -4651)), 3, 3, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0424 : BasePool := (.leaf ⟨((2765, -4820, -8320), (8404,
    -2995,
    4528), (-4672, -8240, 3221)), 3, 3, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0425 : BasePool := (.node gPool8p60_pool60_part_0423
    gPool8p60_pool60_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0426 : BasePool := (.node gPool8p60_pool60_part_0422
    gPool8p60_pool60_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0427 : BasePool := (.node gPool8p60_pool60_part_0419
    gPool8p60_pool60_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0428 : BasePool := (.leaf ⟨((3461, -7340,
    5852), (-7748, -5755, -2636), (5300, -3620, -7675)), 3, 3, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0429 : BasePool := (.leaf ⟨((6355, 6380,
    4360), (1940, 4147, -8896), (-7480, 6496, 1397)), 3, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0430 : BasePool := (.node gPool8p60_pool60_part_0428
    gPool8p60_pool60_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0431 : BasePool := (.leaf ⟨((9325, 1352,
    3364), (200, -9461, 3248), (3620, -2960, -8845)), 3, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0432 : BasePool := (.leaf ⟨((-8147, 5804, 200),
    (1004, 1747, -9800), (-5720, -7960, -2005)), 4, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0433 : BasePool := (.node gPool8p60_pool60_part_0431
    gPool8p60_pool60_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0434 : BasePool := (.node gPool8p60_pool60_part_0430
    gPool8p60_pool60_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0435 : BasePool := (.leaf ⟨((-4235,
    -7480, 5120), (8312, -5459, -1100), (3616, 3788, 8525)), 4, 1, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0436 : BasePool := (.leaf ⟨((-6635, -5680,
    4880), (6128, -371, 7900), (-4304, 8228, 3725)), 4, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0437 : BasePool := (.node gPool8p60_pool60_part_0435
    gPool8p60_pool60_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0438 : BasePool := (.leaf ⟨((-5435, 3620,
    7580), (-7052, 2939, -6460), (-4564, -8852, 955)), 4, 1, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0439 : BasePool := (.leaf ⟨((-1363, -5684,
    -8120), (-1484, -7987, 5840), (-9800, 2000, 245)), 4, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0440 : BasePool := (.node gPool8p60_pool60_part_0438
    gPool8p60_pool60_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0441 : BasePool := (.node gPool8p60_pool60_part_0437
    gPool8p60_pool60_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0442 : BasePool := (.node gPool8p60_pool60_part_0434
    gPool8p60_pool60_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0443 : BasePool := (.node gPool8p60_pool60_part_0427
    gPool8p60_pool60_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0444 : BasePool := (.node gPool8p60_pool60_part_0412
    gPool8p60_pool60_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0445 : BasePool := (.leaf ⟨((6835, -1120, 7220), (3872,
    -7829, -4880), (6196, 6128, -4915)), 4, 1,
    16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0446 : BasePool := (.leaf ⟨((-109, 6520, 7588), (1912,
    -7435, 6416), (9820, 1520, -1165)), 4, 2, 4,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0447 : BasePool := (.node gPool8p60_pool60_part_0445
    gPool8p60_pool60_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0448 : BasePool := (.leaf ⟨((7955, 580, 6040), (-956,
    -9715,
    2192), (5992, -2320, -7669)), 4, 2, 20,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0449 : BasePool := (.leaf ⟨((-7315, 280, 6820), (-2296,
    -9515, -2072), (6428, -3080, 7021)), 4, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0450 : BasePool := (.node gPool8p60_pool60_part_0448
    gPool8p60_pool60_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0451 : BasePool := (.node gPool8p60_pool60_part_0447
    gPool8p60_pool60_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0452 : BasePool := (.leaf ⟨((-5653, -3440, 7504), (8240,
    -1805, 5380), (-496, 9220, 3853)), 4, 3,
    19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0453 : BasePool := (.leaf ⟨((-4525, 2380, -8600), (-8716,
    -3245, 3688), (-1912, 9160, 3541)), 4, 3, 22,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0454 : BasePool := (.node gPool8p60_pool60_part_0452
    gPool8p60_pool60_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0455 : BasePool := (.leaf ⟨((-7795, 6160, 1180), (-3760,
    -3083, -8744), (-5020, -7256, 4717)), 4, 5,
    4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0456 : BasePool := (.leaf ⟨((5755, -1420, 8060), (-4700,
    7493, 4676), (-6700, -6476, 3643)), 4, 6, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0457 : BasePool := (.node gPool8p60_pool60_part_0455
    gPool8p60_pool60_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0458 : BasePool := (.node gPool8p60_pool60_part_0454
    gPool8p60_pool60_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0459 : BasePool := (.node gPool8p60_pool60_part_0451
    gPool8p60_pool60_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0460 : BasePool := (.leaf ⟨((-3605, -2320, -9040), (304,
    -9715, 2372), (-9328, 580,
    3571)), 4, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0461 : BasePool := (.leaf ⟨((-1595, 2204, 9628), (580,
    -9715, 2320), (9860, 928, 1421)), 3,
    6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0462 : BasePool := (.node gPool8p60_pool60_part_0460
    gPool8p60_pool60_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0463 : BasePool := (.leaf ⟨((-205, 7280, 6860), (-1120,
    -6835, 7220), (9940, -620, 955)), 1,
    0, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0464 : BasePool := (.leaf ⟨((9705, -2430, -90), (2358,
    9495,
    -2094), (594, 2010, 9783)), 0, 3, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0465 : BasePool := (.node gPool8p60_pool60_part_0463
    gPool8p60_pool60_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0466 : BasePool := (.node gPool8p60_pool60_part_0462
    gPool8p60_pool60_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0467 : BasePool := (.leaf ⟨((2605, 9428, -2104), (2540,
    -2771, -9272), (-9320, 1880,
    -3115)), 4, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0468 : BasePool := (.leaf ⟨((6989, 4640, -5452), (-3248,
    8845, 3364), (6380, -580, 7685)),
    1, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0469 : BasePool := (.node gPool8p60_pool60_part_0467
    gPool8p60_pool60_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0470 : BasePool := (.leaf ⟨((6989, -4640, 5452), (3248,
    8845, 3364), (-6380, -580, 7685)),
    4, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0471 : BasePool := (.leaf ⟨((8631, 5058, -150), (4842,
    -8169, 3150), (1470, -2790, -9495)), 0, 1,
    18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0472 : BasePool := (.node gPool8p60_pool60_part_0470
    gPool8p60_pool60_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0473 : BasePool := (.node gPool8p60_pool60_part_0469
    gPool8p60_pool60_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0474 : BasePool := (.node gPool8p60_pool60_part_0466
    gPool8p60_pool60_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0475 : BasePool := (.node gPool8p60_pool60_part_0459
    gPool8p60_pool60_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0476 : BasePool := (.leaf ⟨((855, -1770, 9810), (9330,
    3609,
    -162),
    (-3510, 9162, 1959)), 0, 6, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0477 : BasePool := (.leaf ⟨((6541, -4880, 5788), (-7088,
    -6635, 2416),
    (2660, -5680, -7795)), 1, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0478 : BasePool := (.node gPool8p60_pool60_part_0476
    gPool8p60_pool60_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0479 : BasePool := (.leaf ⟨((83, -7480, 6644), (4840,
    5845,
    6520),
    (-8756, 3160, 3667)), 1, 2, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0480 : BasePool := (.leaf ⟨((-2285, -8120, 5380), (1672,
    -5771, -8000),
    (9596, -928, 2675)), 1, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0481 : BasePool := (.node gPool8p60_pool60_part_0479
    gPool8p60_pool60_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0482 : BasePool := (.node gPool8p60_pool60_part_0478
    gPool8p60_pool60_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0483 : BasePool := (.leaf ⟨((-6989, 5452, -4640), (6860,
    3245,
    -6520), (-2048, -7736, -6005)), 1, 4, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0484 : BasePool := (.leaf ⟨((-3595, -7120, -6040), (3440,
    -7027,
    6236), (-8680, 164, 4973)), 1, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0485 : BasePool := (.node gPool8p60_pool60_part_0483
    gPool8p60_pool60_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0486 : BasePool := (.leaf ⟨((8339, 4060, -3752), (5348,
    -4205,
    7336), (1400, -8120, -5675)), 4, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0487 : BasePool := (.leaf ⟨((-8645, -2180, -4540), (2980,
    -9485,
    -1120), (-4060, -2320, 8845)), 2, 0, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0488 : BasePool := (.node gPool8p60_pool60_part_0486
    gPool8p60_pool60_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0489 : BasePool := (.node gPool8p60_pool60_part_0485
    gPool8p60_pool60_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0490 : BasePool := (.node gPool8p60_pool60_part_0482
    gPool8p60_pool60_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0491 : BasePool := (.leaf ⟨((-1525, 9880,
    -400), (8600, 1525, 4880), (4880, 400, -8725)), 3, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0492 : BasePool := (.leaf ⟨((-2985, 9414, -1602),
    (3870, 2727, 8814), (8730, 2010, -4455)), 0, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0493 : BasePool := (.node gPool8p60_pool60_part_0491
    gPool8p60_pool60_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0494 : BasePool := (.leaf ⟨((5481, -7830, 2958),
    (450, -3255, -9450), (8358, 5310, -1431)), 0, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0495 : BasePool := (.leaf ⟨((-855, -4470, -8910), (-9570,
    2871, -522), (2790, 8478, -4521)), 0, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0496 : BasePool := (.node gPool8p60_pool60_part_0494
    gPool8p60_pool60_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0497 : BasePool := (.node gPool8p60_pool60_part_0493
    gPool8p60_pool60_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0498 : BasePool := (.leaf ⟨((-571, -9628,
    -2660), (-6740, -1595, 7220), (-7372, 2204, -6395)), 2, 1, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0499 : BasePool := (.leaf ⟨((5845, -7880,
    -1960), (7784, 6125, -1412), (2312, -700, 9709)), 2, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0500 : BasePool := (.node gPool8p60_pool60_part_0498
    gPool8p60_pool60_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0501 : BasePool := (.leaf ⟨((-7085, 5620,
    4280), (4684, 8275, -3112), (-5288, -200, -8491)), 2, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0502 : BasePool := (.leaf ⟨((5075, 812, 8584),
    (-3500, -8909, 2912), (7880, -4480, -4235)), 2, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0503 : BasePool := (.node gPool8p60_pool60_part_0501
    gPool8p60_pool60_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0504 : BasePool := (.node gPool8p60_pool60_part_0500
    gPool8p60_pool60_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0505 : BasePool := (.node gPool8p60_pool60_part_0497
    gPool8p60_pool60_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0506 : BasePool := (.node gPool8p60_pool60_part_0490
    gPool8p60_pool60_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0507 : BasePool := (.node gPool8p60_pool60_part_0475
    gPool8p60_pool60_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0508 : BasePool := (.node gPool8p60_pool60_part_0444
    gPool8p60_pool60_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0509 : BasePool := (.node gPool8p60_pool60_part_0381
    gPool8p60_pool60_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p60_pool60_part_0510 : BasePool := (.node gPool8p60_pool60_part_0254
    gPool8p60_pool60_part_0509)

/-- Generated certificate root. -/
noncomputable def pool60 : BasePool := gPool8p60_pool60_part_0510

theorem pool60_ok : poolValid 23 29 dirs23 dirs29 pool60 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
