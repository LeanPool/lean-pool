/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x11 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x11f4` for the tripleq23x11face4 case. -/
noncomputable def q23x11f4_part_0000 : Tree := (.leaf [o23x7854])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0001 : Tree := (.leaf [o23x6629,o23x7854])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0002 : Tree := (.leaf [o23x7906])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0003 : Tree := (.leaf [o23x7854])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0004 : Tree := (.split [o23x7819, o23x6627, o23x7853,
    o23x6820, o23x6660, o23x7858, o23x6994,
    o23x6734] q23x11f4_part_0000 q23x11f4_part_0001 q23x11f4_part_0002 q23x11f4_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0005 : Tree := (.leaf [o23x7868])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0006 : Tree := (.leaf [o23x7906,o23x6693,o23x7876,o23x7877])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0007 : Tree := (.leaf [o23x6820,o23x6873])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0008 : Tree := (.leaf [o23x7906,o23x6873,o23x7876])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0009 : Tree := (.split [o23x7819, o23x6627, o23x6629,
    o23x7853, o23x7854, o23x7858, o23x6734, o23x6684] q23x11f4_part_0005 q23x11f4_part_0006
    q23x11f4_part_0007 q23x11f4_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0010 : Tree := (.leaf [o23x6627, o23x6932, o23x6660,
   o23x7858])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0011 : Tree := (.leaf [o23x6627,o23x6660,o23x7858,o23x6873])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0012 : Tree := (.leaf
    [o23x8021,o23x8104,o23x6932,o23x6873,o23x8115])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0013 : Tree := (.leaf [o23x8021,o23x6932,o23x6873])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0014 : Tree := (.split [o23x7906, o23x6827, o23x6820,
    o23x6668, o23x6734] q23x11f4_part_0010 q23x11f4_part_0011 q23x11f4_part_0012 q23x11f4_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0015 : Tree := (.leaf [o23x7858,
   o23x6734])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0016 : Tree := (.leaf [o23x7854,o23x7858,o23x7876,o23x6734])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0017 : Tree := (.leaf [o23x8318,o23x6932,o23x7968,o23x8182])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0018 : Tree := (.leaf
    [o23x8318,o23x6932,o23x7968,o23x8319,o23x7876])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0019 : Tree := (.split [o23x7906, o23x6627, o23x6827,
    o23x6760, o23x6820, o23x6660, o23x6873] q23x11f4_part_0015 q23x11f4_part_0016 q23x11f4_part_0017
    q23x11f4_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0020 : Tree := (.split [o23x7841, o23x7817, o23x6625,
    o23x6645, o23x6646, o23x7844,
    o23x6626, o23x7845, o23x7846, o23x7847, o23x6650, o23x6651, o23x7848, o23x6652, o23x6653,
    o23x7850, o23x7940, o23x6781, o23x6981, o23x7852, o23x6679, o23x7855, o23x7856, o23x6659,
    o23x7857, o23x6661, o23x7859, o23x6662, o23x6666, o23x7860, o23x7861, o23x6633, o23x8141,
    o23x7869, o23x7831, o23x7862, o23x8167, o23x7948, o23x8042, o23x7001, o23x6790, o23x6681,
    o23x6643] q23x11f4_part_0004 q23x11f4_part_0009 q23x11f4_part_0014 q23x11f4_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0021 : Tree := (.leaf [o23x7844, o23x6693, o23x6775,
    o23x6689])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0022 : Tree := (.leaf [o23x6693,o23x7987])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0023 : Tree := (.leaf
    [o23x7844,o23x6693,o23x6775,o23x6689,o23x8042])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0024 : Tree := (.leaf [o23x6693,o23x6775,o23x7987])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0025 : Tree := (.split [o23x7841, o23x7817,
   o23x7819, o23x6981, o23x7822, o23x6662, o23x6633, o23x7869, o23x7948, o23x6734]
    q23x11f4_part_0021 q23x11f4_part_0022 q23x11f4_part_0023 q23x11f4_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0026 : Tree := (.leaf [o23x7817, o23x7873])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0027 : Tree := (.leaf [o23x7817,o23x6748,o23x7873,o23x6724])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0028 : Tree := (.leaf [o23x7817,o23x6775])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0029 : Tree := (.leaf [o23x6740,o23x6748,o23x6724])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0030 : Tree := (.split [o23x7914, o23x7819, o23x8235,
    o23x6627, o23x6693, o23x7822, o23x8308, o23x7987,
   o23x8323, o23x6633, o23x8324, o23x6643, o23x6675] q23x11f4_part_0026 q23x11f4_part_0027
    q23x11f4_part_0028 q23x11f4_part_0029)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0031 : Tree := (.leaf [o23x7844, o23x6827, o23x6820,
    o23x6734])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0032 : Tree := (.leaf [o23x7914,o23x6954])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0033 : Tree := (.leaf
    [o23x7844,o23x6954,o23x6827,o23x6932,o23x6820])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0034 : Tree := (.leaf [o23x6740,o23x6827,o23x6820,o23x6734])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0035 : Tree := (.split [o23x7841, o23x7817, o23x8318,
    o23x6981, o23x6775, o23x8319, o23x6633, o23x7869,
   o23x7948, o23x8042, o23x7001] q23x11f4_part_0031 q23x11f4_part_0032 q23x11f4_part_0033
    q23x11f4_part_0034)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0036 : Tree := (.leaf [o23x7817, o23x7869])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0037 : Tree := (.leaf [o23x6748,o23x6686,o23x6716])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0038 : Tree := (.leaf [o23x6820,o23x8058,o23x7869])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0039 : Tree := (.leaf [o23x6748,o23x6686])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0040 : Tree := (.split [o23x7841, o23x6740, o23x7914,
    o23x6954, o23x6650, o23x8318, o23x6981, o23x6775,
   o23x8308, o23x7948, o23x7001] q23x11f4_part_0036 q23x11f4_part_0037 q23x11f4_part_0038
    q23x11f4_part_0039)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0041 : Tree := (.split [o23x7906, o23x6625, o23x6710,
    o23x6703, o23x6626, o23x7846, o23x7818, o23x6699,
   o23x6651, o23x7850, o23x8076, o23x6751, o23x7852, o23x6654, o23x6760, o23x7854, o23x6768,
   o23x6679, o23x7050, o23x6696, o23x7856, o23x6658, o23x8152, o23x7857, o23x6661, o23x7858,
   o23x6873, o23x7876, o23x6663, o23x6666, o23x7045, o23x8320, o23x8141, o23x6635, o23x8321,
   o23x6719, o23x6707, o23x7106, o23x6640, o23x8322, o23x7913] q23x11f4_part_0025 q23x11f4_part_0030
    q23x11f4_part_0035 q23x11f4_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0042 : Tree := (.leaf [o23x8115, o23x6668])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0043 : Tree := (.leaf [o23x6633,o23x6668,o23x8182])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0044 : Tree := (.leaf [o23x6805,o23x6668,o23x8182])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0045 : Tree := (.leaf [o23x7110,o23x8182])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0046 : Tree := (.split [o23x7844, o23x6750, o23x6653,
    o23x7853, o23x6873,
   o23x8141] q23x11f4_part_0042 q23x11f4_part_0043 q23x11f4_part_0044 q23x11f4_part_0045)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0047 : Tree := (.leaf [o23x7844,
   o23x6633])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0048 : Tree := (.leaf [o23x7844,o23x6786])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0049 : Tree := (.leaf [o23x7844,o23x6786,o23x7110])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0050 : Tree := (.leaf [o23x6710,o23x6786,o23x7110])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0051 : Tree := (.split [o23x8006, o23x6626, o23x6760,
    o23x6873, o23x8141, o23x8322, o23x8182] q23x11f4_part_0047 q23x11f4_part_0048 q23x11f4_part_0049
    q23x11f4_part_0050)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0052 : Tree := (.leaf [o23x7844,o23x6942,o23x8141,o23x6668])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0053 : Tree := (.leaf [o23x7844,o23x6873,o23x6786,o23x8141])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0054 : Tree := (.leaf [o23x6786,o23x7131,o23x8110,o23x8154])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0055 : Tree := (.leaf [o23x6786,o23x8141,o23x8154,o23x8322])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0056 : Tree := (.split [o23x8006,o23x6805,o23x8159,o23x8182]
    q23x11f4_part_0052 q23x11f4_part_0053 q23x11f4_part_0054 q23x11f4_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0057 : Tree := (.leaf [o23x6760,o23x8159])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0058 : Tree := (.leaf [o23x6710,o23x6654])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0059 : Tree := (.leaf [o23x7983,o23x8154])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0060 : Tree := (.leaf [o23x7983,o23x6710])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0061 : Tree := (.split
    [o23x8006,o23x6873,o23x6786,o23x8141,o23x7110,o23x8322] q23x11f4_part_0057 q23x11f4_part_0058
    q23x11f4_part_0059 q23x11f4_part_0060)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0062 : Tree := (.split [o23x7906, o23x7841, o23x7817,
    o23x6625, o23x7845, o23x7846, o23x7847, o23x6650,
   o23x6651, o23x7848, o23x8021, o23x6652, o23x7850, o23x8318, o23x6827, o23x6932, o23x8076,
   o23x6981, o23x7852, o23x7968, o23x7855, o23x7856, o23x8152, o23x6820, o23x6661, o23x8051,
   o23x6985, o23x6666, o23x6635, o23x8167, o23x6957, o23x6811, o23x8325, o23x8002, o23x7001,
   o23x6681, o23x6642, o23x6830] q23x11f4_part_0046 q23x11f4_part_0051 q23x11f4_part_0056
    q23x11f4_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0064 : Tree := (.leaf [o23x6740])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0066 : Tree := (.leaf [o23x6740])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0067 : Tree := (.split [o23x7817,
   o23x6625, o23x6626, o23x7845, o23x7846, o23x6650, o23x6651, o23x6652, o23x7850, o23x6827,
   o23x7856, o23x6666, o23x6635] q23x11f4_part_0063 q23x11f4_part_0064 q23x11f4_part_0065
    q23x11f4_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0068 : Tree := (.leaf [o23x7817, o23x6827])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0069 : Tree := (.leaf [o23x6748,o23x7914,o23x6686,o23x8327])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0070 : Tree := (.leaf [o23x7817,o23x6827])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0071 : Tree := (.leaf [o23x7817,o23x6748,o23x7914])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0072 : Tree := (.split [o23x6740, o23x6625, o23x6626,
    o23x7846, o23x6650, o23x6651, o23x7850, o23x8308,
   o23x7856, o23x6666, o23x6719, o23x7106, o23x6640] q23x11f4_part_0068 q23x11f4_part_0069
    q23x11f4_part_0070 q23x11f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0073 : Tree := (.leaf [o23x7856])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0077 : Tree := (.split
    [o23x6829,o23x6625,o23x7846,o23x6651,o23x7850] q23x11f4_part_0073 q23x11f4_part_0074
    q23x11f4_part_0075 q23x11f4_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0078 : Tree := (.leaf [o23x6625,
   o23x7850, o23x7856])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0079 : Tree := (.leaf [o23x6625,o23x7856,o23x7838])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0080 : Tree := (.leaf [o23x6625,o23x7850])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0081 : Tree := (.leaf [o23x7856,o23x7118])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0082 : Tree := (.split [o23x6829, o23x8308, o23x8327,
    o23x7986, o23x8098, o23x7901, o23x8153] q23x11f4_part_0078 q23x11f4_part_0079 q23x11f4_part_0080
    q23x11f4_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0083 : Tree := (.split [o23x7906, o23x7841, o23x6710,
    o23x8006, o23x6954, o23x8318, o23x6932, o23x8076,
   o23x6981, o23x6775, o23x6654, o23x6760, o23x6679, o23x7050, o23x8319, o23x7855, o23x8152,
   o23x6820, o23x7857, o23x6661, o23x8051, o23x6873, o23x7876, o23x8326, o23x8141, o23x8167,
   o23x7948, o23x6957, o23x7951, o23x6707, o23x7001, o23x7052, o23x8322] q23x11f4_part_0067
    q23x11f4_part_0072 q23x11f4_part_0077 q23x11f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0084 : Tree := (.split [o23x6965, o23x7842, o23x7843,
    o23x6648, o23x6649, o23x7984, o23x7849,
    o23x6705, o23x7894, o23x7007, o23x6655, o23x7866, o23x8225, o23x8314, o23x6706, o23x8180,
    o23x7915, o23x8177, o23x6730, o23x6631, o23x6665, o23x7970, o23x8315, o23x7973, o23x7021,
    o23x7064, o23x7910, o23x7003, o23x6637, o23x6813, o23x8192, o23x6869, o23x7835, o23x7008,
    o23x6723, o23x8226, o23x7912, o23x8316, o23x6871, o23x7865, o23x8168, o23x6766, o23x8317,
    o23x8147, o23x8260] q23x11f4_part_0020 q23x11f4_part_0041 q23x11f4_part_0062 q23x11f4_part_0083)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0085 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0086 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0087 : Tree := (.leaf [o23x7846,o23x7819,o23x6627,o23x7968])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0088 : Tree := (.leaf [o23x8250,o23x7920,o23x7066,o23x6761])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0089 : Tree := (.split [o23x6965, o23x6625, o23x7822,
    o23x6658,
   o23x8321, o23x6637, o23x6980, o23x6724, o23x6991, o23x7913] q23x11f4_part_0085 q23x11f4_part_0086
    q23x11f4_part_0087 q23x11f4_part_0088)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0090 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0091 : Tree := (.leaf [o23x7846, o23x6775, o23x7894,
    o23x8321, o23x7913])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0092 : Tree := (.leaf [o23x8250,o23x7822,o23x7913])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0093 : Tree := (.leaf [o23x8318,o23x6775,o23x7894,o23x8321])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0094 : Tree := (.leaf [o23x8318,o23x8327,o23x8334,o23x6724])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0095 : Tree := (.split [o23x6965, o23x6625, o23x7968,
    o23x6658, o23x6661, o23x6761, o23x8333, o23x7912] q23x11f4_part_0091 q23x11f4_part_0092
    q23x11f4_part_0093 q23x11f4_part_0094)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0096 : Tree := (.leaf [o23x7920, o23x7854, o23x6630,
    o23x8327, o23x6658, o23x6991, o23x6691])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0097 : Tree := (.leaf
    [o23x7920,o23x8327,o23x6658,o23x6763,o23x6764,o23x6991,o23x6691])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0098 : Tree := (.leaf [o23x6630,o23x8327,o23x6658,o23x6991])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0099 : Tree := (.leaf
    [o23x6979,o23x7920,o23x8327,o23x6977,o23x6763,o23x8262,o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0100 : Tree := (.split [o23x6965, o23x8250, o23x7897,
    o23x7066, o23x8334, o23x6761, o23x8333, o23x6980] q23x11f4_part_0096 q23x11f4_part_0097
    q23x11f4_part_0098 q23x11f4_part_0099)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0101 : Tree := (.split [o23x6648, o23x6649, o23x6686,
    o23x6651, o23x6693,
   o23x8330, o23x7849, o23x8076, o23x6751, o23x6729, o23x6654, o23x7866, o23x6679, o23x6712,
   o23x6756, o23x8058, o23x6714, o23x6716, o23x8286, o23x8141, o23x6719, o23x7910, o23x7003,
   o23x8331, o23x7008, o23x8332, o23x8322] q23x11f4_part_0089 q23x11f4_part_0090 q23x11f4_part_0095
    q23x11f4_part_0100)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0102 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0103 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0104 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0105 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0106 : Tree := (.leaf
    [o23x6965,o23x6977,o23x7868,o23x7910,o23x7003,o23x8240])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0107 : Tree := (.leaf
    [o23x6965,o23x8336,o23x7827,o23x7868,o23x8337,o23x8240,o23x6691])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0108 : Tree := (.split [o23x8076, o23x7006, o23x6878,
    o23x6712, o23x7042, o23x8327, o23x6632, o23x8080,
   o23x8262] q23x11f4_part_0104 q23x11f4_part_0105 q23x11f4_part_0106 q23x11f4_part_0107)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0109 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0110 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0111 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0112 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0113 : Tree := (.split [o23x6829, o23x6844, o23x8083,
    o23x7006, o23x7042, o23x8261, o23x8240, o23x8270,
   o23x6691] q23x11f4_part_0109 q23x11f4_part_0110 q23x11f4_part_0111 q23x11f4_part_0112)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0114 : Tree := (.split [o23x6647, o23x6686, o23x6979,
    o23x7888, o23x6693, o23x7820, o23x6751, o23x6729,
   o23x6654, o23x8250, o23x7866, o23x7897, o23x6679, o23x7066, o23x6756, o23x6758, o23x8058,
   o23x8272, o23x6769, o23x8334, o23x8098, o23x6719, o23x6761, o23x8333, o23x8331, o23x8335,
   o23x6763, o23x6980, o23x6764, o23x8332, o23x8267] q23x11f4_part_0102 q23x11f4_part_0103
    q23x11f4_part_0108 q23x11f4_part_0113)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0115 : Tree := (.leaf [o23x6625, o23x6693,
   o23x6932, o23x6712, o23x6820, o23x6714])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0116 : Tree := (.leaf
    [o23x7897,o23x6712,o23x6658,o23x6714,o23x6977])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0117 : Tree := (.leaf
    [o23x6625,o23x7848,o23x6820,o23x6977,o23x6666])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0118 : Tree := (.leaf [o23x7848,o23x7897,o23x6820,o23x6977])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0119 : Tree := (.split [o23x6686, o23x6651, o23x6751,
    o23x6981, o23x7894, o23x6729, o23x6655, o23x6756,
   o23x6661, o23x7909, o23x6719, o23x7948, o23x7003, o23x8322] q23x11f4_part_0115 q23x11f4_part_0116
    q23x11f4_part_0117 q23x11f4_part_0118)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0120 : Tree := (.leaf [o23x6981, o23x6712, o23x6714,
   o23x8334, o23x6716, o23x7003])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0121 : Tree := (.leaf
    [o23x6979,o23x6712,o23x7066,o23x8334,o23x7003,o23x6763,o23x8240])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0122 : Tree := (.leaf [o23x8151,o23x6981,o23x6900,o23x7003])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0123 : Tree := (.leaf
    [o23x8151,o23x6979,o23x7066,o23x6885,o23x6900,o23x8337,o23x7058])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0124 : Tree := (.split [o23x6686, o23x6693, o23x7820,
    o23x6751, o23x6729, o23x8250, o23x7897, o23x6756,
   o23x8058, o23x8272, o23x6977, o23x7868, o23x6719] q23x11f4_part_0120 q23x11f4_part_0121
    q23x11f4_part_0122 q23x11f4_part_0123)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0125 : Tree := (.leaf [o23x6783, o23x7986,
   o23x6661, o23x8332, o23x8322])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0126 : Tree := (.leaf [o23x6686,o23x8322])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0127 : Tree := (.leaf
    [o23x6783,o23x8280,o23x7986,o23x8051,o23x8266,o23x7901,o23x8322])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0128 : Tree := (.leaf
    [o23x8280,o23x7986,o23x8238,o23x8266,o23x7901])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0129 : Tree := (.split [o23x6829, o23x7848, o23x6655,
    o23x6820, o23x6977, o23x7001] q23x11f4_part_0125 q23x11f4_part_0126 q23x11f4_part_0127
    q23x11f4_part_0128)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0130 : Tree := (.leaf [o23x6829, o23x6686, o23x8322])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0131 : Tree := (.leaf
    [o23x6686,o23x6979,o23x6872,o23x7897,o23x8284])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0132 : Tree := (.leaf [o23x6829,o23x6872,o23x7901,o23x7976])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0133 : Tree := (.leaf [o23x6829,o23x6979,o23x6872,o23x8261])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0134 : Tree := (.split [o23x8151, o23x8280, o23x6820,
    o23x8058, o23x6885, o23x8238, o23x6977, o23x6900,
   o23x8266, o23x8337, o23x7058, o23x7001, o23x7995] q23x11f4_part_0130 q23x11f4_part_0131
    q23x11f4_part_0132 q23x11f4_part_0133)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0135 : Tree := (.split [o23x6965, o23x6648, o23x6649,
    o23x6777, o23x7849, o23x8318, o23x6775, o23x6654,
   o23x6878, o23x6679, o23x8327, o23x7968, o23x7892, o23x8098, o23x8286, o23x8141, o23x7910,
   o23x6761, o23x8333, o23x8331, o23x6680, o23x7008, o23x6980, o23x6902, o23x8316, o23x6830]
    q23x11f4_part_0119 q23x11f4_part_0124 q23x11f4_part_0129 q23x11f4_part_0134)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0136 : Tree := (.leaf [o23x7849, o23x8318, o23x7910,
    o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0137 : Tree := (.leaf [o23x6829,o23x6885])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0138 : Tree := (.leaf
    [o23x8151,o23x7849,o23x8318,o23x6885,o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0139 : Tree := (.leaf [o23x6829,o23x8151,o23x6885,o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0140 : Tree := (.split [o23x6648, o23x6686,
   o23x6693, o23x6751, o23x6759, o23x6679, o23x7066, o23x8272, o23x6900, o23x6632, o23x6719,
   o23x8331] q23x11f4_part_0136 q23x11f4_part_0137 q23x11f4_part_0138 q23x11f4_part_0139)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0141 : Tree := (.leaf [o23x8272])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0142 : Tree := (.leaf [o23x8272,o23x8255])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0143 : Tree := (.leaf [o23x8272,o23x8255])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0144 : Tree := (.leaf [o23x8255,o23x8256])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0145 : Tree := (.split
    [o23x6829,o23x6844,o23x8151,o23x6686,o23x7066,o23x6885,o23x7830] q23x11f4_part_0141
    q23x11f4_part_0142 q23x11f4_part_0143 q23x11f4_part_0144)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0146 : Tree := (.leaf [o23x6686, o23x7066, o23x8331])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0147 : Tree := (.leaf [o23x6829,o23x6686,o23x8255])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0148 : Tree := (.leaf [o23x6829,o23x8033])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0149 : Tree := (.leaf [o23x6829,o23x8033,o23x8084])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0150 : Tree := (.split [o23x7893, o23x6648, o23x8151,
    o23x8318, o23x6914, o23x7897, o23x8261, o23x6885,
   o23x6900, o23x6632, o23x8266, o23x6902, o23x6830] q23x11f4_part_0146 q23x11f4_part_0147
    q23x11f4_part_0148 q23x11f4_part_0149)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0151 : Tree := (.leaf
    [o23x6829,o23x8033,o23x8151,o23x8084,o23x8266])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0152 : Tree := (.split [o23x6965, o23x6979, o23x6777,
    o23x8029, o23x7820, o23x6775, o23x8250, o23x7006,
   o23x6878, o23x7042, o23x8327, o23x6884, o23x7968, o23x6756, o23x6758, o23x8058, o23x8078,
   o23x6977, o23x7892, o23x6975, o23x7868, o23x6761, o23x8333, o23x8337, o23x6763, o23x8262,
   o23x8240, o23x6980, o23x8284, o23x7995, o23x8267, o23x6794] q23x11f4_part_0140 q23x11f4_part_0145
    q23x11f4_part_0150 q23x11f4_part_0151)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0153 : Tree := (.split [o23x7906, o23x6740, o23x6748,
    o23x6710, o23x6703, o23x7818, o23x7914, o23x8235,
   o23x7984, o23x6699, o23x6757, o23x6705, o23x7007, o23x6760, o23x8308, o23x7050, o23x8319,
   o23x6696, o23x7856, o23x7876, o23x6746, o23x6731, o23x6711, o23x8323, o23x8096, o23x7867,
   o23x7970, o23x8315, o23x7045, o23x7828, o23x7044, o23x8153, o23x8328, o23x8329, o23x8241,
   o23x7929, o23x6871, o23x6744] q23x11f4_part_0101 q23x11f4_part_0114 q23x11f4_part_0135
    q23x11f4_part_0152)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0154 : Tree := (.leaf [o23x8159, o23x6730, o23x8213,
    o23x8110, o23x8168])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0155 : Tree := (.leaf
    [o23x7983,o23x6649,o23x7963,o23x8076,o23x8180,o23x8141,o23x8074,o23x8168])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0156 : Tree := (.leaf
    [o23x7963,o23x6802,o23x8213,o23x8074,o23x8110])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0157 : Tree := (.leaf
    [o23x7983,o23x7963,o23x8213,o23x8074,o23x8110,o23x8168])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0158 : Tree := (.split [o23x6821, o23x6862,
   o23x6652, o23x7850, o23x7007, o23x7856, o23x6985, o23x6635, o23x7032, o23x8342, o23x7975]
    q23x11f4_part_0154 q23x11f4_part_0155 q23x11f4_part_0156 q23x11f4_part_0157)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0159 : Tree := (.leaf [o23x7856, o23x6730, o23x6635])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0160 : Tree := (.leaf [o23x6829,o23x6710,o23x7856,o23x6635])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0161 : Tree := (.leaf [o23x6862,o23x7856,o23x6635])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0162 : Tree := (.leaf [o23x6829,o23x6710])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0163 : Tree := (.split [o23x7983, o23x6649, o23x6651,
    o23x7963, o23x6652, o23x7850, o23x8076, o23x7007,
   o23x8180, o23x8141, o23x8074, o23x8192, o23x8343, o23x6723, o23x7865, o23x8168]
    q23x11f4_part_0159 q23x11f4_part_0160 q23x11f4_part_0161 q23x11f4_part_0162)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0164 : Tree := (.leaf [o23x6652, o23x7850,
   o23x7856])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0165 : Tree := (.leaf [o23x7983,o23x6652,o23x7850,o23x7856])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0166 : Tree := (.leaf [o23x7983,o23x7856,o23x7031,o23x7953])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0167 : Tree := (.leaf [o23x7983,o23x6649,o23x7953])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0168 : Tree := (.split [o23x6817, o23x7914, o23x6862,
    o23x7963, o23x6819, o23x6802, o23x7986, o23x6985,
   o23x8213, o23x7032, o23x8230, o23x7975, o23x7029, o23x7118] q23x11f4_part_0164 q23x11f4_part_0165
    q23x11f4_part_0166 q23x11f4_part_0167)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0169 : Tree := (.leaf [o23x6862, o23x6819, o23x6985,
    o23x8213, o23x8141, o23x7029])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0170 : Tree := (.leaf [o23x6829,o23x6710])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0171 : Tree := (.leaf
    [o23x7962,o23x6862,o23x6819,o23x6802,o23x8213,o23x8344,o23x7953,o23x7029])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0172 : Tree := (.leaf [o23x6829,o23x6710,o23x6819,o23x8213])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0173 : Tree := (.split [o23x7983, o23x6649, o23x7914,
    o23x7963, o23x7032, o23x8230, o23x7975, o23x6832,
   o23x7118] q23x11f4_part_0169 q23x11f4_part_0170 q23x11f4_part_0171 q23x11f4_part_0172)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0174 : Tree := (.split [o23x7906, o23x6965, o23x7841,
   o23x7817, o23x6625, o23x7845, o23x6647, o23x6650, o23x8104, o23x6800, o23x7849, o23x8318,
   o23x6981, o23x8203, o23x7941, o23x7006, o23x7866, o23x6805, o23x8204, o23x7010, o23x8177,
   o23x8152, o23x6820, o23x6661, o23x6666, o23x8341, o23x7044, o23x6874, o23x8167, o23x6861,
   o23x8325, o23x8226, o23x6701, o23x7001, o23x6681, o23x6830] q23x11f4_part_0158 q23x11f4_part_0163
    q23x11f4_part_0168 q23x11f4_part_0173)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0175 : Tree := (.leaf [o23x6651])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0176 : Tree := (.leaf [o23x8322])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0177 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0178 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0179 : Tree := (.split [o23x6625, o23x6661]
    q23x11f4_part_0175 q23x11f4_part_0176 q23x11f4_part_0177 q23x11f4_part_0178)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0180 : Tree := (.leaf [o23x6625,o23x6661,o23x8322])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0181 : Tree := (.leaf [o23x8308,o23x8098])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0182 : Tree := (.leaf [o23x8268])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0183 : Tree := (.leaf [o23x8308,o23x8098])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0184 : Tree := (.split [o23x7818,o23x7867,o23x6871]
    q23x11f4_part_0180 q23x11f4_part_0181 q23x11f4_part_0182 q23x11f4_part_0183)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0185 : Tree := (.leaf [o23x6625,o23x6661])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0186 : Tree := (.leaf [o23x6625,o23x6661])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0187 : Tree := (.leaf [o23x6625,o23x6661])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0188 : Tree := (.leaf [o23x6872,o23x8268])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0189 : Tree := (.split
    [o23x7962,o23x7867,o23x6874,o23x7995,o23x8345] q23x11f4_part_0185 q23x11f4_part_0186
    q23x11f4_part_0187 q23x11f4_part_0188)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0190 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0191 : Tree := (.leaf [o23x6872])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0192 : Tree := (.leaf [o23x8033,o23x6872,o23x7997])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0193 : Tree := (.leaf [o23x8033,o23x6872,o23x6778])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0194 : Tree := (.split
    [o23x7818,o23x7962,o23x7867,o23x6874,o23x7995,o23x8268] q23x11f4_part_0190 q23x11f4_part_0191
    q23x11f4_part_0192 q23x11f4_part_0193)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0195 : Tree := (.split [o23x6829, o23x7906, o23x6965,
    o23x7841, o23x6710, o23x7914, o23x6954, o23x8318,
   o23x7986, o23x6820, o23x8141, o23x8038, o23x7118, o23x6830] q23x11f4_part_0179 q23x11f4_part_0184
    q23x11f4_part_0189 q23x11f4_part_0194)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0196 : Tree := (.leaf [o23x6965, o23x6821, o23x6661,
   o23x6985, o23x7031])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0197 : Tree := (.leaf
    [o23x6965,o23x7849,o23x8177,o23x6661,o23x7031])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0198 : Tree := (.leaf [o23x6965,o23x6821,o23x7942,o23x8177])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0199 : Tree := (.leaf [o23x7849,o23x7942,o23x8177,o23x6661])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0200 : Tree := (.split [o23x7841, o23x6625, o23x6817,
    o23x7844, o23x6862, o23x6819, o23x6802,
   o23x6820, o23x6826, o23x8167, o23x7032, o23x7029] q23x11f4_part_0196 q23x11f4_part_0197
    q23x11f4_part_0198 q23x11f4_part_0199)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0201 : Tree := (.leaf [o23x6965, o23x6661, o23x7029])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0202 : Tree := (.leaf [o23x6710,o23x6954])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0203 : Tree := (.leaf [o23x7942,o23x7029])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0204 : Tree := (.leaf [o23x6710,o23x6954,o23x7935,o23x6778])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0205 : Tree := (.split [o23x6829, o23x7841, o23x6625,
    o23x7962, o23x6862, o23x6819, o23x8204, o23x7972] q23x11f4_part_0201 q23x11f4_part_0202
    q23x11f4_part_0203 q23x11f4_part_0204)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0206 : Tree := (.leaf [o23x7841, o23x6816, o23x8167])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0207 : Tree := (.leaf [o23x7935,o23x6778,o23x8167,o23x7001])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0208 : Tree := (.leaf
    [o23x6816,o23x6776,o23x7935,o23x7938,o23x6778,o23x6826])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0209 : Tree := (.leaf
    [o23x6776,o23x7935,o23x7938,o23x6778,o23x7001])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0210 : Tree := (.split [o23x6625, o23x6817, o23x7844,
    o23x6650, o23x6862, o23x6819, o23x6802, o23x7942,
   o23x6784, o23x6806, o23x6820, o23x7032, o23x7029] q23x11f4_part_0206 q23x11f4_part_0207
    q23x11f4_part_0208 q23x11f4_part_0209)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0211 : Tree := (.leaf [o23x6625, o23x6650])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0212 : Tree := (.leaf [o23x6710,o23x6954])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0213 : Tree := (.leaf [o23x6625,o23x6954,o23x6650,o23x6776])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0214 : Tree := (.leaf [o23x6710,o23x6954])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0215 : Tree := (.split [o23x6829, o23x7844, o23x7962,
    o23x7935, o23x6862, o23x6778, o23x6831, o23x7997,
   o23x6802, o23x7942, o23x6784, o23x7867, o23x7001] q23x11f4_part_0211 q23x11f4_part_0212
    q23x11f4_part_0213 q23x11f4_part_0214)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0216 : Tree := (.split [o23x7906, o23x7983, o23x7817,
    o23x7845, o23x6648, o23x6649, o23x7914, o23x6777,
   o23x7963, o23x6800, o23x7964, o23x8203, o23x7941, o23x6805, o23x8056, o23x7990, o23x7945,
   o23x7986, o23x7859, o23x7969, o23x7891, o23x8200, o23x7946, o23x7892, o23x7117, o23x6666,
   o23x6988, o23x7860, o23x8341, o23x8213, o23x7973, o23x7868, o23x7021, o23x6874, o23x7950,
   o23x7953, o23x7834, o23x8230, o23x8262, o23x8226, o23x6701, o23x7995, o23x7975, o23x7118,
   o23x6830] q23x11f4_part_0200 q23x11f4_part_0205 q23x11f4_part_0210 q23x11f4_part_0215)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0217 : Tree := (.leaf [o23x8226, o23x8268, o23x8345])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0218 : Tree := (.leaf
    [o23x6965,o23x6778,o23x8327,o23x8268,o23x8345])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0219 : Tree := (.leaf
    [o23x7935,o23x6778,o23x7942,o23x8327,o23x7954])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0220 : Tree := (.leaf [o23x6965,o23x6844,o23x6778,o23x8268])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0221 : Tree := (.split [o23x7906, o23x7841, o23x8200,
   o23x6871] q23x11f4_part_0217 q23x11f4_part_0218 q23x11f4_part_0219 q23x11f4_part_0220)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0222 : Tree := (.leaf [o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0223 : Tree := (.leaf [o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0224 : Tree := (.leaf [o23x7841])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0225 : Tree := (.leaf [o23x6823,o23x6715])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0226 : Tree := (.split
    [o23x7906,o23x8033,o23x6965,o23x6844,o23x6778] q23x11f4_part_0222 q23x11f4_part_0223
    q23x11f4_part_0224 q23x11f4_part_0225)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0227 : Tree := (.leaf [o23x6802])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0228 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0229 : Tree := (.leaf [o23x6802])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0230 : Tree := (.leaf [o23x6816])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0231 : Tree := (.split [o23x7906, o23x6776, o23x7935,
    o23x6778, o23x6833, o23x7942, o23x6823, o23x8327,
   o23x6900] q23x11f4_part_0227 q23x11f4_part_0228 q23x11f4_part_0229 q23x11f4_part_0230)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0232 : Tree := (.leaf [o23x7906])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0233 : Tree := (.leaf [o23x7906])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0234 : Tree := (.leaf [o23x7844,o23x8008,o23x7979])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0235 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0236 : Tree := (.split [o23x8033, o23x6965, o23x6816,
    o23x6844, o23x6776, o23x6778, o23x6833, o23x8009,
   o23x6784, o23x7999, o23x6878, o23x6823, o23x6877] q23x11f4_part_0232 q23x11f4_part_0233
    q23x11f4_part_0234 q23x11f4_part_0235)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0237 : Tree := (.split [o23x6829, o23x6710, o23x7845,
    o23x6649, o23x7914, o23x7962, o23x6954, o23x6872,
   o23x7964, o23x6831, o23x7997, o23x6781, o23x7941, o23x7945, o23x7986, o23x8012, o23x6820,
   o23x7946, o23x6711, o23x8054, o23x6949, o23x7867, o23x6666, o23x6988, o23x8141, o23x6874,
   o23x7058, o23x7001, o23x8165, o23x7995, o23x6832, o23x7118, o23x7913, o23x6736, o23x6952,
   o23x7978, o23x6971, o23x7957, o23x7960, o23x7961] q23x11f4_part_0221 q23x11f4_part_0226
    q23x11f4_part_0231 q23x11f4_part_0236)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0238 : Tree := (.split [o23x8006, o23x7984, o23x7848,
    o23x8021, o23x6694, o23x7889, o23x6827, o23x6932,
   o23x7940, o23x7965, o23x6749, o23x7894, o23x6783, o23x6768, o23x7042, o23x6706, o23x6984,
   o23x7968, o23x8319, o23x7987, o23x6696, o23x6658, o23x8051, o23x6986, o23x7876, o23x6769,
   o23x8323, o23x6977, o23x7901, o23x7947, o23x7068, o23x6957, o23x6667, o23x6811, o23x8042,
   o23x6958, o23x6812, o23x8002, o23x8267, o23x8018, o23x8338, o23x8339, o23x8340, o23x6841,
   o23x7024, o23x6966, o23x7980, o23x6978, o23x8118] q23x11f4_part_0174 q23x11f4_part_0195
    q23x11f4_part_0216 q23x11f4_part_0237)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0239 : Tree := (.leaf [o23x6783, o23x7866, o23x7856,
    o23x8051, o23x8054,
   o23x8153, o23x8241])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0240 : Tree := (.leaf
    [o23x6872,o23x7999,o23x7856,o23x8153,o23x8241])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0241 : Tree := (.leaf [o23x6872,o23x8051,o23x8054])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0242 : Tree := (.leaf [o23x8033,o23x6885])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0243 : Tree := (.split [o23x7906, o23x6648, o23x7984,
    o23x7889,
   o23x6654, o23x8266, o23x6871] q23x11f4_part_0239 q23x11f4_part_0240 q23x11f4_part_0241
    q23x11f4_part_0242)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0244 : Tree := (.leaf [o23x8033])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0245 : Tree := (.leaf [o23x8033,o23x7892])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0246 : Tree := (.leaf [o23x8033])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0247 : Tree := (.leaf [o23x8033,o23x7962])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0248 : Tree := (.split [o23x7906, o23x6872, o23x7888,
    o23x6757, o23x7999, o23x7856, o23x6885, o23x8238,
   o23x6900, o23x8266, o23x8153, o23x8241, o23x7995, o23x6744] q23x11f4_part_0244 q23x11f4_part_0245
    q23x11f4_part_0246 q23x11f4_part_0247)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0249 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0250 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0251 : Tree := (.leaf [o23x6778])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0252 : Tree := (.leaf [o23x6778,o23x6823])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0253 : Tree := (.split
    [o23x7906,o23x8033,o23x7962,o23x6872,o23x7999,o23x7995] q23x11f4_part_0249 q23x11f4_part_0250
    q23x11f4_part_0251 q23x11f4_part_0252)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0254 : Tree := (.leaf [o23x7906])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0255 : Tree := (.leaf [o23x7906,o23x8060])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0256 : Tree := (.leaf [o23x7906,o23x8060,o23x6778])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0257 : Tree := (.leaf [o23x8060,o23x6823,o23x6758])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0258 : Tree := (.split [o23x8033, o23x8151, o23x7962,
    o23x6872, o23x7999, o23x6914, o23x6807, o23x6884,
   o23x7945, o23x7986, o23x6885, o23x8238, o23x7995, o23x6744, o23x8156, o23x6971]
    q23x11f4_part_0254 q23x11f4_part_0255 q23x11f4_part_0256 q23x11f4_part_0257)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0259 : Tree := (.split [o23x8006, o23x6647, o23x6649,
    o23x7818, o23x6699, o23x6827, o23x6742, o23x6760,
   o23x7968, o23x8280, o23x8319, o23x8323, o23x8155, o23x7901, o23x7001, o23x7052, o23x8267,
   o23x6966, o23x8142, o23x6936, o23x8139] q23x11f4_part_0243 q23x11f4_part_0248 q23x11f4_part_0253
    q23x11f4_part_0258)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0260 : Tree := (.leaf [o23x7906, o23x7892])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0261 : Tree := (.leaf [o23x7906,o23x6911,o23x8084])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0262 : Tree := (.leaf [o23x7906,o23x7962])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0263 : Tree := (.leaf [o23x6911,o23x8084])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0264 : Tree := (.split [o23x6649, o23x7818, o23x8284]
    q23x11f4_part_0260 q23x11f4_part_0261 q23x11f4_part_0262 q23x11f4_part_0263)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0265 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0266 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0267 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0268 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0269 : Tree := (.split
    [o23x7818,o23x6911,o23x8084,o23x8237,o23x7044] q23x11f4_part_0265 q23x11f4_part_0266
    q23x11f4_part_0267 q23x11f4_part_0268)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0270 : Tree := (.leaf [o23x6823,o23x7945])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0271 : Tree := (.leaf [o23x6911,o23x8084,o23x8237])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0272 : Tree := (.leaf [o23x6911,o23x8084,o23x7945])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0273 : Tree := (.leaf [o23x6911,o23x8084,o23x8237])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0274 : Tree := (.split [o23x6649,o23x7818,o23x7962]
    q23x11f4_part_0270 q23x11f4_part_0271 q23x11f4_part_0272 q23x11f4_part_0273)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0275 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0276 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0277 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0278 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0279 : Tree := (.split [o23x6911,o23x8084,o23x8237,o23x8153]
    q23x11f4_part_0275 q23x11f4_part_0276 q23x11f4_part_0277 q23x11f4_part_0278)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0280 : Tree := (.split [o23x8033, o23x6703, o23x6647,
    o23x6846, o23x8151, o23x8060, o23x6872, o23x6757,
   o23x6742, o23x8250, o23x6804, o23x7999, o23x7006, o23x6914, o23x6807, o23x6884, o23x7968,
   o23x8280, o23x6808, o23x6758, o23x6885, o23x6715, o23x8155, o23x6900, o23x8065, o23x6974,
   o23x8266, o23x8349, o23x7995, o23x8267, o23x8156, o23x6971, o23x6966, o23x8142]
    q23x11f4_part_0264 q23x11f4_part_0269 q23x11f4_part_0274 q23x11f4_part_0279)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0281 : Tree := (.leaf [o23x7906, o23x6760])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0282 : Tree := (.leaf [o23x7906,o23x6684])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0283 : Tree := (.leaf [o23x7906,o23x8014])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0284 : Tree := (.leaf
    [o23x7845,o23x6742,o23x8000,o23x8014,o23x8015,o23x6877,o23x6976,o23x7960])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0285 : Tree := (.split [o23x6647, o23x7889, o23x6715,
    o23x8267] q23x11f4_part_0281 q23x11f4_part_0282 q23x11f4_part_0283 q23x11f4_part_0284)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0286 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0287 : Tree := (.leaf [o23x6758])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0288 : Tree := (.leaf [o23x7960])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0289 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0290 : Tree := (.split
    [o23x6647,o23x8060,o23x6742,o23x8000,o23x6715,o23x6684,o23x6744,o23x8156] q23x11f4_part_0286
    q23x11f4_part_0287 q23x11f4_part_0288 q23x11f4_part_0289)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0291 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0292 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0293 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0294 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0295 : Tree := (.split [o23x7845, o23x6776, o23x6833,
    o23x6768, o23x6706, o23x8000, o23x8014, o23x6666,
   o23x8015, o23x7037, o23x6877, o23x7957] q23x11f4_part_0291 q23x11f4_part_0292 q23x11f4_part_0293
    q23x11f4_part_0294)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0296 : Tree := (.leaf [o23x6768, o23x6706])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0297 : Tree := (.leaf [o23x8156,o23x7958])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0298 : Tree := (.leaf [o23x6776,o23x8057,o23x6706])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0299 : Tree := (.leaf [o23x6776,o23x8057,o23x6950])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0300 : Tree := (.split [o23x8060, o23x6833, o23x8000,
    o23x7037, o23x6744, o23x6877, o23x7957, o23x6976,
   o23x7960] q23x11f4_part_0296 q23x11f4_part_0297 q23x11f4_part_0298 q23x11f4_part_0299)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0301 : Tree := (.split [o23x8033, o23x8006, o23x6846,
    o23x6649, o23x6844, o23x7962, o23x6872, o23x7984,
   o23x6778, o23x6757, o23x7997, o23x6932, o23x6804, o23x7999, o23x6823, o23x6807, o23x7945,
   o23x7986, o23x6808, o23x6711, o23x7901, o23x7995, o23x6901, o23x6971, o23x6966, o23x8142,
   o23x8143] q23x11f4_part_0285 q23x11f4_part_0290 q23x11f4_part_0295 q23x11f4_part_0300)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0302 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0303 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0304 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0305 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0306 : Tree := (.split [o23x6647, o23x6911,
   o23x6742, o23x7968, o23x7945, o23x6684] q23x11f4_part_0302 q23x11f4_part_0303 q23x11f4_part_0304
    q23x11f4_part_0305)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0307 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0308 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0309 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0310 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0311 : Tree := (.split
    [o23x6647,o23x6911,o23x6742,o23x8237,o23x7968,o23x8349] q23x11f4_part_0307 q23x11f4_part_0308
    q23x11f4_part_0309 q23x11f4_part_0310)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0312 : Tree := (.leaf [o23x6684])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0313 : Tree := (.leaf [o23x7968,o23x6758,o23x8096,o23x6684])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0314 : Tree := (.leaf [o23x8057,o23x6877,o23x6966,o23x7958])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0315 : Tree := (.leaf [o23x6758,o23x8096,o23x6684])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0316 : Tree := (.split [o23x6911,o23x7945,o23x7886]
    q23x11f4_part_0312 q23x11f4_part_0313 q23x11f4_part_0314 q23x11f4_part_0315)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0317 : Tree := (.leaf [o23x7968])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0318 : Tree := (.leaf [o23x7968])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0319 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0320 : Tree := (.leaf [o23x8022])
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0321 : Tree := (.split
    [o23x6911,o23x7945,o23x6758,o23x8096,o23x6684,o23x7886] q23x11f4_part_0317 q23x11f4_part_0318
    q23x11f4_part_0319 q23x11f4_part_0320)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0322 : Tree := (.split [o23x8033, o23x6703, o23x6846,
    o23x6649, o23x8151, o23x7962, o23x8060, o23x6872,
   o23x6757, o23x7997, o23x8084, o23x6804, o23x7999, o23x6914, o23x6823, o23x6807, o23x6884,
   o23x8280, o23x6808, o23x8000, o23x6711, o23x6715, o23x8155, o23x6900, o23x6974, o23x8153,
   o23x7995, o23x8267, o23x6744, o23x8156, o23x6971, o23x8142] q23x11f4_part_0306 q23x11f4_part_0311
    q23x11f4_part_0316 q23x11f4_part_0321)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0323 : Tree := (.split [o23x6829, o23x6965, o23x6710,
    o23x7842, o23x7843, o23x7914, o23x6954, o23x7848,
   o23x7964, o23x8318, o23x8144, o23x8009, o23x7121, o23x6878, o23x7042, o23x8327, o23x7855,
   o23x8012, o23x6820, o23x7876, o23x6977, o23x8098, o23x7867, o23x8320, o23x8140, o23x8141,
   o23x8346, o23x7068, o23x7912, o23x6902, o23x8268, o23x7976, o23x6832, o23x7118, o23x6830,
   o23x6794, o23x8317, o23x8347, o23x7122, o23x8145, o23x7102, o23x7103, o23x7980, o23x8348]
    q23x11f4_part_0259 q23x11f4_part_0280 q23x11f4_part_0301 q23x11f4_part_0322)
/-- Generated certificate helper. -/
noncomputable def q23x11f4_part_0324 : Tree := (.split [] q23x11f4_part_0084
    q23x11f4_part_0153 q23x11f4_part_0238 q23x11f4_part_0323)

/-- Generated certificate tree. -/
noncomputable def q23x11f4 : Tree := q23x11f4_part_0324
theorem okq23x11f4 : (covered 23 dirs23 (5, 3, 3) (0, 0, 1) (1, 1, 0) q23x11f4 |||
  (sunMask% [
      "8z137/8z65/4z81/102000000004z23/2z52/c2z13/4201z148/800022006088z40/2008220000",
      "0000040d8042360108b0000800002000000006z27/1100000004z16/54z11/4z37/142z145/100",
      "0008000000001z24/8z34/1z18/401z44/1z63/1z137/100011z55/80094000450001z10/10001",
      "000000002z49/4z56/800002z46/41z18/1420500004z15/860200000cz14/41z81/8800806002",
      "8z14/10008z45/74029z10/14021400840042z29/10880c0002300000800008z57/10100800805",
      "cz31/4z17/10100000060328000800000000301004az25/4145a00008z526/4z114/cz14/48020",
      "000000040100000000100003000000001z39/8z140/100001z191/e00000030100000003823044",
      "0008z20/a040000000008z115/2010000000044z23/8z45/21z19/20020000000020a020060000",
      "000040002z52/2004z84/42002z24/21z20/4z45/48z18/20200480000000001z364/4z11/5000",
      "000002z1411/c8400000000108z13/4z111/8z206/8z343/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
