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


/-- Subdivision tree `q23x11f2` for the tripleq23x11face2 case. -/
noncomputable def q23x11f2_part_0000 : Tree := (.leaf [o23x6657])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0001 : Tree := (.leaf [o23x7821,o23x6657])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0002 : Tree := (.leaf [o23x6657])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0003 : Tree := (.leaf [o23x7025])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0004 : Tree := (.split [o23x7819, o23x6627, o23x6656,
    o23x6660, o23x7858, o23x8051, o23x7867,
    o23x7862] q23x11f2_part_0000 q23x11f2_part_0001 q23x11f2_part_0002 q23x11f2_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0005 : Tree := (.leaf [o23x7869])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0006 : Tree := (.leaf [o23x7025,o23x7870,o23x7010,o23x7128])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0007 : Tree := (.leaf [o23x7025,o23x8011,o23x7010])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0008 : Tree := (.leaf [o23x8011,o23x8051])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0009 : Tree := (.split [o23x7819, o23x6627, o23x7821,
    o23x6656, o23x6657, o23x6660, o23x7858, o23x7862,
   o23x7903] q23x11f2_part_0005 q23x11f2_part_0006 q23x11f2_part_0007 q23x11f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0010 : Tree := (.leaf [o23x6660,
   o23x7862])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0011 : Tree := (.leaf [o23x6657,o23x7010,o23x6660,o23x7862])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0012 : Tree := (.leaf
    [o23x8021,o23x6851,o23x6805,o23x7945,o23x6810])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0013 : Tree := (.leaf [o23x8021,o23x6851,o23x6805,o23x7131])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0014 : Tree := (.split [o23x7025, o23x7819, o23x8104,
    o23x8126, o23x8011, o23x7858, o23x8051] q23x11f2_part_0010 q23x11f2_part_0011 q23x11f2_part_0012
    q23x11f2_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0015 : Tree := (.leaf [o23x7819, o23x8021, o23x6660,
   o23x7858])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0016 : Tree := (.leaf [o23x7819,o23x8011,o23x6660,o23x7858])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0017 : Tree := (.leaf [o23x8021,o23x6932,o23x8011])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0018 : Tree := (.leaf
    [o23x8021,o23x6827,o23x6932,o23x8011,o23x8141])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0019 : Tree := (.split [o23x7025, o23x8104, o23x8051,
    o23x7862, o23x8168] q23x11f2_part_0015 q23x11f2_part_0016 q23x11f2_part_0017 q23x11f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0020 : Tree := (.split [o23x6965, o23x7817, o23x6625,
    o23x7842, o23x7843, o23x6647,
    o23x6648, o23x6649, o23x7818, o23x7847, o23x6650, o23x6651, o23x7848, o23x6652, o23x7849,
    o23x7850, o23x7940, o23x6781, o23x7007, o23x7866, o23x7875, o23x7855, o23x7856, o23x6658,
    o23x6659, o23x7857, o23x6661, o23x6662, o23x6665, o23x6666, o23x7860, o23x6633, o23x7868,
    o23x8115, o23x7831, o23x8167, o23x7948, o23x8042, o23x7835, o23x7001, o23x6790, o23x6734,
    o23x6681] q23x11f2_part_0004 q23x11f2_part_0009 q23x11f2_part_0014 q23x11f2_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0021 : Tree := (.leaf [o23x6649, o23x7870, o23x8131,
    o23x7948])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0022 : Tree := (.leaf [o23x7870,o23x6826])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0023 : Tree := (.leaf [o23x7870,o23x8131,o23x6826])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0024 : Tree := (.leaf
    [o23x6649,o23x7870,o23x8131,o23x7948,o23x6681])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0025 : Tree := (.split [o23x6965, o23x6625,
   o23x6627, o23x6751, o23x7866, o23x7855, o23x7868, o23x7831, o23x7862, o23x6689]
    q23x11f2_part_0021 q23x11f2_part_0022 q23x11f2_part_0023 q23x11f2_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0026 : Tree := (.leaf [o23x6625, o23x6687])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0027 : Tree := (.leaf
    [o23x6625,o23x8172,o23x8173,o23x6687,o23x7925])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0028 : Tree := (.leaf [o23x8172,o23x8173,o23x7925])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0029 : Tree := (.leaf [o23x6625,o23x8131])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0030 : Tree := (.split [o23x6817, o23x7819, o23x6627,
    o23x7019, o23x7870, o23x6751, o23x6944, o23x6826,
   o23x7041, o23x7831, o23x7871, o23x7835, o23x8171] q23x11f2_part_0026 q23x11f2_part_0027
    q23x11f2_part_0028 q23x11f2_part_0029)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0031 : Tree := (.leaf [o23x6625, o23x7868])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0032 : Tree := (.leaf [o23x8172,o23x7879,o23x8174])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0033 : Tree := (.leaf [o23x8172,o23x7879])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0034 : Tree := (.leaf [o23x7130,o23x8051,o23x7868])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0035 : Tree := (.split [o23x6965, o23x8173, o23x6817,
    o23x7848, o23x8005, o23x6851, o23x8131, o23x7866,
   o23x6944, o23x8167, o23x6790] q23x11f2_part_0031 q23x11f2_part_0032 q23x11f2_part_0033
    q23x11f2_part_0034)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0036 : Tree := (.leaf [o23x6649, o23x8104, o23x8051,
    o23x7862])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0037 : Tree := (.leaf [o23x6817,o23x8005])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0038 : Tree := (.leaf [o23x8173,o23x8104,o23x8051,o23x7862])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0039 : Tree := (.leaf
    [o23x6649,o23x8005,o23x8021,o23x8104,o23x8051])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0040 : Tree := (.split [o23x6965, o23x6625, o23x6851,
    o23x8131, o23x7866, o23x6810, o23x7868, o23x7831,
   o23x8167, o23x6790, o23x6681] q23x11f2_part_0036 q23x11f2_part_0037 q23x11f2_part_0038
    q23x11f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0041 : Tree := (.split [o23x7025, o23x7905, o23x7817,
    o23x6626, o23x6647, o23x8127, o23x7818, o23x7847,
   o23x7887, o23x6652, o23x8126, o23x7890, o23x7007, o23x7822, o23x6824, o23x8169, o23x7990,
   o23x7875, o23x6657, o23x8011, o23x7010, o23x7856, o23x6659, o23x6660, o23x6992, o23x6661,
   o23x7859, o23x7969, o23x7899, o23x7993, o23x7860, o23x8170, o23x7120, o23x7829, o23x8115,
   o23x7013, o23x6998, o23x6869, o23x7838, o23x7904, o23x7902] q23x11f2_part_0025 q23x11f2_part_0030
    q23x11f2_part_0035 q23x11f2_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0043 : Tree := (.leaf [o23x8173])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0044 : Tree := (.leaf [o23x8173])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0046 : Tree := (.split [o23x7817,
   o23x6625, o23x6647, o23x6648, o23x7818, o23x7847, o23x7848, o23x8104, o23x6652, o23x7850,
   o23x6661, o23x7860, o23x7829] q23x11f2_part_0042 q23x11f2_part_0043 q23x11f2_part_0044
    q23x11f2_part_0045)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0047 : Tree := (.leaf [o23x6625, o23x8104])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0048 : Tree := (.leaf [o23x8172,o23x6817,o23x7879,o23x6899])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0049 : Tree := (.leaf [o23x6625,o23x8172,o23x6817])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0050 : Tree := (.leaf [o23x6625,o23x8104])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0051 : Tree := (.split [o23x7817, o23x8173, o23x6647,
    o23x7818, o23x7847, o23x7848, o23x6652, o23x6944,
   o23x6661, o23x7860, o23x8170, o23x7838, o23x7904] q23x11f2_part_0047 q23x11f2_part_0048
    q23x11f2_part_0049 q23x11f2_part_0050)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0052 : Tree := (.leaf [o23x7817,
   o23x6652, o23x6661])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0053 : Tree := (.leaf [o23x7817,o23x6661,o23x6640])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0054 : Tree := (.leaf [o23x6661,o23x7953])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0055 : Tree := (.leaf [o23x7817,o23x6652])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0056 : Tree := (.split [o23x8003, o23x6899, o23x6944,
    o23x7031, o23x8176, o23x7160, o23x7021] q23x11f2_part_0052 q23x11f2_part_0053 q23x11f2_part_0054
    q23x11f2_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0057 : Tree := (.leaf [o23x6661])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0058 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0059 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0060 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0061 : Tree := (.split
    [o23x8003,o23x7817,o23x6647,o23x7847,o23x6652] q23x11f2_part_0057 q23x11f2_part_0058
    q23x11f2_part_0059 q23x11f2_part_0060)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0062 : Tree := (.split [o23x7025, o23x6965, o23x7905,
    o23x6821, o23x8005, o23x8021, o23x6851, o23x8126,
   o23x7890, o23x8131, o23x6824, o23x7866, o23x8169, o23x7875, o23x8011, o23x7010, o23x7856,
   o23x6659, o23x6820, o23x6992, o23x8051, o23x6662, o23x6810, o23x8115, o23x6996, o23x8167,
   o23x8175, o23x6998, o23x8110, o23x7001, o23x6790, o23x6791, o23x7902] q23x11f2_part_0046
    q23x11f2_part_0051 q23x11f2_part_0056 q23x11f2_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0063 : Tree := (.leaf [o23x8141, o23x8168])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0064 : Tree := (.leaf [o23x7831,o23x7131,o23x8168])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0065 : Tree := (.leaf [o23x7131,o23x8181])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0066 : Tree := (.leaf [o23x7968,o23x7131,o23x8168])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0067 : Tree := (.split [o23x6649, o23x7849, o23x8179,
    o23x8180, o23x8011,
   o23x8115] q23x11f2_part_0063 q23x11f2_part_0064 q23x11f2_part_0065 q23x11f2_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0068 : Tree := (.leaf [o23x6649,
   o23x7831])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0069 : Tree := (.leaf [o23x6649,o23x7945])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0070 : Tree := (.leaf [o23x7905,o23x7945,o23x8181])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0071 : Tree := (.leaf [o23x6649,o23x7945,o23x8181])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0072 : Tree := (.split [o23x6821, o23x7818, o23x7890,
    o23x8011, o23x8115, o23x7131, o23x6998] q23x11f2_part_0068 q23x11f2_part_0069 q23x11f2_part_0070
    q23x11f2_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0073 : Tree := (.leaf [o23x8126,o23x6730])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0074 : Tree := (.leaf [o23x7905,o23x8126])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0075 : Tree := (.leaf [o23x7905,o23x6816])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0076 : Tree := (.leaf [o23x6816,o23x8128])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0077 : Tree := (.split
    [o23x6821,o23x8011,o23x7945,o23x8115,o23x6998,o23x8181] q23x11f2_part_0073 q23x11f2_part_0074
    q23x11f2_part_0075 q23x11f2_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0078 : Tree := (.leaf [o23x6649,o23x8180,o23x8115,o23x8168])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0079 : Tree := (.leaf [o23x6649,o23x8011,o23x7945,o23x8115])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0080 : Tree := (.leaf [o23x7945,o23x8115,o23x6998,o23x8128])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0081 : Tree := (.leaf [o23x7945,o23x6957,o23x8128,o23x8182])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0082 : Tree := (.split [o23x6821,o23x7968,o23x6730,o23x7131]
    q23x11f2_part_0078 q23x11f2_part_0079 q23x11f2_part_0080 q23x11f2_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0083 : Tree := (.split [o23x7906, o23x6965, o23x7817,
    o23x6625, o23x6647, o23x6648, o23x7847, o23x6650,
   o23x6651, o23x7848, o23x8021, o23x8104, o23x6851, o23x6652, o23x7850, o23x6932, o23x7007,
   o23x6824, o23x7866, o23x6805, o23x8177, o23x7856, o23x6820, o23x6992, o23x6661, o23x8051,
   o23x6662, o23x7860, o23x7829, o23x8167, o23x7032, o23x8042, o23x8178, o23x7834, o23x8110,
   o23x7001, o23x7975, o23x6793] q23x11f2_part_0067 q23x11f2_part_0072 q23x11f2_part_0077
    q23x11f2_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0084 : Tree := (.split [o23x7841, o23x6645, o23x6646,
    o23x7844, o23x7845, o23x6862, o23x7896,
    o23x6653, o23x6981, o23x7894, o23x7852, o23x6655, o23x6942, o23x8056, o23x6983, o23x6984,
    o23x8159, o23x6985, o23x6986, o23x7824, o23x6987, o23x6988, o23x7861, o23x6864, o23x8160,
    o23x7901, o23x6874, o23x6989, o23x6667, o23x8161, o23x8162, o23x6668, o23x7863, o23x8163,
    o23x7112, o23x7836, o23x8164, o23x8165, o23x6643, o23x6991, o23x7913, o23x7016, o23x8166,
    o23x7141, o23x8120] q23x11f2_part_0020 q23x11f2_part_0041 q23x11f2_part_0062 q23x11f2_part_0083)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0085 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0086 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0087 : Tree := (.leaf [o23x7096,o23x6948,o23x6805,o23x8193])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0088 : Tree := (.leaf [o23x6647,o23x7819,o23x6627,o23x6805])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0089 : Tree := (.split [o23x7841, o23x7817, o23x6751,
    o23x7859,
   o23x7120, o23x7925, o23x8191, o23x8192, o23x6869, o23x7836] q23x11f2_part_0085 q23x11f2_part_0086
    q23x11f2_part_0087 q23x11f2_part_0088)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0090 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0091 : Tree := (.leaf [o23x7096, o23x6899, o23x6657,
    o23x7859, o23x8192, o23x7884])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0092 : Tree := (.leaf
    [o23x7096,o23x6899,o23x7859,o23x8197,o23x8192,o23x7884,o23x8198])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0093 : Tree := (.leaf
    [o23x8199,o23x7096,o23x6899,o23x8200,o23x6865,o23x8016,o23x8198])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0094 : Tree := (.leaf [o23x6899,o23x7823,o23x7859,o23x8192])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0095 : Tree := (.split [o23x7841, o23x6948, o23x8194,
    o23x6674, o23x8195, o23x6989, o23x8196, o23x8193] q23x11f2_part_0091 q23x11f2_part_0092
    q23x11f2_part_0093 q23x11f2_part_0094)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0096 : Tree := (.leaf [o23x6647, o23x6655, o23x8131,
    o23x7120, o23x6869])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0097 : Tree := (.leaf [o23x6751,o23x6948,o23x6869])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0098 : Tree := (.leaf [o23x6851,o23x6899,o23x8195,o23x7925])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0099 : Tree := (.leaf [o23x6851,o23x6655,o23x8131,o23x7120])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0100 : Tree := (.split [o23x7841, o23x7817, o23x6805,
    o23x7856, o23x7859, o23x6989, o23x8196, o23x8193] q23x11f2_part_0096 q23x11f2_part_0097
    q23x11f2_part_0098 q23x11f2_part_0099)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0101 : Tree := (.split [o23x7844, o23x7845, o23x7847,
    o23x7879, o23x6653,
   o23x7161, o23x7870, o23x6981, o23x7890, o23x7851, o23x7822, o23x6824, o23x8185, o23x7875,
   o23x7130, o23x8186, o23x8187, o23x8170, o23x6864, o23x8115, o23x8188, o23x8174, o23x8162,
   o23x8189, o23x6998, o23x8190, o23x8164] q23x11f2_part_0089 q23x11f2_part_0090 q23x11f2_part_0095
    q23x11f2_part_0100)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0102 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0103 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0104 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0105 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0106 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0107 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0108 : Tree := (.split [o23x8003, o23x8004, o23x8203,
    o23x6904, o23x8204, o23x7082, o23x7127, o23x8205,
   o23x7884] q23x11f2_part_0104 q23x11f2_part_0105 q23x11f2_part_0106 q23x11f2_part_0107)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0109 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0110 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0111 : Tree := (.leaf
    [o23x7841,o23x7087,o23x7167,o23x7869,o23x7127,o23x7884,o23x8206])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0112 : Tree := (.leaf
    [o23x7841,o23x8200,o23x6864,o23x7869,o23x7127,o23x8164])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0113 : Tree := (.split [o23x8053, o23x8203, o23x6824,
    o23x6899, o23x8204, o23x8185, o23x7826, o23x6865,
   o23x6922] q23x11f2_part_0109 q23x11f2_part_0110 q23x11f2_part_0111 q23x11f2_part_0112)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0114 : Tree := (.split [o23x6698, o23x6673, o23x7879,
    o23x8199, o23x6628, o23x7870, o23x6981, o23x6948,
   o23x7890, o23x7851, o23x7822, o23x6805, o23x8194, o23x7875, o23x6674, o23x7097, o23x7130,
   o23x8132, o23x8186, o23x8195, o23x8201, o23x8176, o23x8170, o23x8197, o23x8191, o23x6866,
   o23x8189, o23x8190, o23x8196, o23x6953, o23x8198, o23x8202] q23x11f2_part_0102 q23x11f2_part_0103
    q23x11f2_part_0108 q23x11f2_part_0113)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0115 : Tree := (.leaf [o23x6851, o23x6653, o23x6864,
    o23x8016])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0116 : Tree := (.leaf [o23x8003,o23x8064])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0117 : Tree := (.leaf [o23x8003,o23x6938,o23x8064,o23x8016])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0118 : Tree := (.leaf
    [o23x6938,o23x6851,o23x6653,o23x8064,o23x8016])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0119 : Tree := (.split [o23x7845, o23x7879, o23x7870,
   o23x8209, o23x7822, o23x8194, o23x7875, o23x7097, o23x7826, o23x7971, o23x8170, o23x8190]
    q23x11f2_part_0115 q23x11f2_part_0116 q23x11f2_part_0117 q23x11f2_part_0118)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0120 : Tree := (.leaf [o23x7097])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0121 : Tree := (.leaf [o23x7097,o23x7138])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0122 : Tree := (.leaf [o23x7091,o23x7138])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0123 : Tree := (.leaf [o23x7097,o23x7138])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0124 : Tree := (.split
    [o23x8003,o23x8004,o23x6938,o23x7879,o23x8194,o23x8064,o23x6634] q23x11f2_part_0120
    q23x11f2_part_0121 q23x11f2_part_0122 q23x11f2_part_0123)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0125 : Tree := (.leaf
    [o23x8003,o23x6853,o23x6938,o23x6913,o23x8115])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0126 : Tree := (.leaf [o23x7879, o23x8194, o23x8190])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0127 : Tree := (.leaf [o23x8003,o23x7879,o23x7138])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0128 : Tree := (.leaf [o23x8003,o23x6853,o23x6913])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0129 : Tree := (.leaf [o23x8003,o23x6853])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0130 : Tree := (.split [o23x6702, o23x6938, o23x7845,
    o23x6851, o23x8082, o23x6674, o23x7082, o23x8064,
   o23x7826, o23x7971, o23x7027, o23x8016, o23x8178] q23x11f2_part_0126 q23x11f2_part_0127
    q23x11f2_part_0128 q23x11f2_part_0129)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0131 : Tree := (.split [o23x7841, o23x8199, o23x6628,
    o23x6801, o23x7939, o23x8053, o23x8203, o23x6948,
   o23x8062, o23x6805, o23x6899, o23x8204, o23x7130, o23x8132, o23x8186, o23x7891, o23x8200,
   o23x8077, o23x8207, o23x7869, o23x6989, o23x7127, o23x6865, o23x6866, o23x6931, o23x8208,
   o23x7952, o23x8206, o23x8196, o23x6953, o23x8198] q23x11f2_part_0119 q23x11f2_part_0124
    q23x11f2_part_0125 q23x11f2_part_0130)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0132 : Tree := (.leaf [o23x7817, o23x8021, o23x7870,
   o23x8185, o23x8051, o23x8187])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0133 : Tree := (.leaf
    [o23x8185,o23x6674,o23x7859,o23x8200,o23x8187])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0134 : Tree := (.leaf [o23x8021,o23x6674,o23x8051,o23x8200])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0135 : Tree := (.leaf
    [o23x7817,o23x6650,o23x8051,o23x8200,o23x7860])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0136 : Tree := (.split [o23x7847, o23x7879, o23x7894,
    o23x7851, o23x6655, o23x7822, o23x7866, o23x7856,
   o23x8186, o23x7900, o23x8167, o23x6998, o23x6790] q23x11f2_part_0132 q23x11f2_part_0133
    q23x11f2_part_0134 q23x11f2_part_0135)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0137 : Tree := (.leaf [o23x7866, o23x8185, o23x8195,
   o23x8187, o23x8174, o23x8164])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0138 : Tree := (.leaf
    [o23x8199,o23x8194,o23x8185,o23x8195,o23x7127,o23x8164,o23x8198])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0139 : Tree := (.leaf
    [o23x6938,o23x8199,o23x8194,o23x8064,o23x7971,o23x8211,o23x8206])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0140 : Tree := (.leaf [o23x6938,o23x7866,o23x7971,o23x8167])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0141 : Tree := (.split [o23x7879, o23x6628, o23x7870,
    o23x6948, o23x7851, o23x7822, o23x6674, o23x7097,
   o23x7130, o23x8186, o23x8200, o23x8170, o23x7869] q23x11f2_part_0137 q23x11f2_part_0138
    q23x11f2_part_0139 q23x11f2_part_0140)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0142 : Tree := (.leaf [o23x8003, o23x7879, o23x6998])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0143 : Tree := (.leaf
    [o23x8028,o23x7879,o23x8199,o23x6674,o23x8208])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0144 : Tree := (.leaf [o23x8003,o23x8028,o23x8199,o23x7082])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0145 : Tree := (.leaf [o23x8003,o23x8028,o23x7021,o23x6814])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0146 : Tree := (.split [o23x6938, o23x8062, o23x7130,
    o23x8051, o23x7020, o23x8200, o23x7040, o23x8064,
   o23x7971, o23x7027, o23x8167, o23x8211, o23x6931] q23x11f2_part_0142 q23x11f2_part_0143
    q23x11f2_part_0144 q23x11f2_part_0145)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0147 : Tree := (.leaf [o23x7941, o23x7856,
   o23x7031, o23x8189, o23x6998])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0148 : Tree := (.leaf [o23x7879,o23x6998])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0149 : Tree := (.leaf [o23x7020,o23x7031,o23x7040,o23x7021])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0150 : Tree := (.leaf
    [o23x7941,o23x6820,o23x7020,o23x7031,o23x7021,o23x6998])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0151 : Tree := (.split [o23x8003, o23x6650, o23x7894,
    o23x8051, o23x8200, o23x8167] q23x11f2_part_0147 q23x11f2_part_0148 q23x11f2_part_0149
    q23x11f2_part_0150)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0152 : Tree := (.split [o23x7841, o23x7844, o23x7845,
    o23x6851, o23x6653, o23x7939, o23x8053, o23x7890,
   o23x8131, o23x6805, o23x6899, o23x7875, o23x7891, o23x8176, o23x6864, o23x8115, o23x8188,
   o23x6989, o23x8162, o23x7112, o23x8016, o23x8178, o23x8210, o23x8190, o23x8196, o23x8193]
    q23x11f2_part_0136 q23x11f2_part_0141 q23x11f2_part_0146 q23x11f2_part_0151)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0153 : Tree := (.split [o23x7025, o23x7905, o23x8172,
    o23x8173, o23x6817, o23x6626, o23x8127, o23x7887,
   o23x6862, o23x7019, o23x7896, o23x8055, o23x8126, o23x7852, o23x8169, o23x6944, o23x7010,
   o23x6661, o23x7969, o23x6810, o23x7041, o23x8001, o23x7825, o23x7908, o23x7993, o23x6987,
   o23x6988, o23x6924, o23x6994, o23x7160, o23x8183, o23x6636, o23x7926, o23x7152, o23x8163,
   o23x8119, o23x6999, o23x8184] q23x11f2_part_0101 q23x11f2_part_0114 q23x11f2_part_0131
    q23x11f2_part_0152)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0154 : Tree := (.leaf [o23x6981, o23x7941, o23x6820,
    o23x6661, o23x6955,
   o23x7160, o23x7152])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0155 : Tree := (.leaf
    [o23x8028,o23x6883,o23x6661,o23x7160,o23x7152])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0156 : Tree := (.leaf [o23x6853,o23x8064])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0157 : Tree := (.leaf [o23x8028,o23x6820,o23x6955])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0158 : Tree := (.split [o23x7025, o23x7845, o23x6862,
    o23x6694,
   o23x7890, o23x7027, o23x8163] q23x11f2_part_0154 q23x11f2_part_0155 q23x11f2_part_0156
    q23x11f2_part_0157)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0159 : Tree := (.leaf [o23x6853])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0160 : Tree := (.leaf [o23x6853,o23x7891])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0161 : Tree := (.leaf [o23x6853,o23x6799])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0162 : Tree := (.leaf [o23x6853])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0163 : Tree := (.split [o23x7025, o23x6673, o23x8028,
    o23x8055, o23x6883, o23x6661, o23x7040, o23x8064,
   o23x7971, o23x7160, o23x7152, o23x6931, o23x8119] q23x11f2_part_0159 q23x11f2_part_0160
    q23x11f2_part_0161 q23x11f2_part_0162)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0164 : Tree := (.leaf [o23x7025])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0165 : Tree := (.leaf [o23x7025,o23x8199])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0166 : Tree := (.leaf [o23x6880,o23x7998,o23x8132])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0167 : Tree := (.leaf [o23x7025,o23x6880,o23x7938])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0168 : Tree := (.split [o23x6853, o23x6938, o23x8028,
    o23x6799, o23x8082, o23x6883, o23x8062, o23x8032,
   o23x7031, o23x6786, o23x7040, o23x8064, o23x6931, o23x8119, o23x7035, o23x8220, o23x8048]
    q23x11f2_part_0164 q23x11f2_part_0165 q23x11f2_part_0166 q23x11f2_part_0167)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0171 : Tree := (.leaf [o23x7938,o23x7998])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0172 : Tree := (.leaf [o23x7938])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0173 : Tree := (.split
    [o23x7025,o23x6853,o23x8028,o23x6799,o23x6883,o23x6931] q23x11f2_part_0169 q23x11f2_part_0170
    q23x11f2_part_0171 q23x11f2_part_0172)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0174 : Tree := (.split [o23x7844, o23x6626, o23x7846,
    o23x6821, o23x7887, o23x8104, o23x8218, o23x8126,
   o23x6805, o23x7020, o23x6810, o23x7041, o23x6946, o23x7021, o23x8167, o23x6866, o23x8175,
   o23x8219, o23x6964, o23x7024, o23x7981] q23x11f2_part_0158 q23x11f2_part_0163 q23x11f2_part_0168
    q23x11f2_part_0173)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0175 : Tree := (.leaf [o23x7025, o23x7891])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0176 : Tree := (.leaf [o23x7025,o23x8081,o23x6913])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0177 : Tree := (.leaf [o23x8081,o23x6913])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0178 : Tree := (.leaf [o23x7025,o23x6799])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0179 : Tree := (.split [o23x7844, o23x6626, o23x8208]
    q23x11f2_part_0175 q23x11f2_part_0176 q23x11f2_part_0177 q23x11f2_part_0178)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0184 : Tree := (.split [o23x8081,o23x6913,o23x7158,o23x7160]
    q23x11f2_part_0180 q23x11f2_part_0181 q23x11f2_part_0182 q23x11f2_part_0183)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0189 : Tree := (.split [o23x8081,o23x6913,o23x7158,o23x7160]
    q23x11f2_part_0185 q23x11f2_part_0186 q23x11f2_part_0187 q23x11f2_part_0188)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0190 : Tree := (.leaf [o23x7998,o23x6786])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0191 : Tree := (.leaf [o23x8081,o23x6913,o23x7158])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0192 : Tree := (.leaf [o23x8081,o23x6913,o23x7158])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0193 : Tree := (.leaf [o23x8081,o23x6913,o23x6786])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0194 : Tree := (.split [o23x7844,o23x6626,o23x6799]
    q23x11f2_part_0190 q23x11f2_part_0191 q23x11f2_part_0192 q23x11f2_part_0193)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0195 : Tree := (.split [o23x6853, o23x6938, o23x8023,
    o23x6698, o23x8127, o23x8028, o23x8199, o23x8055,
   o23x8218, o23x8082, o23x8203, o23x6883, o23x8221, o23x6948, o23x8062, o23x6805, o23x8032,
   o23x8132, o23x7020, o23x8013, o23x8222, o23x8064, o23x8223, o23x6887, o23x7971, o23x6946,
   o23x7027, o23x7903, o23x6866, o23x6931, o23x7035, o23x8129, o23x7024, o23x7981, o23x8048]
    q23x11f2_part_0179 q23x11f2_part_0184 q23x11f2_part_0189 q23x11f2_part_0194)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0196 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0197 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0198 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0200 : Tree := (.split [o23x7846,
   o23x8081, o23x8218, o23x6805, o23x6786, o23x7903] q23x11f2_part_0196 q23x11f2_part_0197
    q23x11f2_part_0198 q23x11f2_part_0199)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0205 : Tree := (.split
    [o23x7846,o23x8081,o23x8218,o23x6805,o23x7158,o23x7903] q23x11f2_part_0201 q23x11f2_part_0202
    q23x11f2_part_0203 q23x11f2_part_0204)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0206 : Tree := (.leaf [o23x6805])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0207 : Tree := (.leaf [o23x6805])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0208 : Tree := (.leaf [o23x6850])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0210 : Tree := (.split
    [o23x8081,o23x8132,o23x6786,o23x6924,o23x7903,o23x6692] q23x11f2_part_0206 q23x11f2_part_0207
    q23x11f2_part_0208 q23x11f2_part_0209)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0211 : Tree := (.leaf [o23x7903])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0212 : Tree := (.leaf [o23x6805,o23x8132,o23x6924,o23x7903])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0213 : Tree := (.leaf [o23x8132,o23x6924,o23x7903])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0214 : Tree := (.leaf [o23x6882,o23x8045,o23x7102,o23x7981])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0215 : Tree := (.split [o23x8081,o23x6786,o23x6692]
    q23x11f2_part_0211 q23x11f2_part_0212 q23x11f2_part_0213 q23x11f2_part_0214)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0216 : Tree := (.split [o23x6853, o23x7844, o23x6938,
    o23x8023, o23x8127, o23x8028, o23x6799, o23x6880,
   o23x6822, o23x8055, o23x8082, o23x7998, o23x6883, o23x8221, o23x6913, o23x8062, o23x8032,
   o23x7020, o23x8013, o23x8222, o23x8001, o23x8064, o23x8223, o23x7971, o23x6946, o23x7160,
   o23x6866, o23x6931, o23x8119, o23x7035, o23x8129, o23x7024, o23x8048] q23x11f2_part_0200
    q23x11f2_part_0205 q23x11f2_part_0210 q23x11f2_part_0215)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0217 : Tree := (.leaf [o23x7025, o23x8126])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0218 : Tree := (.leaf [o23x7025,o23x7903])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0219 : Tree := (.leaf
    [o23x6648,o23x8218,o23x8064,o23x6837,o23x6929,o23x8045,o23x8129,o23x6797])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0220 : Tree := (.leaf [o23x7025,o23x6929])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0221 : Tree := (.split [o23x7846, o23x6694, o23x8222,
    o23x6866] q23x11f2_part_0217 q23x11f2_part_0218 q23x11f2_part_0219 q23x11f2_part_0220)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0223 : Tree := (.leaf [o23x8132])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0225 : Tree := (.leaf [o23x6797])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0226 : Tree := (.split
    [o23x7846,o23x6880,o23x8218,o23x8222,o23x8064,o23x7903,o23x8119,o23x7035] q23x11f2_part_0222
    q23x11f2_part_0223 q23x11f2_part_0224 q23x11f2_part_0225)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0227 : Tree := (.leaf [o23x8056, o23x7990])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0228 : Tree := (.leaf [o23x7035,o23x7102])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0229 : Tree := (.leaf [o23x7935,o23x6882,o23x8117])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0230 : Tree := (.leaf [o23x7935,o23x6882,o23x8056])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0231 : Tree := (.split [o23x6880, o23x7988, o23x8064,
    o23x8107, o23x8045, o23x8119, o23x8129, o23x6795,
   o23x6797] q23x11f2_part_0227 q23x11f2_part_0228 q23x11f2_part_0229 q23x11f2_part_0230)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0232 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0233 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0235 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0236 : Tree := (.split [o23x6648, o23x7935, o23x7988,
    o23x8056, o23x8064, o23x6837, o23x7860, o23x6929,
   o23x8107, o23x8045, o23x6795] q23x11f2_part_0232 q23x11f2_part_0233 q23x11f2_part_0234
    q23x11f2_part_0235)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0237 : Tree := (.split [o23x6853, o23x8004, o23x7844,
    o23x8023, o23x6821, o23x8028, o23x6862, o23x6799,
   o23x6822, o23x8021, o23x8055, o23x7938, o23x7998, o23x6883, o23x8221, o23x8032, o23x6810,
   o23x7031, o23x6786, o23x8001, o23x7021, o23x6931, o23x8224, o23x7024, o23x7981, o23x8048,
   o23x8118] q23x11f2_part_0221 q23x11f2_part_0226 q23x11f2_part_0231 q23x11f2_part_0236)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0238 : Tree := (.split [o23x8003, o23x7841, o23x7905,
    o23x6645, o23x6646, o23x6817, o23x6650, o23x8005,
   o23x6851, o23x6800, o23x6834, o23x6934, o23x8053, o23x8212, o23x6899, o23x8204, o23x7010,
   o23x8051, o23x6809, o23x6662, o23x8200, o23x6994, o23x8176, o23x8213, o23x8214, o23x8115,
   o23x7012, o23x7013, o23x6989, o23x7015, o23x8016, o23x7952, o23x8178, o23x7953, o23x8215,
   o23x6814, o23x8216, o23x7016, o23x6945, o23x8047, o23x7958, o23x6937, o23x8217, o23x7017]
    q23x11f2_part_0174 q23x11f2_part_0195 q23x11f2_part_0216 q23x11f2_part_0237)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0239 : Tree := (.leaf [o23x8159, o23x6730, o23x7068,
    o23x6957, o23x6668])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0240 : Tree := (.leaf
    [o23x6816,o23x7844,o23x6802,o23x6824,o23x6942,o23x8115,o23x6668,o23x6940])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0241 : Tree := (.leaf
    [o23x6816,o23x6802,o23x7068,o23x6957,o23x6668,o23x6940])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0242 : Tree := (.leaf
    [o23x7963,o23x6802,o23x7068,o23x6957,o23x6940])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0243 : Tree := (.split [o23x8006, o23x7984,
   o23x6652, o23x7850, o23x7852, o23x8177, o23x6661, o23x7829, o23x8161, o23x6811, o23x8228]
    q23x11f2_part_0239 q23x11f2_part_0240 q23x11f2_part_0241 q23x11f2_part_0242)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0244 : Tree := (.leaf [o23x8159, o23x6661, o23x7829])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0245 : Tree := (.leaf [o23x8003,o23x7905,o23x6661,o23x7829])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0246 : Tree := (.leaf [o23x8003,o23x7905])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0247 : Tree := (.leaf [o23x7984,o23x6661,o23x7829])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0248 : Tree := (.split [o23x6816, o23x7844, o23x7847,
    o23x6652, o23x7850, o23x6802, o23x7852, o23x6824,
   o23x6942, o23x8115, o23x8161, o23x6668, o23x7863, o23x6940, o23x8229, o23x6991]
    q23x11f2_part_0244 q23x11f2_part_0245 q23x11f2_part_0246 q23x11f2_part_0247)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0249 : Tree := (.leaf [o23x7984, o23x7985, o23x8177,
    o23x8115, o23x7068, o23x8230])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0250 : Tree := (.leaf [o23x8003,o23x7905])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0251 : Tree := (.leaf [o23x8003,o23x7905,o23x7985,o23x7068])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0252 : Tree := (.leaf
    [o23x7984,o23x6799,o23x7963,o23x7985,o23x7068,o23x8230,o23x7118])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0253 : Tree := (.split [o23x6816, o23x6817, o23x7844,
    o23x6802, o23x7863, o23x7953, o23x8215, o23x8002,
   o23x7029] q23x11f2_part_0249 q23x11f2_part_0250 q23x11f2_part_0251 q23x11f2_part_0252)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0254 : Tree := (.leaf [o23x6652, o23x7850,
   o23x6661])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0255 : Tree := (.leaf [o23x6816,o23x6652,o23x7850,o23x6661])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0256 : Tree := (.leaf [o23x6816,o23x7844,o23x7118])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0257 : Tree := (.leaf [o23x6816,o23x7986,o23x6661,o23x7118])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0258 : Tree := (.split [o23x6817, o23x7914, o23x7984,
    o23x7963, o23x7985, o23x6802, o23x8177, o23x7031,
   o23x7068, o23x7863, o23x7953, o23x8230, o23x8002, o23x7029] q23x11f2_part_0254 q23x11f2_part_0255
    q23x11f2_part_0256 q23x11f2_part_0257)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0259 : Tree := (.split [o23x7906, o23x6965, o23x7841,
   o23x7817, o23x6625, o23x7846, o23x6648, o23x7848, o23x6851, o23x6653, o23x7964, o23x6827,
   o23x6981, o23x8203, o23x6783, o23x7006, o23x7866, o23x7042, o23x7968, o23x7856, o23x6992,
   o23x8051, o23x6985, o23x7876, o23x6993, o23x7860, o23x7973, o23x8183, o23x8167, o23x7911,
   o23x6667, o23x8042, o23x8178, o23x7001, o23x8041, o23x6793] q23x11f2_part_0243 q23x11f2_part_0248
    q23x11f2_part_0253 q23x11f2_part_0258)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0260 : Tree := (.leaf [o23x7847])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0261 : Tree := (.leaf [o23x6998])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0262 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0263 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0264 : Tree := (.split [o23x7817, o23x7856]
    q23x11f2_part_0260 q23x11f2_part_0261 q23x11f2_part_0262 q23x11f2_part_0263)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0265 : Tree := (.leaf [o23x7817,o23x7856,o23x6998])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0266 : Tree := (.leaf [o23x6944,o23x8176])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0267 : Tree := (.leaf [o23x6944,o23x8176])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0268 : Tree := (.leaf [o23x7015])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0269 : Tree := (.split [o23x6626,o23x6994,o23x8163]
    q23x11f2_part_0265 q23x11f2_part_0266 q23x11f2_part_0267 q23x11f2_part_0268)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0270 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0271 : Tree := (.leaf [o23x8028])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0272 : Tree := (.leaf [o23x6853,o23x8028,o23x6822])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0273 : Tree := (.leaf [o23x6853,o23x8028,o23x6822])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0274 : Tree := (.split
    [o23x6626,o23x6799,o23x6994,o23x7973,o23x7015,o23x6931] q23x11f2_part_0270 q23x11f2_part_0271
    q23x11f2_part_0272 q23x11f2_part_0273)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0275 : Tree := (.leaf [o23x7817,o23x7856])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0276 : Tree := (.leaf [o23x7817,o23x7856])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0277 : Tree := (.leaf [o23x8028,o23x7015])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0278 : Tree := (.leaf [o23x7817,o23x7856])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0279 : Tree := (.split
    [o23x6799,o23x6994,o23x7973,o23x8231,o23x6931] q23x11f2_part_0275 q23x11f2_part_0276
    q23x11f2_part_0277 q23x11f2_part_0278)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0280 : Tree := (.split [o23x8003, o23x7025, o23x6965,
    o23x7841, o23x7905, o23x6817, o23x8005, o23x6851,
   o23x8051, o23x7031, o23x8115, o23x7009, o23x8178, o23x7953] q23x11f2_part_0264 q23x11f2_part_0269
    q23x11f2_part_0274 q23x11f2_part_0279)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0281 : Tree := (.leaf [o23x6667, o23x8231, o23x7015])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0282 : Tree := (.leaf
    [o23x7841,o23x7938,o23x6899,o23x8231,o23x7015])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0283 : Tree := (.leaf [o23x7841,o23x8004,o23x7938,o23x7015])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0284 : Tree := (.leaf
    [o23x6776,o23x7938,o23x6784,o23x6899,o23x6667])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0285 : Tree := (.split [o23x7025, o23x6965, o23x6977,
   o23x8163] q23x11f2_part_0281 q23x11f2_part_0282 q23x11f2_part_0283 q23x11f2_part_0284)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0286 : Tree := (.leaf [o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0287 : Tree := (.leaf [o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0288 : Tree := (.leaf [o23x7998,o23x8222])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0289 : Tree := (.leaf [o23x6965])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0290 : Tree := (.split
    [o23x7025,o23x6853,o23x7841,o23x8004,o23x7938] q23x11f2_part_0286 q23x11f2_part_0287
    q23x11f2_part_0288 q23x11f2_part_0289)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0291 : Tree := (.leaf [o23x7025])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0292 : Tree := (.leaf [o23x7025])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0293 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0294 : Tree := (.leaf [o23x6649,o23x6909,o23x6843])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0295 : Tree := (.split [o23x6853, o23x7841, o23x7983,
    o23x8004, o23x7935, o23x7988, o23x7938, o23x6834,
   o23x8053, o23x7998, o23x6883, o23x7942, o23x8045] q23x11f2_part_0291 q23x11f2_part_0292
    q23x11f2_part_0293 q23x11f2_part_0294)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0296 : Tree := (.leaf [o23x7963])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0297 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0298 : Tree := (.leaf [o23x7983])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0299 : Tree := (.leaf [o23x7963])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0300 : Tree := (.split [o23x7025, o23x6776, o23x7935,
    o23x7988, o23x7938, o23x7998, o23x6784, o23x6899,
   o23x7971] q23x11f2_part_0296 q23x11f2_part_0297 q23x11f2_part_0298 q23x11f2_part_0299)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0301 : Tree := (.split [o23x8003, o23x7905, o23x6817,
    o23x7844, o23x6648, o23x8028, o23x6799, o23x8005,
   o23x6822, o23x8049, o23x6800, o23x7940, o23x6783, o23x8051, o23x6809, o23x7031, o23x6786,
   o23x8232, o23x6955, o23x8001, o23x6908, o23x7970, o23x7860, o23x6994, o23x7973, o23x8115,
   o23x8167, o23x8211, o23x6931, o23x6813, o23x6869, o23x7953, o23x8215, o23x6867, o23x8075,
   o23x8233, o23x6795, o23x8048, o23x6796, o23x6797] q23x11f2_part_0285 q23x11f2_part_0290
    q23x11f2_part_0295 q23x11f2_part_0300)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0302 : Tree := (.leaf [o23x7841, o23x8006, o23x7986,
   o23x8177, o23x7856])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0303 : Tree := (.leaf
    [o23x7841,o23x6653,o23x7986,o23x7856,o23x6985])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0304 : Tree := (.leaf [o23x6653,o23x6784,o23x7856,o23x6985])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0305 : Tree := (.leaf [o23x7841,o23x8006,o23x6784,o23x6985])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0306 : Tree := (.split [o23x6965, o23x7817, o23x6649,
    o23x7914, o23x7984, o23x7963, o23x7985,
   o23x7987, o23x8051, o23x7048, o23x8230, o23x7001] q23x11f2_part_0302 q23x11f2_part_0303
    q23x11f2_part_0304 q23x11f2_part_0305)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0307 : Tree := (.leaf [o23x7841, o23x7856, o23x8230])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0308 : Tree := (.leaf [o23x7905,o23x8005])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0309 : Tree := (.leaf [o23x7905,o23x6776,o23x8005,o23x7938])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0310 : Tree := (.leaf [o23x6784,o23x8230])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0311 : Tree := (.split [o23x8003, o23x6965, o23x7817,
    o23x7984, o23x6799, o23x7985, o23x7042, o23x7117] q23x11f2_part_0307 q23x11f2_part_0308
    q23x11f2_part_0309 q23x11f2_part_0310)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0312 : Tree := (.leaf [o23x7817, o23x7848])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0313 : Tree := (.leaf [o23x7905,o23x8005])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0314 : Tree := (.leaf [o23x7905,o23x8005])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0315 : Tree := (.leaf [o23x7817,o23x7935,o23x7848,o23x8005])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0316 : Tree := (.split [o23x8003, o23x6649, o23x7984,
    o23x6776, o23x6799, o23x7963, o23x6822, o23x8049,
   o23x7938, o23x7942, o23x6784, o23x6994, o23x8167] q23x11f2_part_0312 q23x11f2_part_0313
    q23x11f2_part_0314 q23x11f2_part_0315)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0317 : Tree := (.leaf [o23x6965, o23x7983, o23x7001])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0318 : Tree := (.leaf [o23x6776,o23x7938,o23x8167,o23x7001])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0319 : Tree := (.leaf
    [o23x6776,o23x7935,o23x7938,o23x6778,o23x8167])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0320 : Tree := (.leaf
    [o23x7983,o23x6776,o23x7935,o23x7938,o23x6778,o23x7987])
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0321 : Tree := (.split [o23x7817, o23x6649, o23x7914,
    o23x7984, o23x7848, o23x7963, o23x7985, o23x7942,
   o23x6784, o23x7967, o23x7986, o23x7048, o23x8230] q23x11f2_part_0317 q23x11f2_part_0318
    q23x11f2_part_0319 q23x11f2_part_0320)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0322 : Tree := (.split [o23x7025, o23x6816, o23x6625,
    o23x6817, o23x7844, o23x7845, o23x6648, o23x6800,
   o23x7964, o23x7939, o23x6802, o23x6783, o23x7006, o23x6768, o23x6706, o23x7968, o23x6696,
   o23x6658, o23x7031, o23x7876, o23x7891, o23x6908, o23x6977, o23x7892, o23x6993, o23x6666,
   o23x7970, o23x7860, o23x7972, o23x7973, o23x7901, o23x7869, o23x6874, o23x7068, o23x7911,
   o23x6667, o23x6865, o23x7863, o23x6931, o23x8178, o23x7953, o23x7046, o23x7029, o23x6642,
   o23x7118] q23x11f2_part_0306 q23x11f2_part_0311 q23x11f2_part_0316 q23x11f2_part_0321)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0323 : Tree := (.split [o23x6821, o23x6650, o23x6862,
    o23x8021, o23x8104, o23x6694, o23x7889, o23x6932,
   o23x8124, o23x6863, o23x6781, o23x7941, o23x6655, o23x6805, o23x8225, o23x8056, o23x8204,
   o23x7990, o23x7945, o23x7915, o23x6820, o23x7859, o23x6662, o23x6826, o23x6810, o23x8200,
   o23x7041, o23x8201, o23x8213, o23x6787, o23x7021, o23x7032, o23x6866, o23x6840, o23x8110,
   o23x8226, o23x7974, o23x8111, o23x6681, o23x7975, o23x8227, o23x7107, o23x6857, o23x8142,
   o23x6945, o23x7981, o23x7982, o23x8143, o23x8050] q23x11f2_part_0259 q23x11f2_part_0280
    q23x11f2_part_0301 q23x11f2_part_0322)
/-- Generated certificate helper. -/
noncomputable def q23x11f2_part_0324 : Tree := (.split [] q23x11f2_part_0084
    q23x11f2_part_0153 q23x11f2_part_0238 q23x11f2_part_0323)

/-- Generated certificate tree. -/
noncomputable def q23x11f2 : Tree := q23x11f2_part_0324
theorem okq23x11f2 : (covered 23 dirs23 (5, 3, 3) (0, 1, 0) (1, 0, 1) q23x11f2 |||
  (sunMask% [
      "2z29/48z33/8z82/fz40/3b4z11/8z13/c0000040100000000108c042z11/1800002z33/4z10/1",
      "00az90/4z26/8z65/8008z11/1z29/4z139/80000200108a000040000000008z31/1100000004z",
      "11/200005z10/8z39/1420000004000800000200268804dz34/12300029z11/800000000250000",
      "1z36/280018000000081048000000082403001000006z10/1009024cz12/200008z77/308z32/1",
      "08004z28/2z37/5z21/1z223/4z104/4z32/4z58/10200a01405z27/808000004z14/1z140/c00",
      "00300000800004z30/2z26/10100a0082500000000408z21/5z13/2e001c7z47/8z10/13z342/1",
      "z298/208004000001a048z22/10200001z100/8z35/4z137/2z113/390000000001c0460224208",
      "z115/18z37/2010000000004z17/1800008z11/2z32/221z38/6z12/2z85/4z38/18z12/104200",
      "2z15/201100040218z16/2000000002z39/48z24/800000000014z363/4z11/100000000200000",
      "00002z217/85000a00102z132/8z620/8z1109/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
