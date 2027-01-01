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


/-- Subdivision tree `q23x11f5` for the tripleq23x11face5 case. -/
noncomputable def q23x11f5Part0000 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0001 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0002 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0003 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0004 : Tree := (.leaf [o23x6938,o23x8053,o23x7875,o23x7891])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0005 : Tree := (.leaf [o23x6938])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0006 : Tree := (.split [o23x7025, o23x7905, o23x7077,
   o23x6626, o23x7879, o23x7851, o23x7852, o23x7091, o23x6866, o23x8205] q23x11f5Part0002
    q23x11f5Part0003 q23x11f5Part0004 q23x11f5Part0005)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0007 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0008 : Tree := (.leaf [o23x7025, o23x6853, o23x7841,
    o23x7905,
   o23x8053, o23x7891])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0009 : Tree := (.leaf [o23x7905,o23x7077,o23x7879,o23x7091])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0010 : Tree := (.leaf
    [o23x6853,o23x7841,o23x7905,o23x8053,o23x6883,o23x6945])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0011 : Tree := (.leaf
    [o23x6853,o23x7841,o23x7077,o23x8053,o23x6883,o23x8032,o23x8115,o23x8361,o23x6945])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0012 : Tree := (.split [o23x6645, o23x6646, o23x6938,
    o23x6626, o23x8023, o23x8081, o23x8203, o23x8221,
   o23x7852, o23x8204, o23x8097, o23x8207, o23x6887, o23x7027, o23x7950, o23x6866, o23x7140,
   o23x7952, o23x8178, o23x6814, o23x8360] q23x11f5Part0008 q23x11f5Part0009 q23x11f5Part0010
    q23x11f5Part0011)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0013 : Tree := (.leaf [o23x7905, o23x6645, o23x7879,
    o23x8363])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0014 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0015 : Tree := (.leaf
    [o23x6853,o23x6645,o23x6750,o23x6834,o23x6883,o23x8032,o23x7071])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0016 : Tree := (.leaf
    [o23x6853,o23x6645,o23x6883,o23x8032,o23x7071,o23x8364])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0017 : Tree := (.split [o23x7077, o23x6938, o23x8081,
    o23x8304, o23x7136, o23x7851, o23x7852, o23x7944,
   o23x7030, o23x6657, o23x8097, o23x8207, o23x6887, o23x7091, o23x7027, o23x8361, o23x6866,
   o23x8362, o23x8113] q23x11f5Part0013 q23x11f5Part0014 q23x11f5Part0015 q23x11f5Part0016)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0018 : Tree := (.split [o23x6817, o23x8004, o23x7084,
    o23x8028, o23x6628, o23x6863, o23x8126, o23x6948,
   o23x6805, o23x8194, o23x6674, o23x7082, o23x8159, o23x7079, o23x7130, o23x6660, o23x6809,
   o23x6662, o23x6826, o23x8132, o23x6810, o23x7041, o23x8064, o23x7825, o23x7026, o23x7971,
   o23x7861, o23x7138, o23x8160, o23x7160, o23x8183, o23x8191, o23x6865, o23x7028, o23x8211,
   o23x8357, o23x7015, o23x7131, o23x6845, o23x8119, o23x7035, o23x8358, o23x8116, o23x6858,
   o23x8047, o23x6842, o23x8359, o23x8050, o23x7132] q23x11f5Part0006 q23x11f5Part0007
    q23x11f5Part0012 q23x11f5Part0017)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0019 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0020 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0021 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0022 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0023 : Tree := (.leaf [o23x6817, o23x6628, o23x6883,
    o23x6805, o23x7071, o23x6662, o23x7027, o23x6866,
   o23x7131, o23x6867, o23x8047])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0024 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0025 : Tree := (.split [o23x6938, o23x7084, o23x8081,
    o23x6863, o23x6942, o23x7944, o23x8194, o23x6674,
   o23x7082, o23x8159, o23x6992, o23x6809, o23x8025, o23x8132, o23x6810, o23x8097, o23x6887,
   o23x7971, o23x8160, o23x8191, o23x6865, o23x6845, o23x8362, o23x8119, o23x8113, o23x8359,
   o23x8050, o23x8367] q23x11f5Part0021 q23x11f5Part0022 q23x11f5Part0023 q23x11f5Part0024)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0026 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0027 : Tree := (.split [o23x8004, o23x7077, o23x8028,
    o23x8304, o23x7136, o23x8301, o23x7137, o23x8126,
   o23x6948, o23x6774, o23x7851, o23x7163, o23x8185, o23x7030, o23x6657, o23x7079, o23x7130,
   o23x7026, o23x8207, o23x8365, o23x8366, o23x8294, o23x7091, o23x7092, o23x7138, o23x7160,
   o23x7139, o23x7028, o23x8364, o23x8211, o23x8361, o23x6931, o23x7871, o23x7155, o23x7035,
   o23x8358, o23x7061, o23x7141] q23x11f5Part0019 q23x11f5Part0020 q23x11f5Part0025
    q23x11f5Part0026)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0028 : Tree := (.split [o23x8003, o23x6698, o23x8127,
    o23x7819, o23x8199, o23x7019, o23x7125,
    o23x8052, o23x8350, o23x7145, o23x6913, o23x6904, o23x8209, o23x8131, o23x7099, o23x8169,
    o23x8121, o23x7158, o23x8186, o23x7164, o23x7040, o23x7167, o23x8351, o23x7151, o23x7152,
    o23x7127, o23x8352, o23x8175, o23x8215, o23x8353, o23x8129, o23x8354, o23x8355, o23x8356,
    o23x7129] q23x11f5Part0000 q23x11f5Part0001 q23x11f5Part0018 q23x11f5Part0027)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0029 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0030 : Tree := (.leaf [o23x6626,
   o23x6628, o23x8352, o23x8360])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0031 : Tree := (.leaf [o23x6626,o23x6628,o23x8352,o23x8360])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0032 : Tree := (.leaf [o23x7905])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0033 : Tree := (.leaf [o23x8024])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0034 : Tree := (.split [o23x7841, o23x6645,
   o23x6698, o23x8053, o23x8194, o23x8351, o23x6994, o23x8183, o23x6677] q23x11f5Part0030
    q23x11f5Part0031 q23x11f5Part0032 q23x11f5Part0033)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0035 : Tree := (.leaf [o23x7841, o23x8194, o23x6674,
   o23x8352, o23x8361])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0036 : Tree := (.leaf
    [o23x7852,o23x8194,o23x6674,o23x8352,o23x8361])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0037 : Tree := (.leaf [o23x7841,o23x8053,o23x8194,o23x6677])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0038 : Tree := (.leaf [o23x8053,o23x8361])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0039 : Tree := (.split [o23x6645, o23x7077, o23x6698,
    o23x7038, o23x8351] q23x11f5Part0035 q23x11f5Part0036 q23x11f5Part0037 q23x11f5Part0038)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0040 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0041 : Tree := (.leaf [o23x8351])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0044 : Tree := (.split
    [o23x7841,o23x6855,o23x6645,o23x6698,o23x8053,o23x8051,o23x6994] q23x11f5Part0040
    q23x11f5Part0041 q23x11f5Part0042 q23x11f5Part0043)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0045 : Tree := (.leaf [o23x7841, o23x6645, o23x6698])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0046 : Tree := (.leaf [o23x6850,o23x7077,o23x6698])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0047 : Tree := (.leaf
    [o23x6645,o23x6850,o23x6698,o23x7998,o23x8276])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0048 : Tree := (.leaf [o23x6850,o23x7988,o23x8276,o23x6973])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0049 : Tree := (.split [o23x6855, o23x6799, o23x8053,
    o23x8024, o23x7071, o23x8351, o23x7012, o23x6859,
   o23x6677] q23x11f5Part0045 q23x11f5Part0046 q23x11f5Part0047 q23x11f5Part0048)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0050 : Tree := (.split [o23x6853, o23x6817, o23x8023,
    o23x8028, o23x7019, o23x8055, o23x6834, o23x6934,
   o23x6863, o23x8203, o23x6883, o23x8350, o23x6948, o23x8131, o23x6805, o23x8169, o23x8204,
   o23x6944, o23x6809, o23x8025, o23x6662, o23x8132, o23x8222, o23x8223, o23x6887, o23x6946,
   o23x8115, o23x7027, o23x8306, o23x7127, o23x6788, o23x7950, o23x6866, o23x6870, o23x8116,
   o23x8129, o23x6945, o23x8047, o23x6937, o23x8355, o23x7129] q23x11f5Part0034 q23x11f5Part0039
    q23x11f5Part0044 q23x11f5Part0049)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0051 : Tree := (.leaf [o23x6817, o23x6805, o23x8194,
    o23x6662, o23x6866])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0052 : Tree := (.leaf [o23x6774,o23x6835,o23x7061])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0053 : Tree := (.leaf [o23x6817,o23x8023,o23x6834,o23x6866])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0054 : Tree := (.leaf [o23x7943,o23x6859,o23x8279])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0055 : Tree := (.split [o23x6853, o23x6698, o23x8055,
    o23x7125, o23x6883, o23x6809, o23x8132, o23x8273, o23x8370,
   o23x8351, o23x8116] q23x11f5Part0051 q23x11f5Part0052 q23x11f5Part0053 q23x11f5Part0054)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0056 : Tree := (.leaf [o23x6698, o23x7125, o23x6845])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0057 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0058 : Tree := (.leaf [o23x6853,o23x7988,o23x6859,o23x8116])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0059 : Tree := (.leaf
    [o23x6853,o23x7988,o23x7096,o23x8293,o23x6915,o23x6859,o23x8116])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0060 : Tree := (.split [o23x6879, o23x8247, o23x6881,
    o23x7150, o23x6774, o23x7943, o23x8131, o23x6835,
   o23x7898, o23x8273, o23x7167, o23x8351, o23x8188, o23x8175, o23x8371, o23x8279, o23x8372]
    q23x11f5Part0056 q23x11f5Part0057 q23x11f5Part0058 q23x11f5Part0059)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0061 : Tree := (.leaf [o23x8023, o23x6805, o23x8132,
   o23x6866, o23x8276])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0062 : Tree := (.leaf
    [o23x7988,o23x7150,o23x7898,o23x8132,o23x6866,o23x8279])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0063 : Tree := (.leaf
    [o23x8023,o23x6805,o23x8132,o23x7072,o23x6866,o23x8276,o23x6677])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0064 : Tree := (.leaf
    [o23x8023,o23x7988,o23x8122,o23x8123,o23x7072,o23x8276,o23x8279,o23x6677])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0065 : Tree := (.split [o23x6853, o23x8049, o23x8055,
    o23x6834, o23x6883, o23x7943, o23x6809, o23x8351,
   o23x8223, o23x6859, o23x6870, o23x8116, o23x8129] q23x11f5Part0061 q23x11f5Part0062
    q23x11f5Part0063 q23x11f5Part0064)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0066 : Tree := (.leaf [o23x7150, o23x6809,
   o23x8351, o23x8188])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0067 : Tree := (.leaf
    [o23x8247,o23x7096,o23x7150,o23x8273,o23x8122,o23x8293])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0068 : Tree := (.leaf
    [o23x8055,o23x6834,o23x6809,o23x6955,o23x6836,o23x8122,o23x8075])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0069 : Tree := (.leaf
    [o23x7937,o23x6836,o23x6886,o23x8293,o23x8075])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0070 : Tree := (.split [o23x6853, o23x6879, o23x8059,
    o23x6881, o23x7988, o23x8049, o23x7943, o23x6835,
   o23x7898, o23x6915, o23x8223, o23x6926, o23x8116, o23x8279] q23x11f5Part0066 q23x11f5Part0067
    q23x11f5Part0068 q23x11f5Part0069)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0071 : Tree := (.split [o23x6855, o23x6850, o23x7077,
    o23x8302, o23x8028, o23x6799, o23x7019, o23x7136,
   o23x6934, o23x8053, o23x6948, o23x7145, o23x7163, o23x6942, o23x7038, o23x7097, o23x6992,
   o23x7071, o23x8025, o23x7164, o23x8201, o23x8368, o23x6867, o23x8369, o23x7129]
    q23x11f5Part0055 q23x11f5Part0060 q23x11f5Part0065 q23x11f5Part0070)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0072 : Tree := (.leaf [o23x6698])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0073 : Tree := (.leaf [o23x6698])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0074 : Tree := (.leaf [o23x6698])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0075 : Tree := (.leaf [o23x6850,o23x8124])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0076 : Tree := (.split [o23x7841, o23x6645, o23x8104,
    o23x6800, o23x6805, o23x8051, o23x8132,
   o23x6994, o23x6946, o23x6692] q23x11f5Part0072 q23x11f5Part0073 q23x11f5Part0074
    q23x11f5Part0075)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0077 : Tree := (.leaf [o23x6645, o23x6800])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0079 : Tree := (.leaf [o23x6800,o23x8124])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0080 : Tree := (.leaf [o23x7983,o23x8125,o23x8123])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0081 : Tree := (.split [o23x6850, o23x6817, o23x8025,
    o23x8132, o23x7012, o23x7127, o23x7072, o23x6866,
   o23x8276, o23x6973] q23x11f5Part0077 q23x11f5Part0078 q23x11f5Part0079 q23x11f5Part0080)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0082 : Tree := (.leaf [o23x7841, o23x7983, o23x6850,
    o23x8104, o23x6800, o23x8124, o23x8051, o23x8132,
   o23x6994, o23x6692])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0083 : Tree := (.leaf [o23x6800, o23x8132])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0084 : Tree := (.leaf [o23x8132,o23x8123])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0085 : Tree := (.leaf [o23x6800,o23x6882,o23x8054,o23x8123])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0086 : Tree := (.leaf [o23x8022,o23x7999])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0087 : Tree := (.split [o23x7983, o23x6850, o23x8104,
    o23x8124, o23x8122, o23x8130, o23x7012, o23x7072] q23x11f5Part0083 q23x11f5Part0084
    q23x11f5Part0085 q23x11f5Part0086)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0088 : Tree := (.split [o23x6853, o23x6855, o23x8302,
    o23x8023, o23x8028, o23x6799, o23x8005, o23x6822,
   o23x8055, o23x6834, o23x6934, o23x8053, o23x7998, o23x8203, o23x6883, o23x6948, o23x8131,
   o23x6942, o23x8024, o23x6992, o23x7071, o23x6809, o23x8222, o23x8001, o23x8223, o23x6859,
   o23x8357, o23x6870, o23x8075, o23x8116, o23x8129, o23x8047, o23x8373, o23x6937, o23x6677,
   o23x8120] q23x11f5Part0076 q23x11f5Part0081 q23x11f5Part0082 q23x11f5Part0087)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0089 : Tree := (.leaf [o23x7077, o23x8132, o23x8351,
   o23x6677])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0090 : Tree := (.leaf
    [o23x7077,o23x8374,o23x7977,o23x8075,o23x8279])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0091 : Tree := (.leaf
    [o23x7983,o23x7998,o23x8203,o23x8001,o23x6677,o23x8120])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0092 : Tree := (.leaf
    [o23x7077,o23x6822,o23x6882,o23x8001,o23x8374,o23x8075])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0093 : Tree := (.split [o23x8023, o23x8028, o23x6883,
    o23x6948, o23x7163,
   o23x6809, o23x8201, o23x8357, o23x6870, o23x8129] q23x11f5Part0089 q23x11f5Part0090
    q23x11f5Part0091 q23x11f5Part0092)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0094 : Tree := (.leaf [o23x7077, o23x6883, o23x7898,
   o23x6870])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0095 : Tree := (.leaf [o23x8033,o23x6846,o23x8293,o23x6926])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0096 : Tree := (.leaf
    [o23x8033,o23x7077,o23x6846,o23x6883,o23x7999])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0097 : Tree := (.leaf [o23x8033,o23x6846,o23x7999,o23x8001])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0098 : Tree := (.split [o23x6879, o23x8028, o23x6881,
    o23x7937, o23x6948, o23x8085, o23x7163, o23x7168,
   o23x8251, o23x6836, o23x7977, o23x8075, o23x8279] q23x11f5Part0094 q23x11f5Part0095
    q23x11f5Part0096 q23x11f5Part0097)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0099 : Tree := (.leaf [o23x6948])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0100 : Tree := (.leaf [o23x8033,o23x6948])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0101 : Tree := (.leaf [o23x8033,o23x6948])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0102 : Tree := (.leaf [o23x8033,o23x6948])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0103 : Tree := (.split [o23x7983, o23x8022, o23x7998,
    o23x7999, o23x6809, o23x8001, o23x6956, o23x6959,
   o23x8016, o23x6870] q23x11f5Part0099 q23x11f5Part0100 q23x11f5Part0101 q23x11f5Part0102)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0104 : Tree := (.leaf [o23x6948])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0105 : Tree := (.leaf [o23x6948])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0106 : Tree := (.leaf [o23x6959])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0107 : Tree := (.leaf [o23x7169])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0108 : Tree := (.split
    [o23x8033,o23x7983,o23x8022,o23x7937,o23x7999] q23x11f5Part0104 q23x11f5Part0105
    q23x11f5Part0106 q23x11f5Part0107)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0109 : Tree := (.split [o23x6853, o23x6855, o23x6850,
    o23x8302, o23x8059, o23x6799, o23x7988, o23x7136,
   o23x8049, o23x8055, o23x6834, o23x6934, o23x8053, o23x7943, o23x6942, o23x8024, o23x6992,
   o23x7071, o23x8025, o23x6955, o23x8122, o23x8125, o23x8123, o23x8223, o23x7090, o23x7072,
   o23x8276, o23x8116, o23x6973] q23x11f5Part0093 q23x11f5Part0098 q23x11f5Part0103
    q23x11f5Part0108)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0110 : Tree := (.split [o23x8003, o23x8004, o23x6938,
    o23x8127, o23x8081, o23x8199, o23x8126, o23x8221,
   o23x6913, o23x7944, o23x8032, o23x8121, o23x7030, o23x7158, o23x7082, o23x7079, o23x7130,
   o23x7020, o23x8013, o23x7031, o23x8077, o23x8063, o23x8064, o23x8097, o23x6935, o23x8207,
   o23x7971, o23x6924, o23x7138, o23x7160, o23x7028, o23x8364, o23x8211, o23x6931, o23x8136,
   o23x7140, o23x8362, o23x8119, o23x7035, o23x6947, o23x8358, o23x8048, o23x6796, o23x7132]
    q23x11f5Part0050 q23x11f5Part0071 q23x11f5Part0088 q23x11f5Part0109)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0111 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0112 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0113 : Tree := (.leaf
    [o23x6853,o23x6948,o23x6942,o23x7167,o23x8351,o23x7971])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0114 : Tree := (.leaf [o23x8380,o23x6948])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0115 : Tree := (.split [o23x8003, o23x7077, o23x8127,
    o23x7150, o23x6774, o23x7942, o23x7944,
   o23x8121, o23x7898, o23x8273, o23x8013, o23x7031, o23x7164, o23x8201, o23x7138, o23x7160,
   o23x8188, o23x8369, o23x7132] q23x11f5Part0111 q23x11f5Part0112 q23x11f5Part0113
    q23x11f5Part0114)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0116 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0117 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0118 : Tree := (.leaf [o23x6702,o23x8116])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0119 : Tree := (.leaf [o23x7069,o23x8288,o23x8242,o23x8116])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0120 : Tree := (.split [o23x8380, o23x6685, o23x6697,
    o23x6747, o23x8094, o23x8102, o23x6774, o23x7942,
   o23x8381, o23x8291, o23x7075, o23x8133] q23x11f5Part0116 q23x11f5Part0117 q23x11f5Part0118
    q23x11f5Part0119)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0121 : Tree := (.leaf [o23x6942, o23x8273, o23x7971,
    o23x8369])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0122 : Tree := (.leaf [o23x8094,o23x7084,o23x8060])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0123 : Tree := (.leaf [o23x8060,o23x7937,o23x6942,o23x7971])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0124 : Tree := (.leaf
    [o23x8033,o23x6846,o23x8060,o23x7937,o23x7971])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0125 : Tree := (.split [o23x8003, o23x6853, o23x7077,
    o23x8127, o23x7150, o23x6948, o23x7942, o23x6823,
   o23x7944, o23x8121, o23x7898, o23x8013, o23x8122, o23x6886, o23x8201, o23x8123, o23x7160,
   o23x6867, o23x8116] q23x11f5Part0121 q23x11f5Part0122 q23x11f5Part0123 q23x11f5Part0124)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0126 : Tree := (.leaf [o23x7077, o23x8102, o23x7150,
    o23x8303, o23x7930])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0127 : Tree := (.leaf [o23x8380,o23x6685,o23x6697])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0128 : Tree := (.leaf [o23x6846,o23x8127])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0129 : Tree := (.leaf [o23x6846,o23x8148,o23x7999,o23x8088])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0130 : Tree := (.split [o23x6853, o23x8027, o23x6747,
    o23x8094, o23x7084, o23x8060, o23x7937, o23x6779,
   o23x7998, o23x6920, o23x6759, o23x6774, o23x7942, o23x7944, o23x8121, o23x8123, o23x8242,
   o23x8116] q23x11f5Part0126 q23x11f5Part0127 q23x11f5Part0128 q23x11f5Part0129)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0131 : Tree := (.split [o23x8004, o23x6938, o23x8247,
    o23x8081,
   o23x6799, o23x7019, o23x7989, o23x8301, o23x8053, o23x8221, o23x7096, o23x7145, o23x7943,
   o23x8185, o23x7030, o23x7079, o23x8251, o23x8186, o23x6925, o23x8187, o23x8097, o23x8095,
   o23x8207, o23x8293, o23x8365, o23x6924, o23x8174, o23x8364, o23x8208, o23x8089, o23x7154,
   o23x7174, o23x8079, o23x7146, o23x8035, o23x8378, o23x8379, o23x7148, o23x7035, o23x8372,
   o23x7149] q23x11f5Part0115 q23x11f5Part0120 q23x11f5Part0125 q23x11f5Part0130)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0132 : Tree := (.leaf [o23x8212])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0133 : Tree := (.leaf [o23x8212])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0134 : Tree := (.leaf [o23x8242])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0135 : Tree := (.leaf [o23x6914])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0136 : Tree := (.split [o23x8380,
   o23x6685, o23x6697, o23x8247, o23x7069, o23x7989, o23x8070, o23x6774, o23x7920, o23x8251,
   o23x8288, o23x8291] q23x11f5Part0132 q23x11f5Part0133 q23x11f5Part0134 q23x11f5Part0135)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0137 : Tree := (.leaf [o23x7989, o23x8251])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0138 : Tree := (.leaf [o23x6704])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0139 : Tree := (.leaf [o23x8027,o23x7989])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0140 : Tree := (.leaf [o23x8027,o23x7989])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0141 : Tree := (.split [o23x8380, o23x6685, o23x6697,
    o23x8247, o23x8151, o23x7069, o23x8070, o23x7920,
   o23x8288, o23x8295, o23x8337, o23x8291] q23x11f5Part0137 q23x11f5Part0138 q23x11f5Part0139
    q23x11f5Part0140)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0142 : Tree := (.leaf [o23x8380, o23x6685, o23x6697,
    o23x7069])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0143 : Tree := (.leaf [o23x8380,o23x6685,o23x6697,o23x7069])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0144 : Tree := (.leaf [o23x6853,o23x7999,o23x8121,o23x8207])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0145 : Tree := (.leaf
    [o23x6853,o23x8022,o23x7069,o23x7999,o23x8121])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0146 : Tree := (.split [o23x8027, o23x8004, o23x6846,
    o23x8023, o23x8247, o23x6799, o23x7937, o23x7989,
   o23x6779, o23x8053, o23x6774, o23x6914, o23x7079, o23x6848, o23x8251, o23x8097, o23x8365]
    q23x11f5Part0142 q23x11f5Part0143 q23x11f5Part0144 q23x11f5Part0145)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0147 : Tree := (.leaf [o23x8380])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0148 : Tree := (.leaf [o23x8380])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0149 : Tree := (.leaf [o23x8380])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0150 : Tree := (.leaf [o23x8151,o23x7962])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0151 : Tree := (.split [o23x6685, o23x6697, o23x8027,
    o23x6849, o23x6846, o23x8023, o23x6741, o23x6799,
   o23x7937, o23x7069, o23x6779, o23x6914, o23x6848, o23x8251, o23x7088, o23x7081]
    q23x11f5Part0147 q23x11f5Part0148 q23x11f5Part0149 q23x11f5Part0150)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0152 : Tree := (.split [o23x6747, o23x6938, o23x8094,
    o23x7084, o23x6911, o23x8060, o23x8081, o23x8148,
   o23x8150, o23x8061, o23x8102, o23x6934, o23x7998, o23x6920, o23x7096, o23x6759, o23x8071,
   o23x7943, o23x7921, o23x6823, o23x8062, o23x8185, o23x7030, o23x7922, o23x8261, o23x6919,
   o23x8303, o23x6773, o23x8187, o23x7992, o23x8095, o23x8088, o23x8293, o23x6915, o23x7089,
   o23x7138, o23x8255, o23x8256, o23x8364, o23x8300, o23x8079, o23x8349, o23x7074, o23x8378,
   o23x8382, o23x7075, o23x7155, o23x7149, o23x8133, o23x7086, o23x8299] q23x11f5Part0136
    q23x11f5Part0141 q23x11f5Part0146 q23x11f5Part0151)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0153 : Tree := (.leaf [o23x8003, o23x7077, o23x6955])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0154 : Tree := (.leaf [o23x7084,o23x6920,o23x7999,o23x8242])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0155 : Tree := (.leaf [o23x8003,o23x6955])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0156 : Tree := (.leaf [o23x6955,o23x8089,o23x8242,o23x8111])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0157 : Tree := (.split [o23x8127, o23x6948, o23x8201,
    o23x8207, o23x7971, o23x7035] q23x11f5Part0153 q23x11f5Part0154 q23x11f5Part0155
    q23x11f5Part0156)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0158 : Tree := (.leaf [o23x8127,o23x8207])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0159 : Tree := (.leaf [o23x8094,o23x8088,o23x8207,o23x8384])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0160 : Tree := (.leaf
    [o23x8127,o23x6906,o23x6955,o23x8207,o23x7971])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0161 : Tree := (.leaf [o23x7962,o23x6906,o23x8087])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0162 : Tree := (.split
    [o23x7084,o23x6920,o23x7999,o23x8095,o23x7101,o23x8242] q23x11f5Part0158 q23x11f5Part0159
    q23x11f5Part0160 q23x11f5Part0161)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0163 : Tree := (.leaf [o23x8003, o23x8022,
   o23x8201])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0164 : Tree := (.leaf [o23x6914,o23x8207,o23x8089])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0165 : Tree := (.leaf [o23x8022,o23x6914,o23x8207])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0166 : Tree := (.leaf [o23x8022,o23x6914])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0167 : Tree := (.split [o23x8127, o23x6834, o23x7999,
    o23x6955, o23x7971, o23x7035] q23x11f5Part0163 q23x11f5Part0164 q23x11f5Part0165
    q23x11f5Part0166)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0168 : Tree := (.leaf [o23x8127, o23x7035])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0169 : Tree := (.leaf [o23x6918,o23x8087,o23x8095])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0170 : Tree := (.leaf [o23x8127,o23x6883])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0171 : Tree := (.leaf [o23x6883,o23x8087,o23x8095])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0172 : Tree := (.split [o23x7084, o23x7999, o23x6914,
    o23x6906, o23x6955, o23x7971, o23x8089, o23x6952] q23x11f5Part0168 q23x11f5Part0169
    q23x11f5Part0170 q23x11f5Part0171)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0173 : Tree := (.split [o23x6853, o23x8033, o23x8004,
    o23x6938, o23x6846, o23x8059, o23x8060, o23x8081,
   o23x6799, o23x6880, o23x7937, o23x8049, o23x7989, o23x6779, o23x6780, o23x7997, o23x8061,
   o23x6934, o23x8053, o23x6913, o23x7942, o23x7943, o23x7944, o23x8032, o23x8121, o23x8122,
   o23x8077, o23x8064, o23x8097, o23x6886, o23x6935, o23x8123, o23x6924, o23x8364, o23x7174,
   o23x8079, o23x6893, o23x8035, o23x8069, o23x7977, o23x6867, o23x8383, o23x8075, o23x8116,
   o23x7957] q23x11f5Part0157 q23x11f5Part0162 q23x11f5Part0167 q23x11f5Part0172)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0174 : Tree := (.leaf [o23x7962, o23x7997, o23x6893])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0175 : Tree := (.leaf [o23x8036,o23x8303,o23x7089])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0176 : Tree := (.leaf [o23x7962,o23x7997,o23x6893])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0177 : Tree := (.leaf [o23x8036,o23x7997,o23x6883])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0178 : Tree := (.split [o23x8004,
   o23x8094, o23x8102, o23x6934, o23x8097] q23x11f5Part0174 q23x11f5Part0175 q23x11f5Part0176
    q23x11f5Part0177)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0179 : Tree := (.leaf [o23x6934,o23x8303])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0180 : Tree := (.leaf [o23x6934,o23x6883])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0181 : Tree := (.leaf [o23x7997,o23x6934,o23x6883])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0182 : Tree := (.leaf [o23x6883])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0183 : Tree := (.split [o23x8036,o23x8022,o23x8094,o23x7069]
    q23x11f5Part0179 q23x11f5Part0180 q23x11f5Part0181 q23x11f5Part0182)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0184 : Tree := (.leaf [o23x8094,
   o23x8097])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0185 : Tree := (.leaf [o23x8036,o23x8094,o23x8102,o23x6927])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0186 : Tree := (.leaf [o23x8022,o23x8097])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0187 : Tree := (.leaf [o23x8036,o23x8022,o23x8094,o23x6927])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0188 : Tree := (.split [o23x7962, o23x6822, o23x7997,
    o23x6934, o23x6883, o23x6906, o23x6893] q23x11f5Part0184 q23x11f5Part0185 q23x11f5Part0186
    q23x11f5Part0187)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0190 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0191 : Tree := (.leaf [o23x6856])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0193 : Tree := (.split
    [o23x8036,o23x8022,o23x8094,o23x6822,o23x7997,o23x6883,o23x6927] q23x11f5Part0189
    q23x11f5Part0190 q23x11f5Part0191 q23x11f5Part0192)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0194 : Tree := (.split [o23x6853, o23x8033, o23x6846,
    o23x8023, o23x7084, o23x8059, o23x6911, o23x8060,
   o23x8081, o23x6799, o23x6880, o23x7937, o23x7989, o23x6918, o23x6779, o23x8061, o23x7998,
   o23x6920, o23x7054, o23x8083, o23x8071, o23x7942, o23x6904, o23x7999, o23x7921, o23x6914,
   o23x8062, o23x8121, o23x8010, o23x8087, o23x6919, o23x8122, o23x6886, o23x8095, o23x8088,
   o23x8293, o23x8365, o23x6828, o23x8079, o23x7994, o23x8035, o23x8378] q23x11f5Part0178
    q23x11f5Part0183 q23x11f5Part0188 q23x11f5Part0193)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0195 : Tree := (.split [o23x6855, o23x8287, o23x6850,
    o23x6879, o23x8302, o23x6881, o23x7988, o23x7136,
   o23x8290, o23x6923, o23x8082, o23x6898, o23x8085, o23x8086, o23x7163, o23x7099, o23x6835,
   o23x8309, o23x8292, o23x7097, o23x7082, o23x7055, o23x8265, o23x7168, o23x8025, o23x6836,
   o23x8063, o23x7026, o23x6837, o23x7090, o23x6929, o23x8274, o23x6967, o23x7169, o23x6926,
   o23x8375, o23x6859, o23x8289, o23x8034, o23x8310, o23x8376, o23x8377, o23x8090, o23x6928,
   o23x6947, o23x8358, o23x8279, o23x6896] q23x11f5Part0131 q23x11f5Part0152 q23x11f5Part0173
    q23x11f5Part0194)
/-- Generated certificate helper. -/
noncomputable def q23x11f5Part0196 : Tree := (.split [] q23x11f5Part0028
    q23x11f5Part0029 q23x11f5Part0110 q23x11f5Part0195)

/-- Generated certificate tree. -/
noncomputable def q23x11f5 : Tree := q23x11f5Part0196
theorem okq23x11f5 : (covered 23 dirs23 (5, 3, 3) (0, 0, -1) (1, 1, 0) q23x11f5 |||
  (sunMask% [
      "1188z13/2000042z15/880008z112/84041z15/84000az13/104z99/24z15/1z41/4002z22/8z4",
      "9/400cz12/80008010084z15/8z11/1z92/8z52/40000408z16/2z230/14z47/4z17/2z174/300",
      "000000c000808002z50/2000000004000000002z179/2z274/1501800000280400000402000000",
      "2z372/az36/20028z10/2z14/88z20/2z116/1z89/6z72/8c10000056080000b04000100000410",
      "08z45/204z20/4z11/2z101/1az13/800004002z46/2z14/200000008z100/8az11/1z13/1z33/",
      "41z45/4z19/4z105/2z200/13z13/2z840/893z15/4z23/8z10/11000101z43/18z23/30002z75",
      "/2z15/4z64/202200044z28/401z50/19z27/248z73/2z15/4z66/1204z33/100000002z43/4z2",
      "0/4z75/1z18/10021400000010az32/a00002z61/4z22/10000000002z63/1z162/8z268/4z12/",
      "1z638/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
