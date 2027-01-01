/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x8 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x8f5` for the tripleq23x8face5 case. -/
noncomputable def q23x8f5_part_0000 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0001 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0002 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0003 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0004 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0005 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0006 : Tree := (.leaf [o23x6131,o23x6089,o23x6661,o23x6997])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0007 : Tree := (.leaf
    [o23x7077,o23x6595,o23x6661,o23x6997,o23x6945])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0008 : Tree := (.split [o23x6849, o23x6645, o23x6646,
    o23x6626, o23x6819, o23x6944, o23x6099, o23x6937] q23x8f5_part_0004 q23x8f5_part_0005
    q23x8f5_part_0006 q23x8f5_part_0007)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0009 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0010 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0011 : Tree := (.leaf [o23x6645,o23x6834,o23x6099,o23x6937])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0012 : Tree := (.leaf [o23x6645,o23x7134,o23x7135])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0013 : Tree := (.split [o23x6849, o23x7077, o23x6938,
    o23x6951, o23x6595, o23x6944, o23x6657, o23x6935,
   o23x6531, o23x6997, o23x6428] q23x8f5_part_0009 q23x8f5_part_0010 q23x8f5_part_0011
    q23x8f5_part_0012)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0014 : Tree := (.split [o23x6405, o23x6817, o23x6429,
    o23x7084, o23x6609, o23x6880, o23x6628, o23x6801,
   o23x6939, o23x6275, o23x6466, o23x7087, o23x6863, o23x6485, o23x6297, o23x6467, o23x6303,
   o23x6899, o23x6201, o23x6468, o23x6384, o23x7082, o23x7079, o23x7130, o23x6809, o23x6662,
   o23x6826, o23x6497, o23x6494, o23x7011, o23x6070, o23x6865, o23x7028, o23x6388, o23x6434,
   o23x7015, o23x6592, o23x7131, o23x6845, o23x6842, o23x6593, o23x7132, o23x7036, o23x7133]
    q23x8f5_part_0002 q23x8f5_part_0003 q23x8f5_part_0008 q23x8f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0015 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0016 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0017 : Tree := (.leaf [o23x6755, o23x6628, o23x6383,
    o23x6592, o23x6428])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0018 : Tree := (.leaf [o23x6755,o23x6628,o23x6383,o23x6592])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0019 : Tree := (.leaf
    [o23x6628,o23x6944,o23x7071,o23x6122,o23x6428,o23x6796])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0020 : Tree := (.leaf
    [o23x6755,o23x6879,o23x7055,o23x6349,o23x6601,o23x6428])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0021 : Tree := (.split [o23x6405, o23x6849, o23x6938,
    o23x6821, o23x6275, o23x6863, o23x6485, o23x6297,
   o23x6468, o23x6384, o23x7082, o23x6992, o23x6497, o23x7011, o23x6434, o23x7015] q23x8f5_part_0017
    q23x8f5_part_0018 q23x8f5_part_0019 q23x8f5_part_0020)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0022 : Tree := (.leaf [o23x6755, o23x6275, o23x6863,
    o23x7143])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0023 : Tree := (.leaf
    [o23x6628,o23x6659,o23x6141,o23x6717,o23x7143,o23x6507])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0024 : Tree := (.leaf [o23x6849,o23x6776,o23x6863])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0025 : Tree := (.leaf
    [o23x6776,o23x6397,o23x6275,o23x7082,o23x6536,o23x6507])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0026 : Tree := (.split [o23x6697, o23x6879, o23x6938,
    o23x6881, o23x6600, o23x6923, o23x6297, o23x7055,
   o23x6349, o23x6601, o23x6285, o23x7142] q23x8f5_part_0022 q23x8f5_part_0023 q23x8f5_part_0024
    q23x8f5_part_0025)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0027 : Tree := (.split [o23x6134, o23x7077, o23x7018,
    o23x6596, o23x7136, o23x6951, o23x6939, o23x6595,
   o23x7137, o23x6201, o23x7030, o23x6657, o23x6373, o23x7079, o23x7130, o23x6494, o23x7134,
   o23x7091, o23x7138, o23x7139, o23x6531, o23x7140, o23x6597, o23x7061, o23x6598, o23x6412,
   o23x7132, o23x7141, o23x7036, o23x6599, o23x7133] q23x8f5_part_0015 q23x8f5_part_0016
    q23x8f5_part_0021 q23x8f5_part_0026)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0028 : Tree := (.split [o23x6060, o23x6110, o23x6702,
    o23x6698, o23x6306, o23x6366, o23x7125,
    o23x6584, o23x6904, o23x6137, o23x6477, o23x6140, o23x6160, o23x6585, o23x6132, o23x6386,
    o23x7126, o23x6586, o23x7127, o23x6638, o23x6587, o23x6409, o23x6505, o23x6588, o23x7128,
    o23x6589, o23x6856, o23x6590, o23x7129] q23x8f5_part_0000 q23x8f5_part_0001 q23x8f5_part_0014
    q23x8f5_part_0027)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0029 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0030 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0031 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0032 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0033 : Tree := (.leaf [o23x6124, o23x6659, o23x6141,
    o23x7138,
   o23x6717, o23x7060])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0034 : Tree := (.leaf [o23x6131,o23x6911,o23x6394,o23x6717])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0035 : Tree := (.leaf
    [o23x6911,o23x6776,o23x6397,o23x7130,o23x6497,o23x7138])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0036 : Tree := (.leaf [o23x6318,o23x6394])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0037 : Tree := (.split [o23x6060, o23x6306, o23x6366,
    o23x6423, o23x6881, o23x7125, o23x6297, o23x6494,
   o23x6967, o23x6597, o23x7132, o23x7036] q23x8f5_part_0033 q23x8f5_part_0034 q23x8f5_part_0035
    q23x8f5_part_0036)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0038 : Tree := (.leaf [o23x6131, o23x6124, o23x6913,
    o23x7155])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0039 : Tree := (.leaf
    [o23x6131,o23x6124,o23x6913,o23x6773,o23x6916])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0040 : Tree := (.leaf
    [o23x6131,o23x6306,o23x6494,o23x6916,o23x7132,o23x7036])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0041 : Tree := (.leaf
    [o23x6124,o23x6395,o23x6385,o23x6773,o23x6916,o23x6621])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0042 : Tree := (.split [o23x6318, o23x6747, o23x6357,
    o23x6366, o23x6911, o23x6881, o23x7069, o23x6394,
   o23x6912, o23x6759, o23x7082, o23x6559, o23x6497, o23x7075, o23x6204, o23x7076] q23x8f5_part_0038
    q23x8f5_part_0039 q23x8f5_part_0040 q23x8f5_part_0041)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0043 : Tree := (.split [o23x6702, o23x7077, o23x7018,
    o23x6351, o23x7019, o23x6596, o23x7136, o23x6595,
   o23x7137, o23x6530, o23x6321, o23x7150, o23x7055, o23x6536, o23x6490, o23x7020, o23x7151,
   o23x7152, o23x6997, o23x6409, o23x6349, o23x6242, o23x7153, o23x6601, o23x7154, o23x7128,
   o23x6589, o23x6378, o23x6507, o23x7142, o23x6591] q23x8f5_part_0031 q23x8f5_part_0032
    q23x8f5_part_0037 q23x8f5_part_0042)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0044 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0045 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0046 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0047 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0048 : Tree := (.leaf [o23x6179,o23x7157,o23x7154])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0049 : Tree := (.leaf [o23x6179,o23x6287,o23x6758,o23x6396])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0050 : Tree := (.split [o23x6318, o23x7018, o23x6366,
    o23x6351, o23x7136, o23x6530, o23x6395, o23x6916,
   o23x6368, o23x7128, o23x7061] q23x8f5_part_0046 q23x8f5_part_0047 q23x8f5_part_0048
    q23x8f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0051 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0052 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0053 : Tree := (.leaf
    [o23x7018,o23x7136,o23x6214,o23x6391,o23x7061])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0054 : Tree := (.leaf [o23x6755,o23x6704,o23x6214,o23x7061])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0055 : Tree := (.split [o23x6318, o23x6179, o23x6192,
    o23x6143, o23x6425, o23x6395, o23x6758, o23x6396] q23x8f5_part_0051 q23x8f5_part_0052
    q23x8f5_part_0053 q23x8f5_part_0054)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0056 : Tree := (.split [o23x6747, o23x6429, o23x6390,
    o23x7084, o23x6911, o23x6979, o23x6609, o23x6307,
   o23x6359, o23x6881, o23x7069, o23x6394, o23x6310, o23x7087, o23x6124, o23x6912, o23x7150,
   o23x6759, o23x6322, o23x6898, o23x7049, o23x7082, o23x7055, o23x6554, o23x6446, o23x6226,
   o23x6536, o23x6497, o23x6328, o23x6409, o23x6349, o23x6601, o23x7156, o23x6700, o23x7075,
   o23x7155, o23x6204, o23x7076, o23x6947, o23x6970, o23x6608, o23x6573] q23x8f5_part_0044
    q23x8f5_part_0045 q23x8f5_part_0050 q23x8f5_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0057 : Tree := (.split [o23x6685, o23x6697, o23x6134,
    o23x6879, o23x6938, o23x6135, o23x7144, o23x6600,
   o23x6920, o23x7096, o23x7145, o23x6774, o23x6382, o23x7097, o23x7139, o23x6531, o23x7127,
   o23x6419, o23x6380, o23x7146, o23x7147, o23x7148, o23x6177, o23x7083, o23x6590, o23x6917,
   o23x7149, o23x7086, o23x7133] q23x8f5_part_0029 q23x8f5_part_0030 q23x8f5_part_0043
    q23x8f5_part_0056)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0058 : Tree := (.leaf [o23x6089, o23x6417, o23x6661,
    o23x6997])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0059 : Tree := (.leaf [o23x6776])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0060 : Tree := (.leaf [o23x6776,o23x6417,o23x7022])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0061 : Tree := (.leaf [o23x6776,o23x6417])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0062 : Tree := (.split [o23x6060, o23x6110, o23x6645,
    o23x6609, o23x6824, o23x6477, o23x6949, o23x6994] q23x8f5_part_0058 q23x8f5_part_0059
    q23x8f5_part_0060 q23x8f5_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0063 : Tree := (.leaf [o23x6949])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0065 : Tree := (.leaf [o23x6949])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0067 : Tree := (.split [o23x6060, o23x6110, o23x6645,
    o23x7077, o23x6609, o23x6776, o23x7038, o23x7134] q23x8f5_part_0063 q23x8f5_part_0064
    q23x8f5_part_0065 q23x8f5_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0068 : Tree := (.leaf [o23x6477])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0069 : Tree := (.leaf [o23x6477])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0070 : Tree := (.leaf [o23x6959])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0071 : Tree := (.leaf [o23x6477])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0072 : Tree := (.split
    [o23x6060,o23x6110,o23x6318,o23x6645,o23x6799,o23x6417] q23x8f5_part_0068 q23x8f5_part_0069
    q23x8f5_part_0070 q23x8f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0073 : Tree := (.leaf [o23x6060, o23x6110,
   o23x6645, o23x6949])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0074 : Tree := (.leaf [o23x6060,o23x6110,o23x6850,o23x7077])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0075 : Tree := (.leaf [o23x6282,o23x6645])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0076 : Tree := (.leaf [o23x6282,o23x6850])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0077 : Tree := (.split [o23x6855, o23x6247, o23x6776,
    o23x6799, o23x6778, o23x6343, o23x6397, o23x6398,
   o23x7145, o23x6417, o23x7038, o23x6477, o23x7162, o23x6677] q23x8f5_part_0073 q23x8f5_part_0074
    q23x8f5_part_0075 q23x8f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0078 : Tree := (.split [o23x6853, o23x6702, o23x6817,
    o23x6429,
   o23x6821, o23x6366, o23x6594, o23x6801, o23x7161, o23x6834, o23x6934, o23x6863, o23x6584,
   o23x6883, o23x6948, o23x6252, o23x6467, o23x6805, o23x6093, o23x6408, o23x6899, o23x6140,
   o23x6944, o23x6468, o23x6384, o23x6160, o23x6809, o23x6662, o23x6404, o23x6487, o23x6504,
   o23x6946, o23x7011, o23x6865, o23x6788, o23x6434, o23x6866, o23x6592, o23x6505, o23x6588,
   o23x6506, o23x6618, o23x6492, o23x6507, o23x6428, o23x6945, o23x7036, o23x6692, o23x7129]
    q23x8f5_part_0062 q23x8f5_part_0067 q23x8f5_part_0072 q23x8f5_part_0077)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0079 : Tree := (.leaf [o23x6134, o23x7139, o23x7009,
    o23x6122])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0080 : Tree := (.leaf [o23x6134,o23x7139])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0081 : Tree := (.leaf [o23x6485,o23x6136])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0082 : Tree := (.leaf [o23x6134,o23x7090,o23x7009])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0083 : Tree := (.split [o23x6060, o23x6110, o23x6853,
   o23x7018, o23x7125, o23x6863, o23x6201, o23x6944, o23x6468, o23x6809, o23x6865, o23x6434,
   o23x6505, o23x7135] q23x8f5_part_0079 q23x8f5_part_0080 q23x8f5_part_0081 q23x8f5_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0084 : Tree := (.leaf [o23x6060,
   o23x6110, o23x6849, o23x6600, o23x6863, o23x6468, o23x7139, o23x6638, o23x6428])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0085 : Tree := (.leaf
    [o23x6060,o23x6685,o23x6697,o23x6442,o23x6600,o23x7125,o23x6536])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0086 : Tree := (.leaf
    [o23x6060,o23x6110,o23x6853,o23x6442,o23x6863,o23x6379,o23x6468])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0087 : Tree := (.leaf
    [o23x6853,o23x6282,o23x6357,o23x6911,o23x7096,o23x6915,o23x6618])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0088 : Tree := (.split [o23x6134, o23x6879, o23x7018,
    o23x6881, o23x7150, o23x6201, o23x6657, o23x6534,
   o23x7167, o23x7090, o23x6997, o23x6865, o23x6601, o23x6378, o23x6507] q23x8f5_part_0084
    q23x8f5_part_0085 q23x8f5_part_0086 q23x8f5_part_0087)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0089 : Tree := (.leaf [o23x6060, o23x6110])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0090 : Tree := (.leaf [o23x6879,o23x7150,o23x6492])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0091 : Tree := (.leaf [o23x6247,o23x6398])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0092 : Tree := (.leaf [o23x6879,o23x6247,o23x6487])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0093 : Tree := (.split [o23x6853, o23x6282, o23x6429,
    o23x6778, o23x6136, o23x6468, o23x6160, o23x6404,
   o23x6618, o23x6940, o23x6428] q23x8f5_part_0089 q23x8f5_part_0090 q23x8f5_part_0091
    q23x8f5_part_0092)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0094 : Tree := (.leaf [o23x6134, o23x6429, o23x6468])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0095 : Tree := (.leaf [o23x6134,o23x7096])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0096 : Tree := (.leaf [o23x6357,o23x6429,o23x6247,o23x6404])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0097 : Tree := (.leaf [o23x6134,o23x6836])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0098 : Tree := (.split [o23x6853, o23x6282, o23x6879,
    o23x7018, o23x6442, o23x6487, o23x6915, o23x6618,
   o23x6940] q23x8f5_part_0094 q23x8f5_part_0095 q23x8f5_part_0096 q23x8f5_part_0097)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0099 : Tree := (.split [o23x6855, o23x6702, o23x6850,
    o23x7077, o23x6821, o23x6366, o23x6776, o23x6799,
   o23x7136, o23x6594, o23x6343, o23x6397, o23x6934, o23x6321, o23x6948, o23x7145, o23x7163,
   o23x6942, o23x7038, o23x6137, o23x6140, o23x6373, o23x7097, o23x6992, o23x7071, o23x6490,
   o23x7164, o23x6132, o23x7134, o23x7092, o23x6349, o23x6588, o23x6539, o23x7165, o23x7074,
   o23x7128, o23x7166, o23x7036, o23x6599, o23x7129] q23x8f5_part_0083 q23x8f5_part_0088
    q23x8f5_part_0093 q23x8f5_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0100 : Tree := (.leaf [o23x6140])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0101 : Tree := (.leaf [o23x6383])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0102 : Tree := (.leaf [o23x6816,o23x6383])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0103 : Tree := (.leaf [o23x6383])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0104 : Tree := (.split [o23x6702, o23x6645, o23x6817,
    o23x7161, o23x6468, o23x6946,
   o23x6959, o23x6866, o23x6506] q23x8f5_part_0100 q23x8f5_part_0101 q23x8f5_part_0102
    q23x8f5_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0105 : Tree := (.leaf [o23x6645, o23x7145, o23x6477])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0106 : Tree := (.leaf [o23x7145,o23x6477,o23x6487])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0107 : Tree := (.leaf [o23x6487,o23x6959])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0108 : Tree := (.leaf [o23x7145,o23x6477])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0109 : Tree := (.split [o23x6702, o23x6850, o23x6817,
    o23x7161, o23x6383, o23x6946, o23x6866, o23x6539] q23x8f5_part_0105 q23x8f5_part_0106
    q23x8f5_part_0107 q23x8f5_part_0108)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0110 : Tree := (.leaf [o23x6702, o23x6866])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0111 : Tree := (.leaf [o23x6702,o23x6866])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0112 : Tree := (.leaf [o23x6932,o23x6866])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0114 : Tree := (.split [o23x6816, o23x6850, o23x6817,
    o23x6800, o23x6288, o23x6383, o23x6836, o23x6487,
   o23x6946, o23x6959] q23x8f5_part_0110 q23x8f5_part_0111 q23x8f5_part_0112 q23x8f5_part_0113)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0115 : Tree := (.leaf [o23x6702, o23x6817, o23x6487,
    o23x6866])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0116 : Tree := (.leaf [o23x6702])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0117 : Tree := (.leaf [o23x6816,o23x6817,o23x6402])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0118 : Tree := (.leaf [o23x6816,o23x6941,o23x6943])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0119 : Tree := (.split [o23x6850, o23x6274, o23x6594,
    o23x6288, o23x6383, o23x6836, o23x6838, o23x6539] q23x8f5_part_0115 q23x8f5_part_0116
    q23x8f5_part_0117 q23x8f5_part_0118)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0120 : Tree := (.split [o23x6853, o23x6282, o23x6855,
    o23x6429, o23x6247, o23x6821, o23x6776, o23x6407,
   o23x6799, o23x6778, o23x6343, o23x6801, o23x6310, o23x6397, o23x6834, o23x6934, o23x6863,
   o23x6398, o23x6883, o23x6948, o23x6417, o23x6252, o23x6467, o23x6824, o23x6382, o23x6942,
   o23x6899, o23x7038, o23x6944, o23x6384, o23x6160, o23x6404, o23x6481, o23x6940, o23x6492,
   o23x6428, o23x6456] q23x8f5_part_0104 q23x8f5_part_0109 q23x8f5_part_0114 q23x8f5_part_0119)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0121 : Tree := (.leaf [o23x7077,
   o23x7161, o23x6398, o23x6140])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0122 : Tree := (.leaf [o23x6879,o23x7077,o23x7161])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0123 : Tree := (.leaf [o23x7161,o23x6398,o23x6959])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0124 : Tree := (.leaf [o23x6357,o23x6879,o23x7077])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0125 : Tree := (.split [o23x6702, o23x6429, o23x6948,
    o23x7145, o23x6160, o23x6404, o23x6492] q23x8f5_part_0121 q23x8f5_part_0122 q23x8f5_part_0123
    q23x8f5_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0126 : Tree := (.leaf [o23x6429, o23x7077,
   o23x7161, o23x7145, o23x6404, o23x7074])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0127 : Tree := (.leaf [o23x7077,o23x7145,o23x6137])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0128 : Tree := (.leaf [o23x7077,o23x6846,o23x6404])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0129 : Tree := (.leaf [o23x6846,o23x6274])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0130 : Tree := (.split [o23x6702, o23x6357, o23x6879,
    o23x6948, o23x6835, o23x6836] q23x8f5_part_0126 q23x8f5_part_0127 q23x8f5_part_0128
    q23x8f5_part_0129)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0131 : Tree := (.leaf [o23x6702, o23x6948, o23x6160,
    o23x6492])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0132 : Tree := (.leaf
    [o23x6702,o23x6357,o23x6948,o23x6160,o23x6492])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0133 : Tree := (.leaf [o23x6948,o23x6160,o23x6492])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0134 : Tree := (.leaf [o23x6357,o23x6948,o23x6323,o23x6492])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0135 : Tree := (.split [o23x6429, o23x6274, o23x6831,
    o23x6401, o23x6288, o23x6882, o23x6398, o23x6295,
   o23x6944, o23x6836] q23x8f5_part_0131 q23x8f5_part_0132 q23x8f5_part_0133 q23x8f5_part_0134)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0136 : Tree := (.leaf [o23x6702, o23x6948, o23x6404])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0137 : Tree := (.leaf [o23x6948,o23x6835])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0138 : Tree := (.leaf [o23x6295,o23x6404])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0139 : Tree := (.leaf [o23x6295,o23x6835])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0140 : Tree := (.split [o23x6357, o23x6879, o23x6846,
    o23x6274, o23x6288, o23x6882, o23x6836, o23x6323] q23x8f5_part_0136 q23x8f5_part_0137
    q23x8f5_part_0138 q23x8f5_part_0139)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0141 : Tree := (.split [o23x6853, o23x6282, o23x6855,
    o23x6850, o23x6247, o23x6821, o23x6366, o23x6442,
   o23x6776, o23x6799, o23x7136, o23x6594, o23x6778, o23x6343, o23x6310, o23x6397, o23x6834,
   o23x6934, o23x6321, o23x6912, o23x6252, o23x6942, o23x7038, o23x6383, o23x6943, o23x6347,
   o23x6838, o23x6433, o23x6539, o23x6922, o23x6481, o23x6618, o23x6940, o23x6337] q23x8f5_part_0125
    q23x8f5_part_0130 q23x8f5_part_0135 q23x8f5_part_0140)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0142 : Tree := (.split [o23x6284, o23x6319, o23x6938,
    o23x6306, o23x6880, o23x6423, o23x6780, o23x6595,
   o23x6297, o23x6913, o23x6159, o23x6303, o23x6500, o23x6369, o23x7030, o23x7158, o23x7082,
   o23x7079, o23x7130, o23x6614, o23x6585, o23x6497, o23x7031, o23x6925, o23x6935, o23x6924,
   o23x7159, o23x7138, o23x7160, o23x7028, o23x6931, o23x7140, o23x6891, o23x6413, o23x6332,
   o23x6544, o23x6336, o23x7034, o23x6338, o23x6285, o23x6947, o23x6340, o23x6309, o23x6412,
   o23x6615, o23x6796, o23x7132, o23x6510] q23x8f5_part_0078 q23x8f5_part_0099 q23x8f5_part_0120
    q23x8f5_part_0141)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0143 : Tree := (.leaf [o23x6060,
   o23x6685, o23x6697, o23x6600, o23x6780, o23x7125, o23x7130])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0144 : Tree := (.leaf [o23x6685, o23x6697, o23x6318,
    o23x6600, o23x6394, o23x7125, o23x6759, o23x6916,
   o23x6589, o23x6177])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0145 : Tree := (.leaf
    [o23x6853,o23x6282,o23x6821,o23x6275,o23x6140,o23x6915,o23x6618])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0146 : Tree := (.leaf
    [o23x6685,o23x6697,o23x6282,o23x6394,o23x6780,o23x6759,o23x6948])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0147 : Tree := (.split [o23x6702, o23x7077, o23x6306,
    o23x6297, o23x6530, o23x7150, o23x6201, o23x7031,
   o23x7138, o23x7160, o23x6997, o23x6413, o23x6173, o23x7061, o23x7132] q23x8f5_part_0143
    q23x8f5_part_0144 q23x8f5_part_0145 q23x8f5_part_0146)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0148 : Tree := (.leaf [o23x6702, o23x6589])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0149 : Tree := (.leaf [o23x6702,o23x6773,o23x6589,o23x6622])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0150 : Tree := (.leaf [o23x6702,o23x6413,o23x6622])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0151 : Tree := (.leaf [o23x7069,o23x7054])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0152 : Tree := (.split [o23x6685, o23x6697, o23x6282,
    o23x7077, o23x6600, o23x6394, o23x7150, o23x6759,
   o23x6395, o23x6446, o23x7157, o23x7076, o23x6970, o23x7086] q23x8f5_part_0148 q23x8f5_part_0149
    q23x8f5_part_0150 q23x8f5_part_0151)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0153 : Tree := (.leaf [o23x6702, o23x6140])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0154 : Tree := (.leaf [o23x6702,o23x7084,o23x6759])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0155 : Tree := (.leaf [o23x6702,o23x6338])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0156 : Tree := (.leaf [o23x6846,o23x6821,o23x6338])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0157 : Tree := (.split [o23x6853, o23x6282, o23x7077,
    o23x6306, o23x6286, o23x6780, o23x6535, o23x6915,
   o23x6618, o23x7074] q23x8f5_part_0153 q23x8f5_part_0154 q23x8f5_part_0155 q23x8f5_part_0156)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0158 : Tree := (.leaf [o23x6306, o23x6201, o23x6919])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0159 : Tree := (.leaf [o23x6685,o23x6697])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0160 : Tree := (.leaf [o23x6846,o23x6306,o23x7074])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0161 : Tree := (.leaf [o23x6846,o23x6884])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0162 : Tree := (.split [o23x6853, o23x6282, o23x7084,
    o23x6286, o23x6920, o23x6759, o23x7054, o23x6535,
   o23x6915, o23x6916, o23x6921] q23x8f5_part_0158 q23x8f5_part_0159 q23x8f5_part_0160
    q23x8f5_part_0161)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0163 : Tree := (.split [o23x6134, o23x6284, o23x6319,
    o23x6357,
   o23x6938, o23x7018, o23x6776, o23x6799, o23x6594, o23x6343, o23x6397, o23x6934, o23x6595,
   o23x7096, o23x7145, o23x6364, o23x6159, o23x6243, o23x6137, o23x6379, o23x7030, o23x7079,
   o23x6559, o23x6385, o23x6585, o23x7020, o23x6487, o23x7172, o23x6924, o23x7173, o23x6531,
   o23x6433, o23x6380, o23x6349, o23x7153, o23x7154, o23x7146, o23x6607, o23x7149, o23x7036]
    q23x8f5_part_0147 q23x8f5_part_0152 q23x8f5_part_0157 q23x8f5_part_0162)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0165 : Tree := (.leaf [o23x6550])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0166 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0167 : Tree := (.leaf [o23x6550])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0168 : Tree := (.split [o23x6685, o23x6697, o23x6179,
   o23x7018, o23x6397, o23x7087, o23x6364, o23x7154] q23x8f5_part_0164 q23x8f5_part_0165
    q23x8f5_part_0166 q23x8f5_part_0167)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0169 : Tree := (.leaf [o23x6397])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0170 : Tree := (.leaf [o23x6704,o23x6914,o23x6214,o23x7061])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0171 : Tree := (.leaf [o23x6397,o23x6364])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0172 : Tree := (.leaf [o23x6397,o23x6364,o23x7081])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0173 : Tree := (.split [o23x6685, o23x6697, o23x6179,
    o23x7087, o23x6774, o23x6439, o23x6354, o23x6550] q23x8f5_part_0169 q23x8f5_part_0170
    q23x8f5_part_0171 q23x8f5_part_0172)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0174 : Tree := (.leaf [o23x6685, o23x6697,
   o23x6284, o23x7018])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0175 : Tree := (.leaf [o23x6685,o23x6697,o23x6179,o23x6550])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0176 : Tree := (.leaf [o23x6853,o23x6284])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0177 : Tree := (.leaf [o23x6853,o23x6179])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0178 : Tree := (.split [o23x6319, o23x6846, o23x6776,
    o23x6286, o23x6799, o23x6343, o23x6397, o23x6364,
   o23x6774, o23x6914, o23x6137, o23x6884, o23x6828, o23x6548] q23x8f5_part_0174 q23x8f5_part_0175
    q23x8f5_part_0176 q23x8f5_part_0177)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0179 : Tree := (.leaf [o23x6774])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0180 : Tree := (.leaf [o23x6774])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0181 : Tree := (.leaf [o23x6774])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0182 : Tree := (.leaf [o23x6267])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0183 : Tree := (.split
    [o23x6685,o23x6697,o23x6179,o23x6849,o23x6343,o23x6364] q23x8f5_part_0179 q23x8f5_part_0180
    q23x8f5_part_0181 q23x8f5_part_0182)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0184 : Tree := (.split [o23x6282, o23x6134, o23x6357,
    o23x6938, o23x6390, o23x7084, o23x6542, o23x6307,
   o23x7144, o23x6594, o23x6394, o23x6287, o23x6934, o23x6920, o23x6912, o23x7096, o23x6759,
   o23x6395, o23x6322, o23x7049, o23x6823, o23x7070, o23x6461, o23x7066, o23x6379, o23x6290,
   o23x6446, o23x6226, o23x6919, o23x6915, o23x7089, o23x7138, o23x6391, o23x6916, o23x6380,
   o23x6232, o23x6349, o23x6381, o23x7095, o23x7074, o23x6921, o23x7075, o23x7155, o23x6572,
   o23x7076, o23x6970, o23x6300, o23x7149, o23x7086] q23x8f5_part_0168 q23x8f5_part_0173
    q23x8f5_part_0178 q23x8f5_part_0183)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0185 : Tree := (.leaf [o23x7018, o23x7145, o23x6137])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0186 : Tree := (.leaf
    [o23x7084,o23x7018,o23x6542,o23x6137,o23x6487,o23x6921])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0187 : Tree := (.leaf [o23x6247,o23x6882])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0188 : Tree := (.leaf [o23x6247,o23x7018,o23x6921])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0189 : Tree := (.split [o23x6134,
   o23x6821, o23x6306, o23x6500, o23x6379, o23x6338] q23x8f5_part_0185 q23x8f5_part_0186
    q23x8f5_part_0187 q23x8f5_part_0188)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0190 : Tree := (.leaf [o23x6306,
   o23x7018, o23x6542])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0191 : Tree := (.leaf [o23x7018,o23x6542,o23x7096,o23x6914])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0192 : Tree := (.leaf [o23x6821,o23x6306,o23x7018])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0193 : Tree := (.leaf [o23x6542,o23x6914,o23x6267])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0194 : Tree := (.split [o23x6134, o23x7084, o23x6920,
    o23x6137, o23x6379, o23x6919, o23x6921] q23x8f5_part_0190 q23x8f5_part_0191 q23x8f5_part_0192
    q23x8f5_part_0193)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0195 : Tree := (.leaf [o23x6500, o23x6379])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0196 : Tree := (.leaf [o23x6134,o23x6379,o23x6921])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0197 : Tree := (.leaf [o23x6784,o23x6500])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0198 : Tree := (.leaf [o23x6784,o23x6921])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0199 : Tree := (.split [o23x6247, o23x6821, o23x6306,
    o23x6822, o23x6274, o23x6882, o23x6922, o23x6338] q23x8f5_part_0195 q23x8f5_part_0196
    q23x8f5_part_0197 q23x8f5_part_0198)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0200 : Tree := (.leaf [o23x6134, o23x6821, o23x6920,
    o23x6379, o23x6919])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0201 : Tree := (.leaf [o23x6134,o23x6920,o23x6379,o23x6919])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0202 : Tree := (.leaf [o23x6821,o23x6379,o23x6919,o23x6922])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0203 : Tree := (.leaf [o23x6920,o23x6379,o23x6919])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0204 : Tree := (.split [o23x7084, o23x6362, o23x6822,
    o23x6274, o23x6818, o23x6882, o23x6395, o23x6784,
   o23x6914, o23x6338] q23x8f5_part_0200 q23x8f5_part_0201 q23x8f5_part_0202 q23x8f5_part_0203)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0205 : Tree := (.split [o23x6853, o23x6282, o23x6284,
    o23x6319, o23x6357, o23x6938, o23x6846, o23x6776,
   o23x6286, o23x6799, o23x6880, o23x6594, o23x6287, o23x6343, o23x6397, o23x6780, o23x6934,
   o23x6595, o23x6364, o23x6913, o23x6823, o23x6243, o23x7030, o23x6384, o23x6535, o23x6925,
   o23x6886, o23x6323, o23x6915, o23x6924, o23x7174, o23x6893, o23x6268] q23x8f5_part_0189
    q23x8f5_part_0194 q23x8f5_part_0199 q23x8f5_part_0204)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0206 : Tree := (.leaf [o23x7096, o23x6137, o23x7074])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0207 : Tree := (.leaf [o23x6179,o23x7096,o23x6137])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0208 : Tree := (.leaf [o23x6774,o23x6137])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0209 : Tree := (.leaf [o23x7074,o23x6267])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0210 : Tree := (.split [o23x6134, o23x6284, o23x6390,
    o23x6542, o23x6913, o23x6924,
   o23x6381, o23x6572] q23x8f5_part_0206 q23x8f5_part_0207 q23x8f5_part_0208 q23x8f5_part_0209)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0211 : Tree := (.leaf [o23x7096])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0212 : Tree := (.leaf [o23x7096])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0213 : Tree := (.leaf [o23x7096])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0214 : Tree := (.leaf [o23x6245,o23x7096])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0215 : Tree := (.split [o23x6134, o23x6179, o23x6390,
    o23x6542, o23x6759, o23x7089, o23x6381, o23x6572,
   o23x6267] q23x8f5_part_0211 q23x8f5_part_0212 q23x8f5_part_0213 q23x8f5_part_0214)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0216 : Tree := (.leaf [o23x6134])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0217 : Tree := (.leaf [o23x6134,o23x6390,o23x7074,o23x6572])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0218 : Tree := (.leaf [o23x6245,o23x6363,o23x7174])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0219 : Tree := (.leaf [o23x6245,o23x6390,o23x6807])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0220 : Tree := (.split [o23x6284, o23x6822, o23x6934,
    o23x6882, o23x6913, o23x6924, o23x6338, o23x6268] q23x8f5_part_0216 q23x8f5_part_0217
    q23x8f5_part_0218 q23x8f5_part_0219)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0221 : Tree := (.leaf [o23x6134, o23x6572])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0222 : Tree := (.leaf [o23x6134,o23x6572])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0224 : Tree := (.leaf [o23x6358,o23x6572])
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0225 : Tree := (.split [o23x6245, o23x6284, o23x6390,
    o23x6822, o23x6445, o23x6913, o23x6927, o23x6381,
   o23x7074, o23x6267] q23x8f5_part_0221 q23x8f5_part_0222 q23x8f5_part_0223 q23x8f5_part_0224)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0226 : Tree := (.split [o23x6853, o23x6282, o23x6319,
    o23x6357, o23x6846, o23x7084, o23x6776, o23x6286,
   o23x6307, o23x6799, o23x6880, o23x6594, o23x6394, o23x6287, o23x6343, o23x6918, o23x6397,
   o23x6920, o23x6912, o23x6395, o23x6322, o23x6364, o23x6439, o23x6904, o23x7049, o23x6914,
   o23x6823, o23x6243, o23x6379, o23x6290, o23x6884, o23x6919, o23x6535, o23x6886, o23x6828,
   o23x6916, o23x6921] q23x8f5_part_0210 q23x8f5_part_0215 q23x8f5_part_0220 q23x8f5_part_0225)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0227 : Tree := (.split [o23x6855, o23x6850, o23x6879,
    o23x6366, o23x6442, o23x6881, o23x7136, o23x6310,
   o23x6923, o23x6552, o23x6321, o23x6898, o23x7163, o23x7099, o23x6835, o23x6383, o23x7097,
   o23x7082, o23x6534, o23x7168, o23x6536, o23x6490, o23x6497, o23x6836, o23x7026, o23x6367,
   o23x6837, o23x7090, o23x6929, o23x6967, o23x7151, o23x7169, o23x6926, o23x7028, o23x6388,
   o23x7170, o23x6601, o23x6621, o23x6539, o23x7171, o23x6368, o23x6337, o23x6378, o23x6507,
   o23x6339, o23x6340, o23x6341, o23x6591] q23x8f5_part_0163 q23x8f5_part_0184 q23x8f5_part_0205
    q23x8f5_part_0226)
/-- Generated certificate helper. -/
noncomputable def q23x8f5_part_0228 : Tree := (.split [] q23x8f5_part_0028 q23x8f5_part_0057
    q23x8f5_part_0142 q23x8f5_part_0227)

/-- Generated certificate tree. -/
noncomputable def q23x8f5 : Tree := q23x8f5_part_0228
theorem okq23x8f5 : (covered 23 dirs23 (4, 0, 4) (0, 0, -1) (1, 1, 0) q23x8f5 |||
  (sunMask% [
      "2z27/808002z99/2308z17/8z16/8004z306/4z48/8z19/8z62/8z81/10108000000084z11/4z1",
      "0/31004z32/8z29/8z68/208z10/4z90/1330000000198z10/985061400000021405000000002z",
      "44/8z182/310az18/80508z21/2z217/81z27/2z39/10c2z13/4z22/6z12/8000000000818z17/",
      "2028001a4z22/2102z201/60000000008z744/42022004z446/1002z18/c098024003z15/4002z",
      "422/11z38/8z28/218z33/1z13/1z73/20001z352/1000002z64/808z26/1z30/8z13/4z34/208",
      "z13/4z421/18z48/2z13/1z148/84z312/26000004400000801z467/2z21/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
