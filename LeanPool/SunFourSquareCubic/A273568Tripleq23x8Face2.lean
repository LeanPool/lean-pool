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


/-- Subdivision tree `q23x8f2` for the tripleq23x8face2 case. -/
noncomputable def q23x8f2Part0000 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0001 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0002 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0003 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0004 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0005 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0006 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0007 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0008 : Tree := (.leaf
    [o23x6816,o23x6827,o23x6783,o23x7006,o23x6139])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0009 : Tree := (.split [o23x6625, o23x6647, o23x6648,
    o23x6650, o23x6087, o23x6652, o23x6275, o23x6097,
   o23x6658, o23x6486, o23x6254, o23x6066, o23x6482, o23x6258, o23x7003, o23x6840, o23x6317,
   o23x6263, o23x6491, o23x7004, o23x7005] q23x8f2Part0005 q23x8f2Part0006 q23x8f2Part0007
    q23x8f2Part0008)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0010 : Tree := (.split [o23x6965, o23x6246, o23x6626,
    o23x6821, o23x6407, o23x6089, o23x6851, o23x6276,
   o23x6091, o23x6824, o23x6064, o23x6136, o23x6477, o23x6095, o23x6659, o23x6820, o23x6992,
   o23x6662, o23x6810, o23x6494, o23x6949, o23x6478, o23x6993, o23x6994, o23x6995, o23x6996,
   o23x6479, o23x6997, o23x6866, o23x6998, o23x6999, o23x7000, o23x7001, o23x6481, o23x6618,
   o23x6237, o23x6681, o23x7002] q23x8f2Part0002 q23x8f2Part0003 q23x8f2Part0004
    q23x8f2Part0009)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0011 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0012 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0013 : Tree := (.leaf [o23x6810,o23x6481])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0014 : Tree := (.leaf [o23x6121,o23x6312,o23x6100,o23x6958])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0015 : Tree := (.split [o23x6197, o23x6649, o23x6750,
    o23x6089, o23x6182,
   o23x6206, o23x6783, o23x6092, o23x6095, o23x6195, o23x6659, o23x6665, o23x6067, o23x6073,
   o23x6074, o23x6075, o23x7008] q23x8f2Part0011 q23x8f2Part0012 q23x8f2Part0013
    q23x8f2Part0014)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0016 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0017 : Tree := (.leaf [o23x6247, o23x6089, o23x6092,
    o23x6195, o23x6067, o23x6958, o23x6450])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0018 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0019 : Tree := (.leaf
    [o23x6816,o23x6247,o23x6089,o23x6486,o23x6958,o23x7009])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0020 : Tree := (.leaf
    [o23x6816,o23x6247,o23x6195,o23x6486,o23x6958,o23x6279])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0021 : Tree := (.split [o23x6821, o23x6407, o23x6750,
    o23x6827, o23x6275, o23x6783, o23x7006, o23x6095,
   o23x6659, o23x6810, o23x6514, o23x6482, o23x6258, o23x6815, o23x6481, o23x6491, o23x7002]
    q23x8f2Part0017 q23x8f2Part0018 q23x8f2Part0019 q23x8f2Part0020)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0022 : Tree := (.leaf [o23x6280, o23x6750,
   o23x6089, o23x6312, o23x6659, o23x6067])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0023 : Tree := (.leaf
    [o23x6750,o23x6089,o23x6659,o23x6810,o23x6067,o23x6258])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0024 : Tree := (.leaf [o23x6280, o23x6274, o23x6402,
    o23x6312, o23x6659, o23x6486, o23x6810, o23x6482,
   o23x6811, o23x6279])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0025 : Tree := (.leaf
    [o23x6280,o23x6274,o23x6089,o23x6800,o23x6312,o23x6810,o23x6067,o23x6482,o23x6279])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0026 : Tree := (.split [o23x6197, o23x6247, o23x6821,
    o23x6275, o23x6783, o23x7006, o23x6195, o23x6665,
   o23x6958, o23x6076, o23x6450, o23x6815, o23x6481, o23x6491] q23x8f2Part0022 q23x8f2Part0023
    q23x8f2Part0024 q23x8f2Part0025)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0027 : Tree := (.split [o23x6965, o23x6625, o23x6246,
    o23x6647, o23x6648, o23x6650, o23x6651, o23x6087,
   o23x6088, o23x6851, o23x6652, o23x6932, o23x7007, o23x6091, o23x6824, o23x6093, o23x6097,
   o23x6658, o23x6820, o23x6992, o23x6661, o23x6662, o23x6254, o23x6066, o23x6993, o23x6995,
   o23x7003, o23x6637, o23x6499, o23x6813, o23x6840, o23x6317, o23x7001, o23x6263, o23x6681,
   o23x6139, o23x7004, o23x7005] q23x8f2Part0015 q23x8f2Part0016 q23x8f2Part0021
    q23x8f2Part0026)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0028 : Tree := (.split [o23x6272, o23x6086, o23x6123,
    o23x6653, o23x6466, o23x6981, o23x6982,
    o23x6654, o23x6655, o23x6467, o23x6942, o23x6403, o23x6983, o23x6468, o23x6469, o23x6984,
    o23x6985, o23x6986, o23x6470, o23x6987, o23x6471, o23x6988, o23x6864, o23x6635, o23x6874,
    o23x6472, o23x6473, o23x6230, o23x6989, o23x6667, o23x6150, o23x6668, o23x6770, o23x6515,
    o23x6152, o23x6474, o23x6990, o23x6643, o23x6991, o23x6691] q23x8f2Part0000 q23x8f2Part0001
    q23x8f2Part0010 q23x8f2Part0027)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0029 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0030 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0031 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0032 : Tree := (.leaf
    [o23x6131,o23x6855,o23x6883,o23x6661,o23x6404,o23x7028,o23x6499])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0033 : Tree := (.leaf
    [o23x6466,o23x6820,o23x6955,o23x6471,o23x6499,o23x7029])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0034 : Tree := (.split [o23x7025, o23x6625, o23x6694,
    o23x6802, o23x6982, o23x6091, o23x7026, o23x6995, o23x7027,
   o23x6150, o23x6516, o23x6496] q23x8f2Part0030 q23x8f2Part0031 q23x8f2Part0032
    q23x8f2Part0033)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0035 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0036 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0037 : Tree := (.leaf [o23x6880,o23x6499])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0038 : Tree := (.leaf [o23x6499])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0039 : Tree := (.split [o23x6131, o23x7025, o23x6855,
    o23x6673, o23x6351, o23x6883, o23x6661, o23x6497,
   o23x6404, o23x7028, o23x6587] q23x8f2Part0035 q23x8f2Part0036 q23x8f2Part0037
    q23x8f2Part0038)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0040 : Tree := (.leaf [o23x7025, o23x6625, o23x6698])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0041 : Tree := (.leaf [o23x6131,o23x7025,o23x6880])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0042 : Tree := (.leaf
    [o23x6282,o23x6247,o23x6862,o23x6880,o23x6297])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0043 : Tree := (.leaf [o23x7025,o23x6625,o23x6880])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0044 : Tree := (.split [o23x6853, o23x6318, o23x6855,
    o23x6429, o23x6938, o23x6306, o23x6799, o23x6802,
   o23x6883, o23x6393, o23x6500, o23x7030, o23x7031, o23x6404, o23x6889, o23x6499, o23x6505,
   o23x6334, o23x6892] q23x8f2Part0040 q23x8f2Part0041 q23x8f2Part0042 q23x8f2Part0043)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0045 : Tree := (.leaf [o23x6150])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0046 : Tree := (.leaf [o23x6938,o23x7030])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0047 : Tree := (.leaf [o23x6282,o23x7030])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0048 : Tree := (.leaf [o23x6362,o23x7030])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0049 : Tree := (.split [o23x7025, o23x6853, o23x6855,
    o23x6625, o23x6306, o23x6799, o23x6694, o23x6802,
   o23x6883, o23x6091, o23x6404, o23x7028, o23x6959, o23x6496] q23x8f2Part0045 q23x8f2Part0046
    q23x8f2Part0047 q23x8f2Part0048)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0050 : Tree := (.split [o23x6816, o23x6246, o23x6626,
    o23x6821,
   o23x7018, o23x7019, o23x6089, o23x6489, o23x6653, o23x6275, o23x6401, o23x6251, o23x6371,
   o23x6805, o23x6064, o23x6944, o23x6344, o23x6826, o23x6490, o23x6470, o23x7020, o23x6501,
   o23x6502, o23x6949, o23x6478, o23x6946, o23x7021, o23x6479, o23x6668, o23x6866, o23x7022,
   o23x6681, o23x6492, o23x6643, o23x6081, o23x7023, o23x6964, o23x7024, o23x6692] q23x8f2Part0034
    q23x8f2Part0039 q23x8f2Part0044 q23x8f2Part0049)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0051 : Tree := (.leaf [o23x7025, o23x6673, o23x6628,
    o23x6251])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0052 : Tree := (.leaf [o23x6060,o23x6110,o23x6104])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0053 : Tree := (.leaf [o23x6060,o23x6855])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0054 : Tree := (.leaf [o23x7025,o23x6855,o23x6251])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0055 : Tree := (.split [o23x6131, o23x7018,
   o23x6089, o23x6430, o23x6401, o23x6140, o23x6661, o23x6099, o23x6478, o23x7021, o23x6587,
   o23x7022, o23x6964] q23x8f2Part0051 q23x8f2Part0052 q23x8f2Part0053 q23x8f2Part0054)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0056 : Tree := (.leaf [o23x6104])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0057 : Tree := (.leaf [o23x6477])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0058 : Tree := (.leaf [o23x6104])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0059 : Tree := (.leaf [o23x6318])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0060 : Tree := (.split [o23x6131, o23x6060, o23x6110,
    o23x6089, o23x6140, o23x6661, o23x6585, o23x6997] q23x8f2Part0056 q23x8f2Part0057
    q23x8f2Part0058 q23x8f2Part0059)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0061 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0063 : Tree := (.leaf [o23x6959])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0064 : Tree := (.leaf [o23x6959])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0065 : Tree := (.split
    [o23x6060,o23x6318,o23x6855,o23x6702,o23x6061,o23x6140,o23x6585] q23x8f2Part0061
    q23x8f2Part0062 q23x8f2Part0063 q23x8f2Part0064)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0066 : Tree := (.leaf [o23x6131, o23x6251])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0067 : Tree := (.leaf [o23x6131,o23x6060])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0068 : Tree := (.leaf [o23x6284,o23x6702,o23x6369,o23x6959])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0069 : Tree := (.leaf [o23x6251,o23x6786,o23x6959])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0070 : Tree := (.split [o23x6318, o23x6855, o23x6816,
    o23x6246, o23x6247, o23x6306, o23x7018, o23x6301,
   o23x6799, o23x6401, o23x6371, o23x6470, o23x6478, o23x7022, o23x7037, o23x6792] q23x8f2Part0066
    q23x8f2Part0067 q23x8f2Part0068 q23x8f2Part0069)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0071 : Tree := (.split [o23x6853, o23x6429, o23x6938,
    o23x6698, o23x6609, o23x6351, o23x6880, o23x7019,
   o23x6310, o23x6275, o23x6297, o23x6398, o23x6883, o23x6948, o23x6805, o23x6500, o23x6064,
   o23x6806, o23x6944, o23x7030, o23x6344, o23x6160, o23x6826, o23x7020, o23x6497, o23x6404,
   o23x6501, o23x6949, o23x6504, o23x6406, o23x6946, o23x7032, o23x6479, o23x7028, o23x6074,
   o23x6866, o23x6812, o23x6505, o23x6413, o23x6506, o23x7033, o23x7034, o23x6338, o23x6492,
   o23x6508, o23x6607, o23x7035, o23x6465, o23x7036, o23x6692] q23x8f2Part0055 q23x8f2Part0060
    q23x8f2Part0065 q23x8f2Part0070)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0072 : Tree := (.leaf [o23x6359, o23x6251, o23x6371,
    o23x6064])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0073 : Tree := (.leaf [o23x6698,o23x6359,o23x6371,o23x7033])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0074 : Tree := (.leaf [o23x6319,o23x6359,o23x6383])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0075 : Tree := (.leaf [o23x6274,o23x6371])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0076 : Tree := (.split [o23x6246, o23x6429, o23x6948]
    q23x8f2Part0072 q23x8f2Part0073 q23x8f2Part0074 q23x8f2Part0075)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0077 : Tree := (.leaf [o23x6702,o23x6140])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0078 : Tree := (.leaf [o23x6702,o23x7038,o23x6140])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0079 : Tree := (.leaf [o23x6702,o23x7038,o23x6383])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0080 : Tree := (.leaf [o23x6246,o23x6698,o23x6383])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0081 : Tree := (.split [o23x6284,o23x6319,o23x6359,o23x6924]
    q23x8f2Part0077 q23x8f2Part0078 q23x8f2Part0079 q23x8f2Part0080)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0086 : Tree := (.split
    [o23x6284,o23x6319,o23x6383,o23x6347,o23x6924,o23x6947] q23x8f2Part0082 q23x8f2Part0083
    q23x8f2Part0084 q23x8f2Part0085)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0087 : Tree := (.leaf [o23x6429,o23x6371])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0088 : Tree := (.leaf [o23x6319,o23x6924])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0089 : Tree := (.leaf [o23x6284,o23x6319,o23x6924])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0090 : Tree := (.leaf [o23x6284,o23x6795])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0091 : Tree := (.split [o23x6246,o23x6274,o23x6383]
    q23x8f2Part0087 q23x8f2Part0088 q23x8f2Part0089 q23x8f2Part0090)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0092 : Tree := (.split [o23x6853, o23x6282, o23x6855,
    o23x6816, o23x6938, o23x6247, o23x6821, o23x6306,
   o23x6301, o23x6799, o23x6880, o23x6822, o23x6778, o23x6310, o23x6275, o23x6932, o23x6401,
   o23x6297, o23x6398, o23x6883, o23x6252, o23x6382, o23x6403, o23x6500, o23x6369, o23x6944,
   o23x6290, o23x6160, o23x6404, o23x6925, o23x6949, o23x6946, o23x7032, o23x6959, o23x6866,
   o23x6681, o23x6338, o23x6492, o23x6964] q23x8f2Part0076 q23x8f2Part0081 q23x8f2Part0086
    q23x8f2Part0091)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0093 : Tree := (.leaf [o23x7025, o23x6625, o23x7018])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0094 : Tree := (.leaf [o23x7025,o23x6625,o23x7018])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0095 : Tree := (.leaf [o23x6648,o23x7018,o23x6837,o23x6929])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0096 : Tree := (.leaf [o23x7025,o23x6625,o23x6784,o23x6925])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0097 : Tree := (.split [o23x6694, o23x6653, o23x6091,
    o23x6064, o23x6479,
   o23x6866, o23x6451, o23x6496, o23x6936] q23x8f2Part0093 q23x8f2Part0094 q23x8f2Part0095
    q23x8f2Part0096)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0098 : Tree := (.leaf [o23x7019, o23x6653, o23x6478])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0099 : Tree := (.leaf [o23x6429,o23x7019,o23x7040])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0101 : Tree := (.leaf [o23x6451,o23x6936])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0102 : Tree := (.split [o23x6938, o23x6880, o23x6489,
    o23x6064, o23x6160, o23x6925, o23x6949, o23x6866] q23x8f2Part0098 q23x8f2Part0099
    q23x8f2Part0100 q23x8f2Part0101)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0103 : Tree := (.leaf [o23x6866, o23x6936])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0104 : Tree := (.leaf [o23x6489,o23x6383])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0105 : Tree := (.leaf [o23x6284,o23x6383,o23x6838])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0106 : Tree := (.leaf [o23x6284,o23x6086,o23x6784,o23x6936])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0107 : Tree := (.split [o23x6938, o23x6880, o23x6160,
    o23x6925, o23x6949, o23x6451, o23x6338, o23x6795] q23x8f2Part0103 q23x8f2Part0104
    q23x8f2Part0105 q23x8f2Part0106)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0108 : Tree := (.leaf [o23x6272, o23x6284, o23x6157,
    o23x6496])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0109 : Tree := (.leaf [o23x6835])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0110 : Tree := (.leaf [o23x6284,o23x6882])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0111 : Tree := (.leaf [o23x6284,o23x6882,o23x6157])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0112 : Tree := (.split [o23x6648, o23x6086, o23x6784,
    o23x6091, o23x6925, o23x6837, o23x6929, o23x6813,
   o23x6451, o23x6338, o23x6936, o23x6795] q23x8f2Part0108 q23x8f2Part0109 q23x8f2Part0110
    q23x8f2Part0111)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0113 : Tree := (.split [o23x6853, o23x6282, o23x6855,
    o23x6816, o23x6246, o23x6821, o23x6306, o23x6301,
   o23x6362, o23x6862, o23x6799, o23x6822, o23x6310, o23x6779, o23x6275, o23x6932, o23x6802,
   o23x6401, o23x6288, o23x6297, o23x6883, o23x6393, o23x6251, o23x6371, o23x6403, o23x6500,
   o23x6289, o23x7030, o23x6344, o23x6404, o23x7039, o23x6959, o23x6499, o23x6931, o23x6892,
   o23x6681, o23x6493, o23x6455] q23x8f2Part0097 q23x8f2Part0102 q23x8f2Part0107
    q23x8f2Part0112)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0114 : Tree := (.split [o23x6405, o23x6645, o23x6646,
    o23x6817, o23x6416, o23x6248, o23x6650, o23x6851,
   o23x6800, o23x6801, o23x6819, o23x6834, o23x6934, o23x6485, o23x6803, o23x6364, o23x6417,
   o23x6824, o23x6408, o23x6899, o23x6384, o23x7010, o23x6385, o23x6809, o23x6487, o23x6935,
   o23x6355, o23x6994, o23x7011, o23x7012, o23x7013, o23x7014, o23x6989, o23x6488, o23x6292,
   o23x6434, o23x7015, o23x6438, o23x6814, o23x6701, o23x6481, o23x6877, o23x7016, o23x6463,
   o23x6945, o23x6937, o23x6677, o23x7017] q23x8f2Part0050 q23x8f2Part0071 q23x8f2Part0092
    q23x8f2Part0113)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0115 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0116 : Tree := (.leaf [o23x6816,o23x6824])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0117 : Tree := (.leaf [o23x6816])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0118 : Tree := (.leaf [o23x7045])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0119 : Tree := (.split [o23x6280, o23x6088, o23x6800,
    o23x6312,
   o23x6093, o23x6661, o23x7044, o23x6635, o23x6811] q23x8f2Part0115 q23x8f2Part0116
    q23x8f2Part0117 q23x8f2Part0118)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0120 : Tree := (.leaf [o23x6280, o23x6800, o23x6093,
    o23x6661, o23x7009])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0121 : Tree := (.leaf [o23x6093,o23x6661,o23x7009,o23x7002])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0122 : Tree := (.leaf
    [o23x6817,o23x6800,o23x6811,o23x7009,o23x7002])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0123 : Tree := (.leaf
    [o23x6280,o23x6817,o23x6800,o23x6093,o23x6661,o23x6811])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0124 : Tree := (.split [o23x6816, o23x6088, o23x6802,
    o23x6824, o23x6983, o23x6468, o23x6470, o23x6635,
   o23x6139, o23x6991] q23x8f2Part0120 q23x8f2Part0121 q23x8f2Part0122 q23x8f2Part0123)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0125 : Tree := (.leaf [o23x6280, o23x6088, o23x6635])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0126 : Tree := (.leaf [o23x6801,o23x6983,o23x7009])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0127 : Tree := (.leaf
    [o23x6248,o23x6799,o23x6801,o23x6121,o23x6265])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0128 : Tree := (.leaf
    [o23x6799,o23x6801,o23x6121,o23x6252,o23x6908,o23x6974,o23x6139])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0129 : Tree := (.split [o23x6817, o23x6416, o23x6800,
    o23x6802, o23x6295, o23x6470, o23x6811, o23x6931] q23x8f2Part0125 q23x8f2Part0126
    q23x8f2Part0127 q23x8f2Part0128)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0130 : Tree := (.leaf [o23x6252, o23x6093, o23x6661])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0131 : Tree := (.leaf [o23x6661])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0132 : Tree := (.leaf [o23x6252,o23x6908])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0133 : Tree := (.leaf [o23x6252,o23x6661,o23x6908])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0134 : Tree := (.split [o23x6280, o23x6817, o23x6416,
    o23x6088, o23x6800, o23x6470, o23x7045, o23x6635,
   o23x6811] q23x8f2Part0130 q23x8f2Part0131 q23x8f2Part0132 q23x8f2Part0133)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0135 : Tree := (.split [o23x6965, o23x6625, o23x6247,
    o23x6648,
   o23x6087, o23x6274, o23x6851, o23x6653, o23x6705, o23x6827, o23x6981, o23x6783, o23x6467,
   o23x7006, o23x6574, o23x7042, o23x6706, o23x6469, o23x6195, o23x6658, o23x6992, o23x6985,
   o23x6486, o23x6066, o23x6993, o23x7043, o23x6444, o23x6473, o23x7003, o23x6989, o23x6150,
   o23x6259, o23x6387, o23x6958, o23x6515, o23x6499, o23x6813, o23x6317, o23x6474, o23x6999,
   o23x6315, o23x7001, o23x6279, o23x7005] q23x8f2Part0119 q23x8f2Part0124 q23x8f2Part0129
    q23x8f2Part0134)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0136 : Tree := (.leaf [o23x6647, o23x6750, o23x6088,
    o23x6652, o23x6659, o23x6066, o23x6139, o23x7004])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0137 : Tree := (.leaf
    [o23x6626,o23x6647,o23x7019,o23x6800,o23x6652,o23x6477,o23x6659,o23x6365])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0138 : Tree := (.leaf
    [o23x6626,o23x7019,o23x6274,o23x6800,o23x6344,o23x6365,o23x6449])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0139 : Tree := (.leaf
    [o23x6247,o23x6274,o23x6800,o23x6706,o23x6066])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0140 : Tree := (.split [o23x6648, o23x6087, o23x6089,
    o23x6705, o23x6827, o23x6783, o23x7042, o23x6136,
   o23x6983, o23x6658, o23x6635, o23x6499, o23x6317, o23x6516, o23x6643, o23x6691, o23x7005]
    q23x8f2Part0136 q23x8f2Part0137 q23x8f2Part0138 q23x8f2Part0139)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0141 : Tree := (.leaf [o23x6087, o23x6705, o23x6477,
    o23x6659, o23x6998, o23x6991, o23x6691, o23x7005])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0142 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0143 : Tree := (.leaf
    [o23x6248,o23x6944,o23x6385,o23x6499,o23x6262])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0144 : Tree := (.leaf
    [o23x6248,o23x6087,o23x6705,o23x6449,o23x6499,o23x6262,o23x6691,o23x7005])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0145 : Tree := (.split [o23x6626, o23x7018, o23x7019,
    o23x6089, o23x6800, o23x6801, o23x6899, o23x6344,
   o23x6984, o23x6986, o23x6987, o23x6471, o23x6365, o23x6635, o23x6516, o23x6643] q23x8f2Part0141
    q23x8f2Part0142 q23x8f2Part0143 q23x8f2Part0144)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0146 : Tree := (.leaf [o23x6087, o23x6705, o23x6783])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0147 : Tree := (.leaf [o23x6405,o23x7018,o23x6516])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0148 : Tree := (.leaf [o23x6853,o23x6855,o23x6889,o23x6813])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0149 : Tree := (.leaf [o23x6853,o23x6087,o23x6783,o23x7028])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0150 : Tree := (.split [o23x6626, o23x6648, o23x6306,
    o23x6248, o23x6362, o23x6799, o23x7019, o23x6274,
   o23x6089, o23x6800, o23x6801, o23x6899, o23x6344, o23x6518, o23x6499, o23x6931, o23x6643]
    q23x8f2Part0146 q23x8f2Part0147 q23x8f2Part0148 q23x8f2Part0149)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0151 : Tree := (.leaf [o23x6247, o23x6827, o23x6136,
    o23x6706, o23x6195, o23x6317])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0152 : Tree := (.leaf
    [o23x6626,o23x6306,o23x6248,o23x7019,o23x6899,o23x6643])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0153 : Tree := (.leaf
    [o23x6626,o23x6247,o23x6306,o23x6248,o23x6899,o23x6438,o23x7046,o23x6265])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0154 : Tree := (.leaf
    [o23x6247,o23x6306,o23x6248,o23x6827,o23x6706,o23x6195,o23x6265])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0155 : Tree := (.split [o23x6648, o23x6362, o23x6799,
    o23x6087, o23x6274, o23x6800, o23x6801, o23x6705,
   o23x6121, o23x6783, o23x6344, o23x6696, o23x6987, o23x6811, o23x6499, o23x6931, o23x6869,
   o23x6474] q23x8f2Part0151 q23x8f2Part0152 q23x8f2Part0153 q23x8f2Part0154)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0156 : Tree := (.split [o23x6965, o23x6816, o23x6625,
    o23x6817, o23x6416, o23x6851, o23x6653, o23x6802,
   o23x6824, o23x6064, o23x6985, o23x6486, o23x6470, o23x7031, o23x6949, o23x6935, o23x6478,
   o23x6993, o23x6514, o23x6150, o23x7009, o23x6515, o23x7001, o23x6496, o23x6279, o23x7002]
    q23x8f2Part0140 q23x8f2Part0145 q23x8f2Part0150 q23x8f2Part0155)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0157 : Tree := (.leaf [o23x6286, o23x6705, o23x6706,
    o23x6985, o23x6150, o23x6474])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0158 : Tree := (.leaf
    [o23x6899,o23x6985,o23x7039,o23x6150,o23x6518,o23x6438])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0159 : Tree := (.leaf [o23x6899,o23x7048,o23x6518,o23x6438])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0160 : Tree := (.leaf
    [o23x6245,o23x6776,o23x6286,o23x6784,o23x6252])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0161 : Tree := (.split [o23x6965, o23x6625, o23x6247,
    o23x6195, o23x6696, o23x6478, o23x6515,
   o23x7047, o23x6496] q23x8f2Part0157 q23x8f2Part0158 q23x8f2Part0159 q23x8f2Part0160)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0162 : Tree := (.leaf [o23x6965, o23x6626, o23x7019,
   o23x6150])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0163 : Tree := (.leaf [o23x6282,o23x6965,o23x6855,o23x6626])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0164 : Tree := (.leaf [o23x6282,o23x6855,o23x6310])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0165 : Tree := (.leaf [o23x6282,o23x6965,o23x6855,o23x6310])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0166 : Tree := (.split [o23x6853, o23x6625, o23x6301,
    o23x6089, o23x6899, o23x6404, o23x6478, o23x6989,
   o23x7039, o23x6889, o23x6518, o23x6438, o23x6496] q23x8f2Part0162 q23x8f2Part0163
    q23x8f2Part0164 q23x8f2Part0165)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0167 : Tree := (.leaf
    [o23x6853,o23x6282,o23x6245,o23x6284,o23x6855,o23x6625])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0168 : Tree := (.leaf [o23x6273, o23x6706])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0169 : Tree := (.leaf [o23x6282,o23x6855,o23x6293])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0170 : Tree := (.leaf [o23x6282,o23x6855,o23x6293])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0171 : Tree := (.leaf [o23x6282,o23x6273,o23x6706,o23x6293])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0172 : Tree := (.split [o23x6191, o23x6245, o23x6625,
    o23x6247, o23x6649, o23x6776, o23x6784, o23x6252,
   o23x6195, o23x6825, o23x6157] q23x8f2Part0168 q23x8f2Part0169 q23x8f2Part0170
    q23x8f2Part0171)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0173 : Tree := (.split [o23x6816, o23x6817, o23x6416,
    o23x6648, o23x6306, o23x6248, o23x6362, o23x6799,
   o23x6087, o23x6822, o23x6274, o23x6851, o23x6800, o23x6801, o23x6802, o23x6783, o23x6289,
   o23x6344, o23x6809, o23x6470, o23x7031, o23x6955, o23x6935, o23x6519, o23x6292, o23x6811,
   o23x6449, o23x6499, o23x6931, o23x6813, o23x6869, o23x6892, o23x6122, o23x7046, o23x7029,
   o23x6265] q23x8f2Part0161 q23x8f2Part0166 q23x8f2Part0167 q23x8f2Part0172)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0174 : Tree := (.leaf [o23x6647, o23x6088])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0175 : Tree := (.leaf [o23x6799,o23x6705,o23x6150])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0176 : Tree := (.leaf [o23x6245,o23x6799,o23x6273,o23x6808])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0177 : Tree := (.leaf [o23x6245,o23x6799,o23x6273,o23x6808])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0178 : Tree := (.split [o23x6280, o23x6649, o23x6281,
    o23x6066, o23x6317,
   o23x6474] q23x8f2Part0174 q23x8f2Part0175 q23x8f2Part0176 q23x8f2Part0177)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0179 : Tree := (.leaf [o23x6705, o23x6281, o23x6066,
   o23x6974, o23x6150, o23x6317])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0180 : Tree := (.leaf [o23x6705,o23x6985,o23x6150,o23x6317])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0181 : Tree := (.leaf [o23x6245,o23x6784,o23x6122])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0182 : Tree := (.leaf
    [o23x6245,o23x6273,o23x6784,o23x6281,o23x6317])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0183 : Tree := (.split [o23x6799, o23x6653, o23x6801,
    o23x7042, o23x6474] q23x8f2Part0179 q23x8f2Part0180 q23x8f2Part0181 q23x8f2Part0182)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0184 : Tree := (.leaf [o23x6808,
   o23x6281, o23x6317])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0185 : Tree := (.leaf [o23x6306])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0186 : Tree := (.leaf [o23x6306,o23x6808])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0187 : Tree := (.leaf [o23x6808,o23x6281])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0188 : Tree := (.split [o23x6245, o23x6649, o23x6776,
    o23x6799, o23x6273, o23x6822, o23x6784] q23x8f2Part0184 q23x8f2Part0185 q23x8f2Part0186
    q23x8f2Part0187)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0189 : Tree := (.leaf [o23x6066, o23x6474])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0190 : Tree := (.leaf [o23x6776,o23x6066])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0191 : Tree := (.leaf [o23x6776])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0192 : Tree := (.leaf [o23x6776,o23x6066])
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0193 : Tree := (.split [o23x6245, o23x6280, o23x6649,
    o23x6799, o23x6273, o23x6784, o23x6808, o23x6281,
   o23x6317] q23x8f2Part0189 q23x8f2Part0190 q23x8f2Part0191 q23x8f2Part0192)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0194 : Tree := (.split [o23x6191, o23x6816, o23x6625,
    o23x6817, o23x6416, o23x6247, o23x6648, o23x6087,
   o23x6274, o23x6800, o23x6121, o23x6802, o23x6783, o23x6252, o23x7006, o23x6768, o23x6706,
   o23x6469, o23x6195, o23x6696, o23x6658, o23x6809, o23x6470, o23x7031, o23x6908, o23x6478,
   o23x6993, o23x6666, o23x6865, o23x6811, o23x6515, o23x6499, o23x6931, o23x6193, o23x6157,
   o23x7029, o23x6642, o23x6265] q23x8f2Part0178 q23x8f2Part0183 q23x8f2Part0188
    q23x8f2Part0193)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0195 : Tree := (.split [o23x6272, o23x6246, o23x6821,
    o23x6086, o23x6650, o23x6694, o23x6275, o23x6932,
   o23x6466, o23x6402, o23x6393, o23x6251, o23x6091, o23x6371, o23x6655, o23x6805, o23x6820,
   o23x6662, o23x6826, o23x6810, o23x6254, o23x7041, o23x6995, o23x6325, o23x6482, o23x6787,
   o23x7021, o23x6102, o23x6495, o23x6434, o23x6866, o23x6839, o23x6840, o23x6815, o23x6481,
   o23x6263, o23x6451, o23x6491, o23x6681] q23x8f2Part0135 q23x8f2Part0156 q23x8f2Part0173
    q23x8f2Part0194)
/-- Generated certificate helper. -/
noncomputable def q23x8f2Part0196 : Tree := (.split [] q23x8f2Part0028 q23x8f2Part0029
    q23x8f2Part0114 q23x8f2Part0195)

/-- Generated certificate tree. -/
noncomputable def q23x8f2 : Tree := q23x8f2Part0196
theorem okq23x8f2 : (covered 23 dirs23 (4, 0, 4) (0, 1, 0) (1, 0, 1) q23x8f2 |||
  (sunMask% [
      "64001z15/1z14/14z52/1z63/20000001z115/4z99/190032z13/1210000000248300012z10/20",
      "0066000d8z39/2c8120000401z13/81048z10/150022z24/400000004010800000200020010ez3",
      "2/1z39/32z35/248z26/14420000080110432000004z17/14z59/1000000032098002020008800",
      "0000000220080002z45/40008z14/cz40/2000000004110az12/10az33/40000001z386/984061",
      "000000021004z47/800018z29/308z18/42z11/84001cz11/3004z19/401z13/41z57/2z27/8z1",
      "66/884022210088z15/40220000a000d0204002044z17/4000000001z100/400000008z99/8z89",
      "/2z495/2z508/8z68/822000008z26/1z241/2z73/401z14/301z250/88002020008z18/20401z",
      "41/1z24/4z13/8z44/10000000014200400000001z1699/1008z35/4z356/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
