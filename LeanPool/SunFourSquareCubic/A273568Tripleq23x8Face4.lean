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


/-- Subdivision tree `q23x8f4` for the tripleq23x8face4 case. -/
noncomputable def q23x8f4Part0000 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0001 : Tree := (.leaf [o23x6123, o23x6477,
   o23x6469, o23x6119, o23x6634, o23x6170])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0002 : Tree := (.leaf [o23x6155,o23x6119,o23x6170])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0003 : Tree := (.leaf
    [o23x6484,o23x6574,o23x6469,o23x6820,o23x6873,o23x6259,o23x6122])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0004 : Tree := (.leaf
    [o23x6155,o23x6119,o23x6873,o23x6170,o23x6259])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0005 : Tree := (.split [o23x6060, o23x6180, o23x6627,
    o23x6062, o23x6629, o23x7050, o23x6674, o23x6660,
   o23x6636, o23x6488, o23x6639, o23x6684, o23x6222, o23x6682] q23x8f4Part0001 q23x8f4Part0002
    q23x8f4Part0003 q23x8f4Part0004)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0006 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0007 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0008 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0009 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0010 : Tree := (.split [o23x6272, o23x6246, o23x6090,
    o23x6484, o23x6467, o23x6942, o23x6469, o23x6820,
   o23x6254, o23x6993, o23x6069, o23x6488, o23x6840, o23x6830] q23x8f4Part0006 q23x8f4Part0007
    q23x8f4Part0008 q23x8f4Part0009)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0011 : Tree := (.leaf [o23x6060, o23x6062, o23x6639,
    o23x6122, o23x6107])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0012 : Tree := (.leaf
    [o23x6060,o23x6280,o23x6629,o23x6674,o23x6170,o23x6639])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0013 : Tree := (.leaf [o23x7025,o23x6280,o23x6932,o23x6840])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0014 : Tree := (.leaf
    [o23x6280,o23x6932,o23x6441,o23x6786,o23x6115,o23x6682,o23x6107])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0015 : Tree := (.split [o23x6180, o23x6627, o23x6312,
    o23x6484, o23x6760, o23x6574, o23x7050, o23x6469,
   o23x6820, o23x6660, o23x6873, o23x6993, o23x6259, o23x6488, o23x6722, o23x6830, o23x6736,
   o23x6222] q23x8f4Part0011 q23x8f4Part0012 q23x8f4Part0013 q23x8f4Part0014)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0016 : Tree := (.split [o23x6625, o23x6645,
    o23x6626, o23x6647, o23x6197, o23x6650, o23x6651, o23x6273, o23x6088, o23x6089, o23x6652,
    o23x6653, o23x6206, o23x6121, o23x6466, o23x6781, o23x6063, o23x6981, o23x6654, o23x6092,
    o23x6114, o23x6679, o23x6095, o23x6468, o23x6656, o23x6658, o23x6659, o23x6662, o23x6663,
    o23x6100, o23x6664, o23x6066, o23x6633, o23x6635, o23x6473, o23x6989, o23x6667, o23x6680,
    o23x6073, o23x6074, o23x6075, o23x6187, o23x6317, o23x6681, o23x6496, o23x6078, o23x6079,
    o23x6669, o23x6936] q23x8f4Part0000 q23x8f4Part0005 q23x8f4Part0010 q23x8f4Part0015)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0017 : Tree := (.leaf [o23x6143, o23x6092,
   o23x6667])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0018 : Tree := (.leaf [o23x6165,o23x6143,o23x6092])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0019 : Tree := (.leaf [o23x6092,o23x6667,o23x6259])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0020 : Tree := (.leaf [o23x6165,o23x6143,o23x6675])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0021 : Tree := (.split [o23x6060, o23x6645,
   o23x6650, o23x6627, o23x6088, o23x6652, o23x6674, o23x6660, o23x6119, o23x6662, o23x6065,
   o23x6633, o23x7108, o23x6170, o23x6074, o23x6639, o23x6108] q23x8f4Part0017 q23x8f4Part0018
    q23x8f4Part0019 q23x8f4Part0020)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0022 : Tree := (.leaf [o23x6060, o23x6652, o23x6700,
    o23x6126])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0023 : Tree := (.leaf [o23x6060,o23x6110,o23x6740,o23x6748])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0024 : Tree := (.leaf [o23x6088,o23x6652])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0025 : Tree := (.leaf
    [o23x6740,o23x6748,o23x6954,o23x6088,o23x6123])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0026 : Tree := (.split [o23x6165, o23x6645, o23x6143,
    o23x6627, o23x6693, o23x6629, o23x6610, o23x6674,
   o23x6119, o23x6065, o23x6633, o23x6634, o23x7108, o23x6069, o23x6170, o23x6762, o23x6074,
   o23x6639, o23x6675] q23x8f4Part0022 q23x8f4Part0023 q23x8f4Part0024 q23x8f4Part0025)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0027 : Tree := (.leaf [o23x6674,
   o23x6820, o23x6660, o23x6119, o23x6170, o23x6667, o23x6488, o23x6762, o23x6639])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0028 : Tree := (.leaf
    [o23x6143,o23x6954,o23x6167,o23x6674,o23x6660,o23x6119,o23x6170,o23x6762])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0029 : Tree := (.leaf
    [o23x6954,o23x6932,o23x6441,o23x6820,o23x6786,o23x6257,o23x6311])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0030 : Tree := (.leaf
    [o23x6740,o23x6954,o23x6441,o23x6167,o23x6469])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0031 : Tree := (.split [o23x6645, o23x6650, o23x6627,
    o23x6088, o23x6652, o23x6629, o23x6662, o23x6065,
   o23x6633, o23x7108, o23x6259, o23x6074, o23x6691, o23x7109, o23x6936] q23x8f4Part0027
    q23x8f4Part0028 q23x8f4Part0029 q23x8f4Part0030)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0032 : Tree := (.leaf [o23x6645, o23x6693, o23x6652,
   o23x6674, o23x6065, o23x6634, o23x6170, o23x6074, o23x6675])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0033 : Tree := (.leaf
    [o23x6748,o23x6693,o23x6610,o23x6674,o23x6065,o23x6241,o23x6744])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0034 : Tree := (.leaf
    [o23x6693,o23x6652,o23x6441,o23x6065,o23x6066,o23x6241])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0035 : Tree := (.leaf
    [o23x6748,o23x6693,o23x6441,o23x6312,o23x6065,o23x6066,o23x6241,o23x6744])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0036 : Tree := (.split [o23x6165, o23x6740, o23x6647,
    o23x6197, o23x6954, o23x6650, o23x6088, o23x6121,
   o23x6629, o23x6775, o23x6557, o23x6762, o23x6936] q23x8f4Part0032 q23x8f4Part0033
    q23x8f4Part0034 q23x8f4Part0035)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0037 : Tree := (.split [o23x6625, o23x6710, o23x6155,
    o23x6703, o23x6626, o23x6180, o23x6699, o23x6651,
   o23x6090, o23x6062, o23x6206, o23x6063, o23x6183, o23x6184, o23x6729, o23x6654, o23x6114,
   o23x6760, o23x6630, o23x6064, o23x6458, o23x7050, o23x6095, o23x6656, o23x6696, o23x6658,
   o23x6873, o23x6663, o23x6100, o23x6711, o23x6115, o23x6635, o23x6719, o23x6230, o23x6680,
   o23x6187, o23x6707, o23x6733, o23x7106, o23x6640, o23x6077, o23x6078, o23x6079, o23x6736,
   o23x7107, o23x6737, o23x6222, o23x6682, o23x6107, o23x6708] q23x8f4Part0021 q23x8f4Part0026
    q23x8f4Part0031 q23x8f4Part0036)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0038 : Tree := (.leaf [o23x6626, o23x6092, o23x6075,
    o23x6669])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0039 : Tree := (.leaf
    [o23x6626,o23x6180,o23x6273,o23x6092,o23x7050,o23x6680,o23x6722])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0040 : Tree := (.leaf [o23x6824,o23x6075])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0041 : Tree := (.leaf [o23x6180,o23x6680,o23x6075,o23x6722])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0042 : Tree := (.split [o23x6246, o23x6750, o23x6653,
    o23x6206, o23x6654, o23x6467, o23x6114, o23x6468,
   o23x6656, o23x6659, o23x6992, o23x6873, o23x6254, o23x6100, o23x6073, o23x6488, o23x6074,
   o23x6958, o23x6263] q23x8f4Part0038 q23x8f4Part0039 q23x8f4Part0040 q23x8f4Part0041)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0043 : Tree := (.leaf [o23x6092, o23x6659, o23x6254,
    o23x6633, o23x6488, o23x6958])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0044 : Tree := (.leaf [o23x6786,o23x6065,o23x7108,o23x6488])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0045 : Tree := (.leaf
    [o23x6659,o23x6786,o23x6257,o23x6488,o23x6958])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0046 : Tree := (.leaf
    [o23x6786,o23x6257,o23x7108,o23x7110,o23x6958,o23x7111])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0047 : Tree := (.split [o23x6155, o23x6626, o23x6180,
    o23x6653, o23x6206, o23x6654, o23x6114, o23x6760,
   o23x7050, o23x6468, o23x6656, o23x6873, o23x6100, o23x6664, o23x6115, o23x6680, o23x6074,
   o23x6722, o23x6078] q23x8f4Part0043 q23x8f4Part0044 q23x8f4Part0045 q23x8f4Part0046)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0048 : Tree := (.leaf [o23x6246, o23x6821, o23x6750,
    o23x6653,
   o23x6654, o23x6824, o23x6659])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0049 : Tree := (.leaf
    [o23x6180,o23x6206,o23x6654,o23x6114,o23x6873,o23x6100,o23x6680,o23x6074,o23x6722])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0050 : Tree := (.leaf
    [o23x6246,o23x6821,o23x6274,o23x6800,o23x6482,o23x6481,o23x6279])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0051 : Tree := (.leaf
    [o23x6155,o23x6180,o23x6274,o23x6800,o23x6680,o23x6261])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0052 : Tree := (.split [o23x6417, o23x6467, o23x6805,
    o23x6468, o23x6992, o23x6254, o23x6257, o23x6995,
   o23x7011, o23x6958, o23x6356, o23x6263] q23x8f4Part0048 q23x8f4Part0049 q23x8f4Part0050
    q23x8f4Part0051)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0053 : Tree := (.leaf [o23x6206,
   o23x6467, o23x6760, o23x6468, o23x6100, o23x7011, o23x6074, o23x6356])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0054 : Tree := (.leaf
    [o23x6206,o23x6654,o23x6467,o23x6760,o23x6468,o23x6100,o23x6074,o23x7111])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0055 : Tree := (.leaf
    [o23x6274,o23x6467,o23x7043,o23x7011,o23x6356])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0056 : Tree := (.leaf [o23x6760,o23x6100,o23x7111,o23x6356])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0057 : Tree := (.split [o23x6155, o23x6180, o23x6800,
    o23x6417, o23x6114, o23x7050, o23x6873, o23x6786,
   o23x6115, o23x6995, o23x6680, o23x7110, o23x6958, o23x6722, o23x6263] q23x8f4Part0053
    q23x8f4Part0054 q23x8f4Part0055 q23x8f4Part0056)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0058 : Tree := (.split [o23x7025, o23x6625, o23x6280,
    o23x6647, o23x6197, o23x6650, o23x6651, o23x6088,
   o23x6089, o23x6652, o23x6121, o23x6932, o23x6466, o23x6398, o23x6981, o23x6312, o23x6783,
   o23x6574, o23x6469, o23x6820, o23x6661, o23x6985, o23x6662, o23x6066, o23x6993, o23x6635,
   o23x6473, o23x6989, o23x6667, o23x6259, o23x6840, o23x6317, o23x6311, o23x6830, o23x6079]
    q23x8f4Part0042 q23x8f4Part0047 q23x8f4Part0052 q23x8f4Part0057)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0059 : Tree := (.leaf [o23x6645, o23x6627, o23x6466,
    o23x6781, o23x6065, o23x7108,
   o23x6074, o23x6222, o23x6841, o23x6682])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0060 : Tree := (.leaf
    [o23x6740,o23x6742,o23x7108,o23x6719,o23x6557,o23x6074,o23x6222])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0061 : Tree := (.leaf
    [o23x7025,o23x6466,o23x6074,o23x6958,o23x6840])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0062 : Tree := (.leaf [o23x6740,o23x6742,o23x6719,o23x6841])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0063 : Tree := (.split [o23x6625, o23x6703, o23x6626,
   o23x6650, o23x6699, o23x6651, o23x6652, o23x6206, o23x6063, o23x6095, o23x6662, o23x6786,
   o23x6100, o23x6635, o23x6473, o23x6989, o23x6667, o23x7112, o23x6317, o23x6311, o23x6078,
   o23x6079, o23x7107] q23x8f4Part0059 q23x8f4Part0060 q23x8f4Part0061 q23x8f4Part0062)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0064 : Tree := (.leaf [o23x6652, o23x6063, o23x6119,
    o23x6786, o23x6557, o23x7112, o23x6311,
   o23x6077])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0065 : Tree := (.leaf
    [o23x6165,o23x6748,o23x6358,o23x6063,o23x6230,o23x6557,o23x6077,o23x6744,o23x6708])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0066 : Tree := (.leaf
    [o23x6358,o23x6652,o23x6063,o23x6786,o23x6667,o23x6311])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0067 : Tree := (.leaf [o23x6165, o23x6748, o23x6358,
    o23x6786, o23x6977, o23x6557, o23x6980, o23x6311,
   o23x6734, o23x6744])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0068 : Tree := (.split [o23x6740, o23x6625, o23x6703,
    o23x6626, o23x6650, o23x6699, o23x6651, o23x6206,
   o23x6742, o23x6729, o23x6095, o23x6100, o23x6719, o23x6640, o23x6079, o23x7107, o23x6222,
   o23x7109] q23x8f4Part0064 q23x8f4Part0065 q23x8f4Part0066 q23x8f4Part0067)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0069 : Tree := (.leaf [o23x6466, o23x6635])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0070 : Tree := (.leaf [o23x6635])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0071 : Tree := (.leaf [o23x6466,o23x6635])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0072 : Tree := (.leaf [o23x6358,o23x6793])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0073 : Tree := (.split [o23x6829, o23x7025, o23x6625,
    o23x6650, o23x6281, o23x6786, o23x6100, o23x6311,
   o23x6832] q23x8f4Part0069 q23x8f4Part0070 q23x8f4Part0071 q23x8f4Part0072)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0074 : Tree := (.leaf [o23x6625,
   o23x6100])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0075 : Tree := (.leaf [o23x6625,o23x6100])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0076 : Tree := (.leaf [o23x6625,o23x6100])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0078 : Tree := (.split [o23x6829, o23x6272, o23x6358,
    o23x6699, o23x6757, o23x6316, o23x6786] q23x8f4Part0074 q23x8f4Part0075 q23x8f4Part0076
    q23x8f4Part0077)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0079 : Tree := (.split [o23x6710, o23x6155, o23x6647,
    o23x6180, o23x6197, o23x6954, o23x6088, o23x6121,
   o23x6932, o23x6441, o23x6981, o23x6775, o23x6312, o23x6654, o23x6114, o23x6760, o23x6630,
   o23x7050, o23x6469, o23x6656, o23x6820, o23x6873, o23x6066, o23x6993, o23x6257, o23x6632,
   o23x6115, o23x6244, o23x6241, o23x6680, o23x6259, o23x7111, o23x6707, o23x6722, o23x7052,
   o23x6830, o23x6736, o23x6129, o23x6966, o23x6936] q23x8f4Part0063 q23x8f4Part0068
    q23x8f4Part0073 q23x8f4Part0078)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0080 : Tree := (.split [o23x6191, o23x6085, o23x6118,
    o23x6648, o23x6649, o23x6086, o23x6154,
    o23x6087, o23x6705, o23x6182, o23x6982, o23x7007, o23x6091, o23x6655, o23x6096, o23x6706,
    o23x6097, o23x6195, o23x6098, o23x6631, o23x6459, o23x6665, o23x6067, o23x7064, o23x6102,
    o23x7003, o23x6637, o23x6150, o23x6448, o23x6813, o23x6076, o23x6869, o23x7008, o23x6193,
    o23x6157, o23x6871, o23x6139, o23x6219, o23x6105, o23x6766] q23x8f4Part0016 q23x8f4Part0037
    q23x8f4Part0058 q23x8f4Part0079)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0081 : Tree := (.leaf [o23x6685, o23x6697, o23x6085,
    o23x6118])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0082 : Tree := (.leaf [o23x6697,o23x6211,o23x6634,o23x6636])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0083 : Tree := (.leaf
    [o23x6085,o23x6118,o23x6627,o23x6121,o23x6742])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0084 : Tree := (.leaf [o23x6211,o23x6742])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0085 : Tree := (.split [o23x6179, o23x6625, o23x6626,
    o23x6090, o23x6123, o23x6063,
   o23x6610, o23x6674, o23x6658, o23x6185, o23x6724, o23x6735, o23x6194, o23x6691, o23x6126,
   o23x6176, o23x6222, o23x6727, o23x6084] q23x8f4Part0081 q23x8f4Part0082 q23x8f4Part0083
    q23x8f4Part0084)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0086 : Tree := (.leaf [o23x6625, o23x6626, o23x6743])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0087 : Tree := (.leaf [o23x6626,o23x6743,o23x6147])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0088 : Tree := (.leaf [o23x6625,o23x6626,o23x6185])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0089 : Tree := (.leaf [o23x6743,o23x6147,o23x7103])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0090 : Tree := (.split [o23x6697, o23x6179, o23x6954,
    o23x6123, o23x6236, o23x6211, o23x6742, o23x6610,
   o23x6226, o23x6658, o23x6144, o23x6761, o23x6724, o23x6735, o23x6194, o23x6176, o23x6727,
   o23x6084] q23x8f4Part0086 q23x8f4Part0087 q23x8f4Part0088 q23x8f4Part0089)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0091 : Tree := (.leaf [o23x6085, o23x6063, o23x6610,
   o23x6775, o23x6674, o23x6102, o23x6936])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0092 : Tree := (.leaf
    [o23x6179,o23x6211,o23x6063,o23x6610,o23x6185,o23x6724,o23x6174,o23x6735,o23x6727])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0093 : Tree := (.leaf
    [o23x6085,o23x6777,o23x6063,o23x6775,o23x6878,o23x6102,o23x6980,o23x6936])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0094 : Tree := (.leaf
    [o23x6777,o23x6211,o23x6063,o23x6980,o23x6724,o23x6727,o23x6936])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0095 : Tree := (.split [o23x6625, o23x6118, o23x6647,
    o23x6197, o23x6954, o23x6090, o23x6121, o23x6236,
   o23x6742, o23x6469, o23x6241, o23x7107, o23x6222] q23x8f4Part0091 q23x8f4Part0092
    q23x8f4Part0093 q23x8f4Part0094)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0096 : Tree := (.leaf [o23x6626, o23x6121, o23x6610,
    o23x6630, o23x6658, o23x6144, o23x6735, o23x6222])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0097 : Tree := (.leaf
    [o23x6610,o23x6658,o23x6144,o23x6281,o23x6735,o23x6147,o23x6222,o23x6772,o23x6084])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0098 : Tree := (.leaf [o23x6118,o23x6777,o23x6121,o23x6775])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0099 : Tree := (.leaf
    [o23x6358,o23x6777,o23x6121,o23x6316,o23x6281,o23x6977,o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0100 : Tree := (.split [o23x6179, o23x6954, o23x6240,
    o23x6090, o23x6236, o23x6211, o23x6742, o23x6226,
   o23x6069, o23x6241, o23x7113, o23x6724, o23x6194, o23x6176, o23x6727, o23x7103] q23x8f4Part0096
    q23x8f4Part0097 q23x8f4Part0098 q23x8f4Part0099)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0101 : Tree := (.split [o23x6191, o23x6165, o23x6648,
   o23x6649, o23x6086, o23x6143, o23x6686, o23x6651, o23x6693, o23x6062, o23x6182, o23x6629,
   o23x6183, o23x6982, o23x6729, o23x6654, o23x6091, o23x6114, o23x6768, o23x6712, o23x6167,
   o23x6095, o23x6706, o23x6656, o23x6195, o23x6119, o23x6098, o23x6714, o23x6718, o23x6719,
   o23x6230, o23x7003, o23x6150, o23x6557, o23x6770, o23x6762, o23x6187, o23x7008, o23x6157,
   o23x6188, o23x6734, o23x6078, o23x6529, o23x6736, o23x6129, o23x6708, o23x6178, o23x6158,
   o23x6565, o23x6738] q23x8f4Part0085 q23x8f4Part0090 q23x8f4Part0095 q23x8f4Part0100)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0102 : Tree := (.leaf [o23x6649, o23x6658, o23x6735])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0103 : Tree := (.leaf
    [o23x6627,o23x6775,o23x6774,o23x6658,o23x6735,o23x6126])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0104 : Tree := (.leaf
    [o23x6649,o23x6195,o23x6658,o23x6735,o23x7103])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0105 : Tree := (.leaf
    [o23x6775,o23x7006,o23x7042,o23x6195,o23x6281,o23x6773,o23x7103])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0106 : Tree := (.split [o23x6697, o23x6648,
   o23x6651, o23x6090, o23x6123, o23x6610, o23x6982, o23x6144, o23x6156, o23x6770, o23x6762,
   o23x6772, o23x6084] q23x8f4Part0102 q23x8f4Part0103 q23x8f4Part0104 q23x8f4Part0105)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0107 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0108 : Tree := (.leaf [o23x6697, o23x6965, o23x6090,
    o23x6610, o23x6735, o23x6084])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0109 : Tree := (.leaf
    [o23x6697,o23x6651,o23x6773,o23x7003,o23x6084])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0110 : Tree := (.leaf
    [o23x6965,o23x6358,o23x6777,o23x6316,o23x7003,o23x6770,o23x7008])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0111 : Tree := (.leaf [o23x6209,o23x6965,o23x6358,o23x6342])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0112 : Tree := (.split [o23x6648, o23x6123, o23x6775,
    o23x6982, o23x6091, o23x7006, o23x6878, o23x7042,
   o23x6195, o23x6144, o23x6281, o23x6632, o23x6244, o23x6762, o23x6187, o23x6462, o23x7103,
   o23x6772] q23x8f4Part0108 q23x8f4Part0109 q23x8f4Part0110 q23x8f4Part0111)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0113 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0114 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0115 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0116 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0117 : Tree := (.split [o23x6829, o23x6844, o23x6629,
    o23x6775, o23x7049, o23x7006, o23x6243, o23x6808,
   o23x6281, o23x6244, o23x6462, o23x6691, o23x6772, o23x6342] q23x8f4Part0113 q23x8f4Part0114
    q23x8f4Part0115 q23x8f4Part0116)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0118 : Tree := (.split [o23x6165, o23x6179, o23x6647,
    o23x6197, o23x6143, o23x6686, o23x6954, o23x6979,
   o23x6181, o23x6240, o23x6693, o23x6062, o23x6236, o23x6211, o23x6742, o23x6704, o23x6749,
   o23x6183, o23x6759, o23x6729, o23x6654, o23x6743, o23x6114, o23x6094, o23x6212, o23x6226,
   o23x6141, o23x6119, o23x6769, o23x6361, o23x6068, o23x6718, o23x6069, o23x6719, o23x6241,
   o23x6763, o23x6980, o23x6764, o23x6188, o23x6734, o23x6529, o23x6176, o23x6736, o23x6725,
   o23x6726, o23x6129, o23x6147, o23x6727, o23x6223, o23x6978] q23x8f4Part0106 q23x8f4Part0107
    q23x8f4Part0112 q23x8f4Part0117)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0119 : Tree := (.leaf [o23x6625, o23x6085,
   o23x6693, o23x6932, o23x6714, o23x6102, o23x6230, o23x7107, o23x6708])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0120 : Tree := (.leaf
    [o23x6693,o23x6211,o23x6316,o23x6658,o23x6714,o23x6977,o23x6230,o23x7107])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0121 : Tree := (.leaf [o23x6625, o23x6085, o23x6932,
    o23x6316, o23x6100, o23x6977, o23x6066, o23x6102,
   o23x6311, o23x7107])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0122 : Tree := (.leaf
    [o23x6693,o23x6932,o23x6211,o23x6316,o23x6977,o23x6147])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0123 : Tree := (.split [o23x6165, o23x6118, o23x6086,
   o23x6143, o23x6686, o23x6088, o23x6062, o23x6182, o23x6236, o23x6729, o23x6095, o23x6718,
   o23x6557, o23x6762, o23x7113, o23x6734, o23x6078, o23x6178] q23x8f4Part0119 q23x8f4Part0120
    q23x8f4Part0121 q23x8f4Part0122)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0124 : Tree := (.leaf [o23x6118,
   o23x6088, o23x6714, o23x6762, o23x6078, o23x7107, o23x6727])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0125 : Tree := (.leaf [o23x6179, o23x6979, o23x6240,
    o23x6123, o23x6770, o23x6449, o23x6762, o23x6724,
   o23x6194, o23x6727])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0126 : Tree := (.leaf [o23x6118,o23x6088,o23x6449,o23x6078])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0127 : Tree := (.leaf
    [o23x6209,o23x6979,o23x6266,o23x6727,o23x6342])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0128 : Tree := (.split [o23x6165, o23x6086, o23x6143,
    o23x6686, o23x6693, o23x6062, o23x6182, o23x6236,
   o23x6211, o23x6729, o23x6316, o23x6226, o23x6977, o23x6718, o23x6069, o23x6719, o23x6557,
   o23x7113, o23x6734, o23x6529, o23x6203, o23x6147, o23x6223, o23x6978] q23x8f4Part0124
    q23x8f4Part0125 q23x8f4Part0126 q23x8f4Part0127)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0129 : Tree := (.leaf [o23x6165,
   o23x6734])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0130 : Tree := (.leaf [o23x6165,o23x6734])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0132 : Tree := (.leaf [o23x6165,o23x6734])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0133 : Tree := (.split [o23x6829, o23x6272, o23x6087,
    o23x6182, o23x6932, o23x6316, o23x6786] q23x8f4Part0129 q23x8f4Part0130 q23x8f4Part0131
    q23x8f4Part0132)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0134 : Tree := (.leaf [o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0135 : Tree := (.leaf [o23x6979,o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0136 : Tree := (.leaf [o23x6932,o23x6562])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0137 : Tree := (.leaf [o23x6979,o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0138 : Tree := (.split [o23x6209, o23x6272, o23x6165,
    o23x6236, o23x6316, o23x6820, o23x6977, o23x6472,
   o23x6734] q23x8f4Part0134 q23x8f4Part0135 q23x8f4Part0136 q23x8f4Part0137)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0139 : Tree := (.split [o23x6191, o23x6647, o23x6197,
    o23x6648, o23x6649, o23x6954, o23x6358, o23x6777,
   o23x6121, o23x6742, o23x6183, o23x6775, o23x6982, o23x6654, o23x6091, o23x6878, o23x6114,
   o23x6167, o23x6469, o23x6212, o23x6195, o23x6281, o23x6471, o23x6632, o23x6244, o23x6241,
   o23x6680, o23x6448, o23x6187, o23x6722, o23x7008, o23x6980, o23x6902, o23x6462, o23x6830,
   o23x6571, o23x6129, o23x7103, o23x6936, o23x6738] q23x8f4Part0123 q23x8f4Part0128
    q23x8f4Part0133 q23x8f4Part0138)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0140 : Tree := (.leaf [o23x6316, o23x6724, o23x6194,
    o23x6772])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0141 : Tree := (.leaf
    [o23x6743,o23x6808,o23x6141,o23x6176,o23x6266,o23x6772])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0142 : Tree := (.leaf
    [o23x6316,o23x6902,o23x6194,o23x6266,o23x6571,o23x6541])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0143 : Tree := (.leaf
    [o23x6316,o23x6141,o23x6902,o23x6266,o23x6772])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0144 : Tree := (.split [o23x6648, o23x6649, o23x6143,
    o23x6686, o23x6181, o23x6183, o23x6759, o23x6982,
   o23x6654, o23x6091, o23x6114, o23x6195, o23x6632, o23x6719, o23x7008, o23x6764, o23x6734,
   o23x6129, o23x6727] q23x8f4Part0140 q23x8f4Part0141 q23x8f4Part0142 q23x8f4Part0143)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0145 : Tree := (.leaf [o23x6648, o23x6143, o23x6749,
    o23x6982, o23x6743, o23x6632,
   o23x6129])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0146 : Tree := (.leaf [o23x6143,o23x6743,o23x6068,o23x6725])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0147 : Tree := (.leaf [o23x6648,o23x6632,o23x6725,o23x6129])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0148 : Tree := (.leaf [o23x6439,o23x6725])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0149 : Tree := (.split [o23x6844, o23x6686, o23x6181,
    o23x6125, o23x6183, o23x6759, o23x6654, o23x7049,
   o23x6114, o23x6195, o23x6808, o23x6559, o23x6141, o23x6885, o23x6734, o23x6266, o23x6726,
   o23x6727, o23x6772] q23x8f4Part0145 q23x8f4Part0146 q23x8f4Part0147 q23x8f4Part0148)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0150 : Tree := (.leaf [o23x6686,
   o23x6759, o23x6091, o23x7049, o23x6114, o23x6734, o23x6571, o23x6727])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0151 : Tree := (.leaf
    [o23x6686,o23x6759,o23x6091,o23x7049,o23x6852,o23x6734,o23x7075,o23x6727])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0152 : Tree := (.leaf [o23x6091,o23x6852,o23x6734,o23x6571])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0153 : Tree := (.leaf
    [o23x6882,o23x7049,o23x6852,o23x7101,o23x7075])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0154 : Tree := (.split [o23x6648, o23x6649, o23x6445,
    o23x6982, o23x6654, o23x6914, o23x6195, o23x6316,
   o23x6885, o23x6632, o23x7058, o23x7008, o23x6266, o23x6129, o23x6541] q23x8f4Part0150
    q23x8f4Part0151 q23x8f4Part0152 q23x8f4Part0153)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0155 : Tree := (.leaf [o23x6648, o23x6686, o23x6654,
    o23x6114,
   o23x6195, o23x6632, o23x6734, o23x6129, o23x6727])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0156 : Tree := (.leaf
    [o23x6357,o23x6844,o23x6181,o23x6125,o23x6439,o23x6114,o23x6141])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0157 : Tree := (.leaf
    [o23x6648,o23x6649,o23x6445,o23x6882,o23x6952,o23x6129])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0158 : Tree := (.leaf
    [o23x6357,o23x6844,o23x6181,o23x6445,o23x6882,o23x6886,o23x7068,o23x7065])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0159 : Tree := (.split [o23x6759, o23x7049, o23x6914,
    o23x6461, o23x6808, o23x6559, o23x6885, o23x6852,
   o23x7058, o23x6902, o23x7075, o23x6266] q23x8f4Part0155 q23x8f4Part0156 q23x8f4Part0157
    q23x8f4Part0158)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0160 : Tree := (.split [o23x6209, o23x6965, o23x6165,
    o23x6647, o23x6197, o23x6954, o23x6979, o23x6358,
   o23x6062, o23x6236, o23x6211, o23x6742, o23x6704, o23x6775, o23x7006, o23x6878, o23x7042,
   o23x6884, o23x6212, o23x6226, o23x6214, o23x6524, o23x6281, o23x6977, o23x6244, o23x6718,
   o23x6069, o23x6980, o23x6462, o23x6529, o23x6147, o23x7103, o23x6223, o23x6978, o23x6342]
    q23x8f4Part0144 q23x8f4Part0149 q23x8f4Part0154 q23x8f4Part0159)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0161 : Tree := (.split [o23x6740, o23x6748, o23x6710,
    o23x6155, o23x6703, o23x6180, o23x6699, o23x6154,
   o23x6757, o23x6705, o23x6184, o23x7007, o23x6235, o23x6760, o23x7050, o23x6096, o23x6696,
   o23x6730, o23x6873, o23x6746, o23x6731, o23x6711, o23x6715, o23x6459, o23x6115, o23x7044,
   o23x6128, o23x6723, o23x6172, o23x6871, o23x6237, o23x6744, o23x7004, o23x6460, o23x6737,
   o23x6082, o23x6966, o23x6107, o23x6224, o23x6728] q23x8f4Part0101 q23x8f4Part0118
    q23x8f4Part0139 q23x8f4Part0160)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0162 : Tree := (.leaf [o23x6246, o23x6810, o23x6481])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0163 : Tree := (.leaf [o23x6155,o23x6680])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0164 : Tree := (.leaf [o23x6246,o23x6486,o23x6810,o23x6481])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0165 : Tree := (.leaf [o23x6155,o23x7117,o23x7013,o23x6680])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0166 : Tree := (.split [o23x6821, o23x6275, o23x6091,
    o23x6655, o23x6467, o23x6992, o23x6662, o23x7043,
   o23x7011, o23x6482, o23x6635] q23x8f4Part0162 q23x8f4Part0163 q23x8f4Part0164
    q23x8f4Part0165)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0167 : Tree := (.leaf [o23x6180, o23x6467, o23x6067,
    o23x7043, o23x7011, o23x6482, o23x6635, o23x7111])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0168 : Tree := (.leaf [o23x6829,o23x6180,o23x6635,o23x6832])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0169 : Tree := (.leaf [o23x6819, o23x6467, o23x7117,
    o23x7043, o23x7011, o23x6482, o23x6635, o23x7013,
   o23x6832, o23x7118])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0170 : Tree := (.leaf [o23x6829,o23x6832,o23x7118])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0171 : Tree := (.split [o23x6155, o23x6649, o23x6651,
    o23x6091, o23x6655, o23x6662, o23x6680, o23x6076] q23x8f4Part0167 q23x8f4Part0168
    q23x8f4Part0169 q23x8f4Part0170)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0172 : Tree := (.leaf [o23x6821,
   o23x6486])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0173 : Tree := (.leaf [o23x6155,o23x6651,o23x6635])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0174 : Tree := (.leaf
    [o23x6155,o23x6416,o23x6821,o23x6908,o23x6635])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0175 : Tree := (.leaf [o23x6155,o23x6809,o23x6908,o23x6832])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0176 : Tree := (.split [o23x6817, o23x6275, o23x6819,
    o23x6091, o23x6252, o23x6655, o23x6467, o23x6662,
   o23x6810, o23x6347, o23x7043, o23x7011, o23x6482, o23x6481, o23x7118] q23x8f4Part0172
    q23x8f4Part0173 q23x8f4Part0174 q23x8f4Part0175)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0177 : Tree := (.leaf [o23x6819, o23x6091, o23x6252,
    o23x6655, o23x6662, o23x7011])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0178 : Tree := (.leaf [o23x6829,o23x6662])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0179 : Tree := (.leaf
    [o23x6777,o23x6819,o23x6252,o23x6809,o23x6662,o23x6908,o23x7011,o23x6907])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0180 : Tree := (.leaf [o23x6829,o23x6358,o23x6819,o23x6809])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0181 : Tree := (.split [o23x6155, o23x6649, o23x6808,
    o23x6347, o23x6482, o23x7013, o23x6680, o23x6832,
   o23x7118] q23x8f4Part0177 q23x8f4Part0178 q23x8f4Part0179 q23x8f4Part0180)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0182 : Tree := (.split [o23x6625,
   o23x6647, o23x6247, o23x6648, o23x6086, o23x6650, o23x6087, o23x6274, o23x6088, o23x6800,
   o23x6466, o23x6398, o23x6981, o23x6417, o23x7006, o23x6805, o23x7010, o23x6097, o23x6195,
   o23x6820, o23x6661, o23x6066, o23x6993, o23x6102, o23x6473, o23x6448, o23x6495, o23x6515,
   o23x6261, o23x6474, o23x6815, o23x6315, o23x6193, o23x6356, o23x6701, o23x6263, o23x6830]
    q23x8f4Part0166 q23x8f4Part0171 q23x8f4Part0176 q23x8f4Part0181)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0184 : Tree := (.leaf [o23x6358,o23x6100])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0185 : Tree := (.leaf [o23x6358])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0186 : Tree := (.leaf [o23x6358])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0187 : Tree := (.split [o23x6625, o23x6655, o23x6878,
    o23x6097,
   o23x7064, o23x6102, o23x6793] q23x8f4Part0183 q23x8f4Part0184 q23x8f4Part0185
    q23x8f4Part0186)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0188 : Tree := (.leaf [o23x6625,o23x6097])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0190 : Tree := (.leaf [o23x6097])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0192 : Tree := (.split
    [o23x6180,o23x6648,o23x6358,o23x6699,o23x6878,o23x6102] q23x8f4Part0188 q23x8f4Part0189
    q23x8f4Part0190 q23x8f4Part0191)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0193 : Tree := (.leaf [o23x6625, o23x6631,
   o23x7064, o23x6701])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0194 : Tree := (.leaf [o23x6625,o23x6878,o23x7064,o23x6701])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0195 : Tree := (.leaf [o23x6625,o23x6701])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0196 : Tree := (.leaf [o23x6831,o23x6784,o23x6878])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0197 : Tree := (.split [o23x6648, o23x6358, o23x6805,
    o23x6097, o23x6102, o23x6793] q23x8f4Part0193 q23x8f4Part0194 q23x8f4Part0195
    q23x8f4Part0196)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0198 : Tree := (.leaf [o23x6097,o23x6793])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0199 : Tree := (.leaf [o23x6550])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0200 : Tree := (.leaf [o23x6805,o23x6097,o23x6793,o23x6877])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0201 : Tree := (.leaf [o23x6550,o23x6238])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0202 : Tree := (.split
    [o23x6358,o23x6699,o23x6878,o23x6949,o23x6874,o23x6175] q23x8f4Part0198 q23x8f4Part0199
    q23x8f4Part0200 q23x8f4Part0201)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0203 : Tree := (.split [o23x6829, o23x6647, o23x6649,
    o23x6954, o23x6182, o23x6091, o23x6760, o23x7119,
   o23x6195, o23x6316, o23x6820, o23x6993, o23x6471, o23x7120, o23x6193, o23x7052, o23x6902,
   o23x6832, o23x7118, o23x6830, o23x6771] q23x8f4Part0187 q23x8f4Part0192 q23x8f4Part0197
    q23x8f4Part0202)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0204 : Tree := (.leaf [o23x6647, o23x6821, o23x6091])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0205 : Tree := (.leaf [o23x6647,o23x6091,o23x6907])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0206 : Tree := (.leaf [o23x6245,o23x6821,o23x6784])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0207 : Tree := (.leaf
    [o23x6245,o23x6784,o23x6806,o23x6907,o23x6832])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0208 : Tree := (.split [o23x6625,
   o23x6650, o23x6088, o23x6250, o23x6819, o23x6466, o23x6981, o23x6655, o23x6820, o23x6809,
   o23x6662, o23x7011, o23x6515, o23x6474, o23x6481] q23x8f4Part0204 q23x8f4Part0205
    q23x8f4Part0206 q23x8f4Part0207)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0210 : Tree := (.leaf [o23x6358])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0211 : Tree := (.leaf [o23x6831])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0212 : Tree := (.leaf [o23x6358])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0213 : Tree := (.split
    [o23x6829,o23x6625,o23x6650,o23x6819,o23x6809,o23x6771] q23x8f4Part0209 q23x8f4Part0210
    q23x8f4Part0211 q23x8f4Part0212)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0214 : Tree := (.leaf [o23x6816,
   o23x6466])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0215 : Tree := (.leaf [o23x6818,o23x6981])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0216 : Tree := (.leaf [o23x6816,o23x6818])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0217 : Tree := (.leaf [o23x6818,o23x6582])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0218 : Tree := (.split [o23x6245, o23x6625, o23x6650,
    o23x6799, o23x6250, o23x6801, o23x6819, o23x6784,
   o23x6655, o23x6806, o23x6820, o23x6809, o23x7031, o23x6474, o23x6999] q23x8f4Part0214
    q23x8f4Part0215 q23x8f4Part0216 q23x8f4Part0217)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0219 : Tree := (.leaf [o23x6650])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0220 : Tree := (.leaf [o23x6819])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0221 : Tree := (.leaf [o23x6650])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0222 : Tree := (.leaf [o23x6277])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0223 : Tree := (.split [o23x6829, o23x6358, o23x6831,
    o23x6802, o23x6784, o23x6289, o23x6806, o23x6809,
   o23x6832, o23x6771] q23x8f4Part0219 q23x8f4Part0220 q23x8f4Part0221 q23x8f4Part0222)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0224 : Tree := (.split [o23x6155, o23x6247, o23x6648,
    o23x6649, o23x6086, o23x6087, o23x6777, o23x6274,
   o23x6800, o23x6398, o23x6417, o23x6251, o23x6252, o23x6371, o23x6805, o23x6807, o23x7010,
   o23x6097, o23x6195, o23x6808, o23x6908, o23x6066, o23x6347, o23x6993, o23x6988, o23x7045,
   o23x6482, o23x6102, o23x7013, o23x6473, o23x6875, o23x6495, o23x7106, o23x6815, o23x6315,
   o23x6193, o23x6701, o23x6263, o23x6451, o23x6265, o23x6793, o23x6830] q23x8f4Part0208
    q23x8f4Part0213 q23x8f4Part0218 q23x8f4Part0223)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0225 : Tree := (.leaf [o23x6650, o23x6809, o23x6701])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0226 : Tree := (.leaf [o23x6878,o23x6877])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0227 : Tree := (.leaf [o23x6819,o23x6809,o23x6877])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0228 : Tree := (.leaf [o23x6878,o23x6277,o23x6877])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0229 : Tree := (.split [o23x6648, o23x6784, o23x6760,
    o23x6805, o23x7119, o23x6097, o23x6156,
   o23x6993, o23x6902, o23x6830] q23x8f4Part0225 q23x8f4Part0226 q23x8f4Part0227
    q23x8f4Part0228)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0230 : Tree := (.leaf [o23x6648, o23x6760,
   o23x6805, o23x6097, o23x6156])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0231 : Tree := (.leaf
    [o23x6091,o23x6760,o23x7120,o23x6277,o23x6550,o23x6238])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0232 : Tree := (.leaf
    [o23x6648,o23x6248,o23x6784,o23x6805,o23x6277,o23x6263])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0233 : Tree := (.leaf
    [o23x6248,o23x6277,o23x6550,o23x6263,o23x6238])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0234 : Tree := (.split [o23x6878, o23x7119, o23x6993,
    o23x6902, o23x6877, o23x6830] q23x8f4Part0230 q23x8f4Part0231 q23x8f4Part0232
    q23x8f4Part0233)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0235 : Tree := (.leaf [o23x6289, o23x6806])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0236 : Tree := (.leaf [o23x6878])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0237 : Tree := (.leaf [o23x6289,o23x6806])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0238 : Tree := (.leaf [o23x6289,o23x6806])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0239 : Tree := (.split [o23x6648, o23x6248, o23x6776,
    o23x6833, o23x6784, o23x6805, o23x6809, o23x6277,
   o23x6263, o23x6451, o23x6877] q23x8f4Part0235 q23x8f4Part0236 q23x8f4Part0237
    q23x8f4Part0238)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0240 : Tree := (.leaf [o23x6805])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0241 : Tree := (.leaf [o23x6562])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0242 : Tree := (.leaf [o23x6805,o23x6256])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0243 : Tree := (.leaf [o23x6295,o23x6562])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0244 : Tree := (.split [o23x6248, o23x6776, o23x6397,
    o23x6833, o23x6784, o23x6878, o23x6277, o23x6263,
   o23x6902, o23x6238, o23x6877, o23x6830] q23x8f4Part0240 q23x8f4Part0241 q23x8f4Part0242
    q23x8f4Part0243)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0245 : Tree := (.split [o23x6829, o23x6246, o23x6247,
    o23x6649, o23x6358, o23x6249, o23x6087, o23x6831,
   o23x6252, o23x6195, o23x6316, o23x6523, o23x6908, o23x6949, o23x6874, o23x6832, o23x6793,
   o23x6771] q23x8f4Part0229 q23x8f4Part0234 q23x8f4Part0239 q23x8f4Part0244)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0246 : Tree := (.split [o23x6272, o23x6191, o23x6280,
    o23x6154, o23x6694, o23x6827, o23x6121, o23x6932,
   o23x6312, o23x6783, o23x7114, o23x6574, o23x6768, o23x7042, o23x6706, o23x6469, o23x6658,
   o23x6281, o23x6986, o23x6786, o23x6977, o23x6257, o23x6974, o23x6995, o23x6444, o23x6244,
   o23x7068, o23x6472, o23x6667, o23x6259, o23x6811, o23x6387, o23x7115, o23x6958, o23x6499,
   o23x6187, o23x6813, o23x6317, o23x7116, o23x6450, o23x6311, o23x6279] q23x8f4Part0182
    q23x8f4Part0203 q23x8f4Part0224 q23x8f4Part0245)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0247 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0248 : Tree := (.leaf [o23x6165,o23x6730])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0249 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0250 : Tree := (.leaf [o23x6730])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0251 : Tree := (.split [o23x6180, o23x6648, o23x6182,
    o23x6932, o23x6312, o23x6744] q23x8f4Part0247 q23x8f4Part0248 q23x8f4Part0249
    q23x8f4Part0250)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0252 : Tree := (.leaf [o23x6932,
   o23x6734])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0253 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0254 : Tree := (.leaf [o23x6932])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0255 : Tree := (.leaf [o23x6932])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0256 : Tree := (.split [o23x6165, o23x6312, o23x6235,
    o23x6730, o23x6562, o23x6744, o23x7004] q23x8f4Part0252 q23x8f4Part0253 q23x8f4Part0254
    q23x8f4Part0255)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0257 : Tree := (.leaf [o23x6949])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0258 : Tree := (.leaf [o23x6730,o23x6562])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0259 : Tree := (.leaf [o23x6949,o23x6874])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0260 : Tree := (.leaf [o23x6461,o23x6730,o23x6562,o23x6277])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0261 : Tree := (.split
    [o23x6362,o23x6932,o23x6312,o23x7120,o23x6550,o23x6238] q23x8f4Part0257 q23x8f4Part0258
    q23x8f4Part0259 q23x8f4Part0260)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0262 : Tree := (.leaf [o23x6165, o23x6312,
   o23x6217, o23x7004])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0263 : Tree := (.leaf [o23x6165,o23x6217,o23x6172,o23x7004])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0264 : Tree := (.leaf [o23x6362,o23x6312,o23x6295])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0265 : Tree := (.leaf [o23x6165,o23x6217])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0266 : Tree := (.split [o23x6180, o23x6932, o23x6461,
    o23x6730, o23x6562, o23x6744] q23x8f4Part0262 q23x8f4Part0263 q23x8f4Part0264
    q23x8f4Part0265)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0267 : Tree := (.split [o23x6272,
   o23x6155, o23x6197, o23x6699, o23x6121, o23x6091, o23x6760, o23x7124, o23x6281, o23x6873,
   o23x6786, o23x6715, o23x6257, o23x6471, o23x6519, o23x6244, o23x6561, o23x6472, o23x7052,
   o23x6462, o23x6175] q23x8f4Part0251 q23x8f4Part0256 q23x8f4Part0261 q23x8f4Part0266)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0268 : Tree := (.leaf [o23x6272, o23x6648, o23x6472,
    o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0269 : Tree := (.leaf
    [o23x6648,o23x7049,o23x7101,o23x6723,o23x7065,o23x7075,o23x6529,o23x6571])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0270 : Tree := (.leaf [o23x6272,o23x7120,o23x6472])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0271 : Tree := (.leaf [o23x6425, o23x7049, o23x6561,
    o23x6472, o23x7101, o23x6452, o23x6227, o23x7065,
   o23x7075, o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0272 : Tree := (.split [o23x6155, o23x6649, o23x6062,
    o23x6235, o23x6760, o23x6226,
   o23x6069, o23x6129] q23x8f4Part0268 q23x8f4Part0269 q23x8f4Part0270 q23x8f4Part0271)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0273 : Tree := (.leaf [o23x6649, o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0274 : Tree := (.leaf [o23x6844,o23x6360,o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0275 : Tree := (.leaf [o23x6649,o23x6886,o23x6452,o23x6227])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0276 : Tree := (.leaf [o23x6844,o23x6360,o23x6848,o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0277 : Tree := (.split [o23x6357, o23x6911, o23x7049,
    o23x6235, o23x6760, o23x6226, o23x6559, o23x7101,
   o23x7065, o23x7075, o23x6529] q23x8f4Part0273 q23x8f4Part0274 q23x8f4Part0275
    q23x8f4Part0276)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0278 : Tree := (.leaf [o23x6272, o23x6226])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0279 : Tree := (.leaf
    [o23x6425,o23x6235,o23x6823,o23x6760,o23x6226,o23x7075])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0280 : Tree := (.leaf [o23x6272,o23x6425,o23x6932,o23x6446])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0281 : Tree := (.leaf
    [o23x6425,o23x6441,o23x6823,o23x6446,o23x6226,o23x6294,o23x7075,o23x6422])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0282 : Tree := (.split [o23x6155, o23x6649, o23x6254,
    o23x6561, o23x6472, o23x6893, o23x6227, o23x7065,
   o23x6129] q23x8f4Part0278 q23x8f4Part0279 q23x8f4Part0280 q23x8f4Part0281)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0283 : Tree := (.leaf [o23x6649,
   o23x6062, o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0284 : Tree := (.leaf [o23x6357,o23x6848])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0285 : Tree := (.leaf [o23x6649,o23x6446,o23x6472,o23x6294])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0286 : Tree := (.leaf
    [o23x6357,o23x6741,o23x6649,o23x6294,o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0287 : Tree := (.split [o23x6390, o23x6425, o23x6911,
    o23x7049, o23x6235, o23x6823, o23x6760, o23x6360,
   o23x6226, o23x6886, o23x6561, o23x7101, o23x6893, o23x7065, o23x7075] q23x8f4Part0283
    q23x8f4Part0284 q23x8f4Part0285 q23x8f4Part0286)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0288 : Tree := (.split [o23x6165, o23x6703, o23x6180,
    o23x6846, o23x6197, o23x6979, o23x6757, o23x6236,
   o23x6445, o23x6742, o23x6882, o23x6484, o23x6914, o23x6461, o23x6884, o23x6212, o23x6214,
   o23x6281, o23x6730, o23x6215, o23x6873, o23x6885, o23x6217, o23x6715, o23x6852, o23x6974,
   o23x6975, o23x6244, o23x6980, o23x6462, o23x6744, o23x6952, o23x6753, o23x6971, o23x6966,
   o23x6976, o23x7053] q23x8f4Part0272 q23x8f4Part0277 q23x8f4Part0282 q23x8f4Part0287)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0289 : Tree := (.leaf [o23x6091, o23x6760, o23x6949,
    o23x6874, o23x6877, o23x6175])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0290 : Tree := (.leaf
    [o23x6180,o23x6091,o23x6461,o23x6730,o23x6684])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0291 : Tree := (.leaf
    [o23x6833,o23x6885,o23x6949,o23x6874,o23x6877])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0292 : Tree := (.leaf
    [o23x6180,o23x6833,o23x6295,o23x6461,o23x6885,o23x6877])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0293 : Tree := (.split [o23x6312, o23x7124, o23x6257,
    o23x6244, o23x6277, o23x6462] q23x8f4Part0289 q23x8f4Part0290 q23x8f4Part0291
    q23x8f4Part0292)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0294 : Tree := (.leaf [o23x6312, o23x6277])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0295 : Tree := (.leaf [o23x6236,o23x6446,o23x6217])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0296 : Tree := (.leaf [o23x6312,o23x6277,o23x6877])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0297 : Tree := (.leaf [o23x6425,o23x6446,o23x6277])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0298 : Tree := (.split [o23x6180, o23x6091, o23x6295,
    o23x7124, o23x6461, o23x6730, o23x6257, o23x6244,
   o23x6684, o23x6462] q23x8f4Part0294 q23x8f4Part0295 q23x8f4Part0296 q23x8f4Part0297)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0299 : Tree := (.leaf [o23x6793])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0300 : Tree := (.leaf [o23x6461])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0301 : Tree := (.leaf [o23x6784,o23x6793])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0302 : Tree := (.leaf [o23x6461,o23x6961])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0303 : Tree := (.split [o23x6248, o23x6776, o23x6397,
    o23x6833, o23x6312, o23x6295, o23x6885, o23x6257,
   o23x6244, o23x6277, o23x6874, o23x6877] q23x8f4Part0299 q23x8f4Part0300 q23x8f4Part0301
    q23x8f4Part0302)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0304 : Tree := (.leaf [o23x6312])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0305 : Tree := (.leaf [o23x6304,o23x6847])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0306 : Tree := (.leaf [o23x6304,o23x6847])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0307 : Tree := (.leaf [o23x6343,o23x6304])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0308 : Tree := (.split [o23x6180, o23x6248, o23x6397,
    o23x6833, o23x6295, o23x6461, o23x6446, o23x6885,
   o23x6900, o23x6277, o23x6877] q23x8f4Part0304 q23x8f4Part0305 q23x8f4Part0306
    q23x8f4Part0307)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0309 : Tree := (.split [o23x6272, o23x6155, o23x6846,
    o23x6844, o23x6362, o23x6757, o23x6827, o23x6932,
   o23x6823, o23x6986, o23x6873, o23x6786, o23x6519, o23x6562, o23x6472, o23x6550, o23x6294,
   o23x6238] q23x8f4Part0293 q23x8f4Part0298 q23x8f4Part0303 q23x8f4Part0308)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0310 : Tree := (.leaf [o23x6362])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0311 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0312 : Tree := (.leaf [o23x6362])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0313 : Tree := (.leaf [o23x6362])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0314 : Tree := (.split [o23x6272,
   o23x6165, o23x6425, o23x6236, o23x6446, o23x6519] q23x8f4Part0310 q23x8f4Part0311
    q23x8f4Part0312 q23x8f4Part0313)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0315 : Tree := (.leaf [o23x6197,
   o23x6760, o23x6422])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0316 : Tree := (.leaf [o23x6357,o23x6197,o23x6760])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0317 : Tree := (.leaf
    [o23x6816,o23x6295,o23x6304,o23x6472,o23x6422])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0318 : Tree := (.leaf [o23x6816,o23x6357,o23x6295])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0319 : Tree := (.split [o23x6165, o23x6425, o23x6979,
    o23x6236, o23x6742, o23x6909, o23x6235, o23x6212,
   o23x6446, o23x6226, o23x6281, o23x6886, o23x7075, o23x6753, o23x7053] q23x8f4Part0315
    q23x8f4Part0316 q23x8f4Part0317 q23x8f4Part0318)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0320 : Tree := (.leaf [o23x6425])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0321 : Tree := (.leaf [o23x6425])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0322 : Tree := (.leaf [o23x6877])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0323 : Tree := (.leaf [o23x6425])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0324 : Tree := (.split [o23x6272, o23x6296, o23x6362,
    o23x6932, o23x6295, o23x6304, o23x6847, o23x6446,
   o23x6519, o23x6472] q23x8f4Part0320 q23x8f4Part0321 q23x8f4Part0322 q23x8f4Part0323)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0325 : Tree := (.leaf [o23x6979,
   o23x6212])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0326 : Tree := (.leaf [o23x6245,o23x6979])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0327 : Tree := (.leaf [o23x6401,o23x6843])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0328 : Tree := (.leaf [o23x6245,o23x6979])
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0329 : Tree := (.split [o23x6165, o23x6816, o23x6425,
    o23x6307, o23x6343, o23x6236, o23x6909, o23x6235,
   o23x6295, o23x6304, o23x6534, o23x6446, o23x6281, o23x7057, o23x7053] q23x8f4Part0325
    q23x8f4Part0326 q23x8f4Part0327 q23x8f4Part0328)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0330 : Tree := (.split [o23x6155, o23x6703, o23x6180,
    o23x6846, o23x6649, o23x6757, o23x6445, o23x6441,
   o23x6882, o23x6402, o23x6804, o23x6914, o23x6860, o23x6823, o23x6461, o23x6884, o23x6730,
   o23x6215, o23x6873, o23x6254, o23x6885, o23x6217, o23x6715, o23x6900, o23x6974, o23x6975,
   o23x6244, o23x6562, o23x6956, o23x6450, o23x6457, o23x6980, o23x6294, o23x6462, o23x6893,
   o23x6227, o23x6744, o23x7065, o23x6971, o23x6455, o23x6976, o23x6158] q23x8f4Part0314
    q23x8f4Part0319 q23x8f4Part0324 q23x8f4Part0329)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0331 : Tree := (.split [o23x6829, o23x6965, o23x6710,
    o23x6954, o23x6358, o23x6249, o23x6705, o23x6577,
   o23x6775, o23x6184, o23x7121, o23x6253, o23x6878, o23x6574, o23x6458, o23x7042, o23x6316,
   o23x6523, o23x6820, o23x6119, o23x6977, o23x7045, o23x7068, o23x7058, o23x6315, o23x6311,
   o23x6902, o23x6279, o23x6832, o23x6830, o23x6794, o23x6736, o23x6969, o23x6460, o23x6266,
   o23x6147, o23x7122, o23x7102, o23x6579, o23x7103, o23x7123, o23x6978] q23x8f4Part0267
    q23x8f4Part0288 q23x8f4Part0309 q23x8f4Part0330)
/-- Generated certificate helper. -/
noncomputable def q23x8f4Part0332 : Tree := (.split [] q23x8f4Part0080 q23x8f4Part0161
    q23x8f4Part0246 q23x8f4Part0331)

/-- Generated certificate tree. -/
noncomputable def q23x8f4 : Tree := q23x8f4Part0332
theorem okq23x8f4 : (covered 23 dirs23 (4, 0, 4) (0, 0, 1) (1, 1, 0) q23x8f4 |||
  (sunMask% [
      "10000000008z10/12z14/80000004802az14/80204004080482z24/40000010000000008z26/22",
      "008000010040000000401001z33/2000300026z38/2002048080200000101044z11/832z26/200",
      "000000248z11/10105z12/82800008010002z24/1z17/6400014000c8z37/80322480021200081",
      "0104z11/282z21/4z17/4000320000000006400000000cz40/2084000280000000004z50/1z235",
      "/4z111/1z20/11082800002004z13/1z12/50020002z72/808z20/10800000084000808z12/218",
      "0004000002z22/252201z12/4894z13/14z83/28az55/5000000200008z16/1102000000204z13",
      "/1z158/8z17/218a000001204004000000604200000000800065008z242/400100008z162/4z14",
      "/4z34/424z15/1z15/8z29/80040408z16/4000000002000004z34/4z31/420001z49/18z151/4",
      "z21/104z11/442z10/1000001z12/484z34/4z13/1000c200841000000001z30/8000041z40/5z",
      "22/44z11/1z32/41z12/2z22/3z87/822080088z26/504z11/11z35/111z11/14z16/10200001z",
      "35/8z151/4z11/1z40/10a21z23/100000004z316/12z37/8z28/88z19/100000004z24/48z35/",
      "9z29/5848010400000004240012z17/82z37/2000001004z20/8000001z161/2048400000001z2",
      "6/85000000100000001000004z46/840000001z176/4z21/8640000039000006248z358/4z12/4",
      "00080224z16/40000002c000001z14/18006z10/400108058000000bz22/c02z82/10015z10/40",
      "0a8005z30/8z18/b6z25/3z17/80030c02000cz19/340144080004z105/100008z15/200120004",
      "8z34/1z26/185z31/10a00000001z70/4z10/300050000030010000280034z45/2010680000000",
      "0cz15/3z15/4000000002z151/20014000000002z39/80000"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
