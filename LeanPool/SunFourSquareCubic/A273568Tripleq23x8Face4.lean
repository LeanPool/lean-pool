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
noncomputable def q23x8f4_part_0000 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0001 : Tree := (.leaf [o23x6123, o23x6477,
   o23x6469, o23x6119, o23x6634, o23x6170])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0002 : Tree := (.leaf [o23x6155,o23x6119,o23x6170])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0003 : Tree := (.leaf
    [o23x6484,o23x6574,o23x6469,o23x6820,o23x6873,o23x6259,o23x6122])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0004 : Tree := (.leaf
    [o23x6155,o23x6119,o23x6873,o23x6170,o23x6259])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0005 : Tree := (.split [o23x6060, o23x6180, o23x6627,
    o23x6062, o23x6629, o23x7050, o23x6674, o23x6660,
   o23x6636, o23x6488, o23x6639, o23x6684, o23x6222, o23x6682] q23x8f4_part_0001 q23x8f4_part_0002
    q23x8f4_part_0003 q23x8f4_part_0004)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0006 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0007 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0008 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0009 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0010 : Tree := (.split [o23x6272, o23x6246, o23x6090,
    o23x6484, o23x6467, o23x6942, o23x6469, o23x6820,
   o23x6254, o23x6993, o23x6069, o23x6488, o23x6840, o23x6830] q23x8f4_part_0006 q23x8f4_part_0007
    q23x8f4_part_0008 q23x8f4_part_0009)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0011 : Tree := (.leaf [o23x6060, o23x6062, o23x6639,
    o23x6122, o23x6107])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0012 : Tree := (.leaf
    [o23x6060,o23x6280,o23x6629,o23x6674,o23x6170,o23x6639])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0013 : Tree := (.leaf [o23x7025,o23x6280,o23x6932,o23x6840])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0014 : Tree := (.leaf
    [o23x6280,o23x6932,o23x6441,o23x6786,o23x6115,o23x6682,o23x6107])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0015 : Tree := (.split [o23x6180, o23x6627, o23x6312,
    o23x6484, o23x6760, o23x6574, o23x7050, o23x6469,
   o23x6820, o23x6660, o23x6873, o23x6993, o23x6259, o23x6488, o23x6722, o23x6830, o23x6736,
   o23x6222] q23x8f4_part_0011 q23x8f4_part_0012 q23x8f4_part_0013 q23x8f4_part_0014)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0016 : Tree := (.split [o23x6625, o23x6645,
    o23x6626, o23x6647, o23x6197, o23x6650, o23x6651, o23x6273, o23x6088, o23x6089, o23x6652,
    o23x6653, o23x6206, o23x6121, o23x6466, o23x6781, o23x6063, o23x6981, o23x6654, o23x6092,
    o23x6114, o23x6679, o23x6095, o23x6468, o23x6656, o23x6658, o23x6659, o23x6662, o23x6663,
    o23x6100, o23x6664, o23x6066, o23x6633, o23x6635, o23x6473, o23x6989, o23x6667, o23x6680,
    o23x6073, o23x6074, o23x6075, o23x6187, o23x6317, o23x6681, o23x6496, o23x6078, o23x6079,
    o23x6669, o23x6936] q23x8f4_part_0000 q23x8f4_part_0005 q23x8f4_part_0010 q23x8f4_part_0015)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0017 : Tree := (.leaf [o23x6143, o23x6092,
   o23x6667])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0018 : Tree := (.leaf [o23x6165,o23x6143,o23x6092])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0019 : Tree := (.leaf [o23x6092,o23x6667,o23x6259])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0020 : Tree := (.leaf [o23x6165,o23x6143,o23x6675])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0021 : Tree := (.split [o23x6060, o23x6645,
   o23x6650, o23x6627, o23x6088, o23x6652, o23x6674, o23x6660, o23x6119, o23x6662, o23x6065,
   o23x6633, o23x7108, o23x6170, o23x6074, o23x6639, o23x6108] q23x8f4_part_0017 q23x8f4_part_0018
    q23x8f4_part_0019 q23x8f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0022 : Tree := (.leaf [o23x6060, o23x6652, o23x6700,
    o23x6126])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0023 : Tree := (.leaf [o23x6060,o23x6110,o23x6740,o23x6748])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0024 : Tree := (.leaf [o23x6088,o23x6652])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0025 : Tree := (.leaf
    [o23x6740,o23x6748,o23x6954,o23x6088,o23x6123])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0026 : Tree := (.split [o23x6165, o23x6645, o23x6143,
    o23x6627, o23x6693, o23x6629, o23x6610, o23x6674,
   o23x6119, o23x6065, o23x6633, o23x6634, o23x7108, o23x6069, o23x6170, o23x6762, o23x6074,
   o23x6639, o23x6675] q23x8f4_part_0022 q23x8f4_part_0023 q23x8f4_part_0024 q23x8f4_part_0025)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0027 : Tree := (.leaf [o23x6674,
   o23x6820, o23x6660, o23x6119, o23x6170, o23x6667, o23x6488, o23x6762, o23x6639])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0028 : Tree := (.leaf
    [o23x6143,o23x6954,o23x6167,o23x6674,o23x6660,o23x6119,o23x6170,o23x6762])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0029 : Tree := (.leaf
    [o23x6954,o23x6932,o23x6441,o23x6820,o23x6786,o23x6257,o23x6311])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0030 : Tree := (.leaf
    [o23x6740,o23x6954,o23x6441,o23x6167,o23x6469])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0031 : Tree := (.split [o23x6645, o23x6650, o23x6627,
    o23x6088, o23x6652, o23x6629, o23x6662, o23x6065,
   o23x6633, o23x7108, o23x6259, o23x6074, o23x6691, o23x7109, o23x6936] q23x8f4_part_0027
    q23x8f4_part_0028 q23x8f4_part_0029 q23x8f4_part_0030)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0032 : Tree := (.leaf [o23x6645, o23x6693, o23x6652,
   o23x6674, o23x6065, o23x6634, o23x6170, o23x6074, o23x6675])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0033 : Tree := (.leaf
    [o23x6748,o23x6693,o23x6610,o23x6674,o23x6065,o23x6241,o23x6744])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0034 : Tree := (.leaf
    [o23x6693,o23x6652,o23x6441,o23x6065,o23x6066,o23x6241])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0035 : Tree := (.leaf
    [o23x6748,o23x6693,o23x6441,o23x6312,o23x6065,o23x6066,o23x6241,o23x6744])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0036 : Tree := (.split [o23x6165, o23x6740, o23x6647,
    o23x6197, o23x6954, o23x6650, o23x6088, o23x6121,
   o23x6629, o23x6775, o23x6557, o23x6762, o23x6936] q23x8f4_part_0032 q23x8f4_part_0033
    q23x8f4_part_0034 q23x8f4_part_0035)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0037 : Tree := (.split [o23x6625, o23x6710, o23x6155,
    o23x6703, o23x6626, o23x6180, o23x6699, o23x6651,
   o23x6090, o23x6062, o23x6206, o23x6063, o23x6183, o23x6184, o23x6729, o23x6654, o23x6114,
   o23x6760, o23x6630, o23x6064, o23x6458, o23x7050, o23x6095, o23x6656, o23x6696, o23x6658,
   o23x6873, o23x6663, o23x6100, o23x6711, o23x6115, o23x6635, o23x6719, o23x6230, o23x6680,
   o23x6187, o23x6707, o23x6733, o23x7106, o23x6640, o23x6077, o23x6078, o23x6079, o23x6736,
   o23x7107, o23x6737, o23x6222, o23x6682, o23x6107, o23x6708] q23x8f4_part_0021 q23x8f4_part_0026
    q23x8f4_part_0031 q23x8f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0038 : Tree := (.leaf [o23x6626, o23x6092, o23x6075,
    o23x6669])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0039 : Tree := (.leaf
    [o23x6626,o23x6180,o23x6273,o23x6092,o23x7050,o23x6680,o23x6722])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0040 : Tree := (.leaf [o23x6824,o23x6075])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0041 : Tree := (.leaf [o23x6180,o23x6680,o23x6075,o23x6722])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0042 : Tree := (.split [o23x6246, o23x6750, o23x6653,
    o23x6206, o23x6654, o23x6467, o23x6114, o23x6468,
   o23x6656, o23x6659, o23x6992, o23x6873, o23x6254, o23x6100, o23x6073, o23x6488, o23x6074,
   o23x6958, o23x6263] q23x8f4_part_0038 q23x8f4_part_0039 q23x8f4_part_0040 q23x8f4_part_0041)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0043 : Tree := (.leaf [o23x6092, o23x6659, o23x6254,
    o23x6633, o23x6488, o23x6958])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0044 : Tree := (.leaf [o23x6786,o23x6065,o23x7108,o23x6488])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0045 : Tree := (.leaf
    [o23x6659,o23x6786,o23x6257,o23x6488,o23x6958])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0046 : Tree := (.leaf
    [o23x6786,o23x6257,o23x7108,o23x7110,o23x6958,o23x7111])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0047 : Tree := (.split [o23x6155, o23x6626, o23x6180,
    o23x6653, o23x6206, o23x6654, o23x6114, o23x6760,
   o23x7050, o23x6468, o23x6656, o23x6873, o23x6100, o23x6664, o23x6115, o23x6680, o23x6074,
   o23x6722, o23x6078] q23x8f4_part_0043 q23x8f4_part_0044 q23x8f4_part_0045 q23x8f4_part_0046)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0048 : Tree := (.leaf [o23x6246, o23x6821, o23x6750,
    o23x6653,
   o23x6654, o23x6824, o23x6659])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0049 : Tree := (.leaf
    [o23x6180,o23x6206,o23x6654,o23x6114,o23x6873,o23x6100,o23x6680,o23x6074,o23x6722])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0050 : Tree := (.leaf
    [o23x6246,o23x6821,o23x6274,o23x6800,o23x6482,o23x6481,o23x6279])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0051 : Tree := (.leaf
    [o23x6155,o23x6180,o23x6274,o23x6800,o23x6680,o23x6261])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0052 : Tree := (.split [o23x6417, o23x6467, o23x6805,
    o23x6468, o23x6992, o23x6254, o23x6257, o23x6995,
   o23x7011, o23x6958, o23x6356, o23x6263] q23x8f4_part_0048 q23x8f4_part_0049 q23x8f4_part_0050
    q23x8f4_part_0051)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0053 : Tree := (.leaf [o23x6206,
   o23x6467, o23x6760, o23x6468, o23x6100, o23x7011, o23x6074, o23x6356])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0054 : Tree := (.leaf
    [o23x6206,o23x6654,o23x6467,o23x6760,o23x6468,o23x6100,o23x6074,o23x7111])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0055 : Tree := (.leaf
    [o23x6274,o23x6467,o23x7043,o23x7011,o23x6356])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0056 : Tree := (.leaf [o23x6760,o23x6100,o23x7111,o23x6356])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0057 : Tree := (.split [o23x6155, o23x6180, o23x6800,
    o23x6417, o23x6114, o23x7050, o23x6873, o23x6786,
   o23x6115, o23x6995, o23x6680, o23x7110, o23x6958, o23x6722, o23x6263] q23x8f4_part_0053
    q23x8f4_part_0054 q23x8f4_part_0055 q23x8f4_part_0056)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0058 : Tree := (.split [o23x7025, o23x6625, o23x6280,
    o23x6647, o23x6197, o23x6650, o23x6651, o23x6088,
   o23x6089, o23x6652, o23x6121, o23x6932, o23x6466, o23x6398, o23x6981, o23x6312, o23x6783,
   o23x6574, o23x6469, o23x6820, o23x6661, o23x6985, o23x6662, o23x6066, o23x6993, o23x6635,
   o23x6473, o23x6989, o23x6667, o23x6259, o23x6840, o23x6317, o23x6311, o23x6830, o23x6079]
    q23x8f4_part_0042 q23x8f4_part_0047 q23x8f4_part_0052 q23x8f4_part_0057)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0059 : Tree := (.leaf [o23x6645, o23x6627, o23x6466,
    o23x6781, o23x6065, o23x7108,
   o23x6074, o23x6222, o23x6841, o23x6682])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0060 : Tree := (.leaf
    [o23x6740,o23x6742,o23x7108,o23x6719,o23x6557,o23x6074,o23x6222])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0061 : Tree := (.leaf
    [o23x7025,o23x6466,o23x6074,o23x6958,o23x6840])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0062 : Tree := (.leaf [o23x6740,o23x6742,o23x6719,o23x6841])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0063 : Tree := (.split [o23x6625, o23x6703, o23x6626,
   o23x6650, o23x6699, o23x6651, o23x6652, o23x6206, o23x6063, o23x6095, o23x6662, o23x6786,
   o23x6100, o23x6635, o23x6473, o23x6989, o23x6667, o23x7112, o23x6317, o23x6311, o23x6078,
   o23x6079, o23x7107] q23x8f4_part_0059 q23x8f4_part_0060 q23x8f4_part_0061 q23x8f4_part_0062)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0064 : Tree := (.leaf [o23x6652, o23x6063, o23x6119,
    o23x6786, o23x6557, o23x7112, o23x6311,
   o23x6077])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0065 : Tree := (.leaf
    [o23x6165,o23x6748,o23x6358,o23x6063,o23x6230,o23x6557,o23x6077,o23x6744,o23x6708])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0066 : Tree := (.leaf
    [o23x6358,o23x6652,o23x6063,o23x6786,o23x6667,o23x6311])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0067 : Tree := (.leaf [o23x6165, o23x6748, o23x6358,
    o23x6786, o23x6977, o23x6557, o23x6980, o23x6311,
   o23x6734, o23x6744])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0068 : Tree := (.split [o23x6740, o23x6625, o23x6703,
    o23x6626, o23x6650, o23x6699, o23x6651, o23x6206,
   o23x6742, o23x6729, o23x6095, o23x6100, o23x6719, o23x6640, o23x6079, o23x7107, o23x6222,
   o23x7109] q23x8f4_part_0064 q23x8f4_part_0065 q23x8f4_part_0066 q23x8f4_part_0067)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0069 : Tree := (.leaf [o23x6466, o23x6635])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0070 : Tree := (.leaf [o23x6635])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0071 : Tree := (.leaf [o23x6466,o23x6635])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0072 : Tree := (.leaf [o23x6358,o23x6793])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0073 : Tree := (.split [o23x6829, o23x7025, o23x6625,
    o23x6650, o23x6281, o23x6786, o23x6100, o23x6311,
   o23x6832] q23x8f4_part_0069 q23x8f4_part_0070 q23x8f4_part_0071 q23x8f4_part_0072)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0074 : Tree := (.leaf [o23x6625,
   o23x6100])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0075 : Tree := (.leaf [o23x6625,o23x6100])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0076 : Tree := (.leaf [o23x6625,o23x6100])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0078 : Tree := (.split [o23x6829, o23x6272, o23x6358,
    o23x6699, o23x6757, o23x6316, o23x6786] q23x8f4_part_0074 q23x8f4_part_0075 q23x8f4_part_0076
    q23x8f4_part_0077)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0079 : Tree := (.split [o23x6710, o23x6155, o23x6647,
    o23x6180, o23x6197, o23x6954, o23x6088, o23x6121,
   o23x6932, o23x6441, o23x6981, o23x6775, o23x6312, o23x6654, o23x6114, o23x6760, o23x6630,
   o23x7050, o23x6469, o23x6656, o23x6820, o23x6873, o23x6066, o23x6993, o23x6257, o23x6632,
   o23x6115, o23x6244, o23x6241, o23x6680, o23x6259, o23x7111, o23x6707, o23x6722, o23x7052,
   o23x6830, o23x6736, o23x6129, o23x6966, o23x6936] q23x8f4_part_0063 q23x8f4_part_0068
    q23x8f4_part_0073 q23x8f4_part_0078)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0080 : Tree := (.split [o23x6191, o23x6085, o23x6118,
    o23x6648, o23x6649, o23x6086, o23x6154,
    o23x6087, o23x6705, o23x6182, o23x6982, o23x7007, o23x6091, o23x6655, o23x6096, o23x6706,
    o23x6097, o23x6195, o23x6098, o23x6631, o23x6459, o23x6665, o23x6067, o23x7064, o23x6102,
    o23x7003, o23x6637, o23x6150, o23x6448, o23x6813, o23x6076, o23x6869, o23x7008, o23x6193,
    o23x6157, o23x6871, o23x6139, o23x6219, o23x6105, o23x6766] q23x8f4_part_0016 q23x8f4_part_0037
    q23x8f4_part_0058 q23x8f4_part_0079)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0081 : Tree := (.leaf [o23x6685, o23x6697, o23x6085,
    o23x6118])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0082 : Tree := (.leaf [o23x6697,o23x6211,o23x6634,o23x6636])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0083 : Tree := (.leaf
    [o23x6085,o23x6118,o23x6627,o23x6121,o23x6742])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0084 : Tree := (.leaf [o23x6211,o23x6742])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0085 : Tree := (.split [o23x6179, o23x6625, o23x6626,
    o23x6090, o23x6123, o23x6063,
   o23x6610, o23x6674, o23x6658, o23x6185, o23x6724, o23x6735, o23x6194, o23x6691, o23x6126,
   o23x6176, o23x6222, o23x6727, o23x6084] q23x8f4_part_0081 q23x8f4_part_0082 q23x8f4_part_0083
    q23x8f4_part_0084)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0086 : Tree := (.leaf [o23x6625, o23x6626, o23x6743])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0087 : Tree := (.leaf [o23x6626,o23x6743,o23x6147])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0088 : Tree := (.leaf [o23x6625,o23x6626,o23x6185])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0089 : Tree := (.leaf [o23x6743,o23x6147,o23x7103])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0090 : Tree := (.split [o23x6697, o23x6179, o23x6954,
    o23x6123, o23x6236, o23x6211, o23x6742, o23x6610,
   o23x6226, o23x6658, o23x6144, o23x6761, o23x6724, o23x6735, o23x6194, o23x6176, o23x6727,
   o23x6084] q23x8f4_part_0086 q23x8f4_part_0087 q23x8f4_part_0088 q23x8f4_part_0089)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0091 : Tree := (.leaf [o23x6085, o23x6063, o23x6610,
   o23x6775, o23x6674, o23x6102, o23x6936])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0092 : Tree := (.leaf
    [o23x6179,o23x6211,o23x6063,o23x6610,o23x6185,o23x6724,o23x6174,o23x6735,o23x6727])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0093 : Tree := (.leaf
    [o23x6085,o23x6777,o23x6063,o23x6775,o23x6878,o23x6102,o23x6980,o23x6936])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0094 : Tree := (.leaf
    [o23x6777,o23x6211,o23x6063,o23x6980,o23x6724,o23x6727,o23x6936])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0095 : Tree := (.split [o23x6625, o23x6118, o23x6647,
    o23x6197, o23x6954, o23x6090, o23x6121, o23x6236,
   o23x6742, o23x6469, o23x6241, o23x7107, o23x6222] q23x8f4_part_0091 q23x8f4_part_0092
    q23x8f4_part_0093 q23x8f4_part_0094)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0096 : Tree := (.leaf [o23x6626, o23x6121, o23x6610,
    o23x6630, o23x6658, o23x6144, o23x6735, o23x6222])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0097 : Tree := (.leaf
    [o23x6610,o23x6658,o23x6144,o23x6281,o23x6735,o23x6147,o23x6222,o23x6772,o23x6084])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0098 : Tree := (.leaf [o23x6118,o23x6777,o23x6121,o23x6775])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0099 : Tree := (.leaf
    [o23x6358,o23x6777,o23x6121,o23x6316,o23x6281,o23x6977,o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0100 : Tree := (.split [o23x6179, o23x6954, o23x6240,
    o23x6090, o23x6236, o23x6211, o23x6742, o23x6226,
   o23x6069, o23x6241, o23x7113, o23x6724, o23x6194, o23x6176, o23x6727, o23x7103] q23x8f4_part_0096
    q23x8f4_part_0097 q23x8f4_part_0098 q23x8f4_part_0099)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0101 : Tree := (.split [o23x6191, o23x6165, o23x6648,
   o23x6649, o23x6086, o23x6143, o23x6686, o23x6651, o23x6693, o23x6062, o23x6182, o23x6629,
   o23x6183, o23x6982, o23x6729, o23x6654, o23x6091, o23x6114, o23x6768, o23x6712, o23x6167,
   o23x6095, o23x6706, o23x6656, o23x6195, o23x6119, o23x6098, o23x6714, o23x6718, o23x6719,
   o23x6230, o23x7003, o23x6150, o23x6557, o23x6770, o23x6762, o23x6187, o23x7008, o23x6157,
   o23x6188, o23x6734, o23x6078, o23x6529, o23x6736, o23x6129, o23x6708, o23x6178, o23x6158,
   o23x6565, o23x6738] q23x8f4_part_0085 q23x8f4_part_0090 q23x8f4_part_0095 q23x8f4_part_0100)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0102 : Tree := (.leaf [o23x6649, o23x6658, o23x6735])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0103 : Tree := (.leaf
    [o23x6627,o23x6775,o23x6774,o23x6658,o23x6735,o23x6126])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0104 : Tree := (.leaf
    [o23x6649,o23x6195,o23x6658,o23x6735,o23x7103])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0105 : Tree := (.leaf
    [o23x6775,o23x7006,o23x7042,o23x6195,o23x6281,o23x6773,o23x7103])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0106 : Tree := (.split [o23x6697, o23x6648,
   o23x6651, o23x6090, o23x6123, o23x6610, o23x6982, o23x6144, o23x6156, o23x6770, o23x6762,
   o23x6772, o23x6084] q23x8f4_part_0102 q23x8f4_part_0103 q23x8f4_part_0104 q23x8f4_part_0105)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0107 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0108 : Tree := (.leaf [o23x6697, o23x6965, o23x6090,
    o23x6610, o23x6735, o23x6084])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0109 : Tree := (.leaf
    [o23x6697,o23x6651,o23x6773,o23x7003,o23x6084])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0110 : Tree := (.leaf
    [o23x6965,o23x6358,o23x6777,o23x6316,o23x7003,o23x6770,o23x7008])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0111 : Tree := (.leaf [o23x6209,o23x6965,o23x6358,o23x6342])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0112 : Tree := (.split [o23x6648, o23x6123, o23x6775,
    o23x6982, o23x6091, o23x7006, o23x6878, o23x7042,
   o23x6195, o23x6144, o23x6281, o23x6632, o23x6244, o23x6762, o23x6187, o23x6462, o23x7103,
   o23x6772] q23x8f4_part_0108 q23x8f4_part_0109 q23x8f4_part_0110 q23x8f4_part_0111)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0113 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0114 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0115 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0116 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0117 : Tree := (.split [o23x6829, o23x6844, o23x6629,
    o23x6775, o23x7049, o23x7006, o23x6243, o23x6808,
   o23x6281, o23x6244, o23x6462, o23x6691, o23x6772, o23x6342] q23x8f4_part_0113 q23x8f4_part_0114
    q23x8f4_part_0115 q23x8f4_part_0116)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0118 : Tree := (.split [o23x6165, o23x6179, o23x6647,
    o23x6197, o23x6143, o23x6686, o23x6954, o23x6979,
   o23x6181, o23x6240, o23x6693, o23x6062, o23x6236, o23x6211, o23x6742, o23x6704, o23x6749,
   o23x6183, o23x6759, o23x6729, o23x6654, o23x6743, o23x6114, o23x6094, o23x6212, o23x6226,
   o23x6141, o23x6119, o23x6769, o23x6361, o23x6068, o23x6718, o23x6069, o23x6719, o23x6241,
   o23x6763, o23x6980, o23x6764, o23x6188, o23x6734, o23x6529, o23x6176, o23x6736, o23x6725,
   o23x6726, o23x6129, o23x6147, o23x6727, o23x6223, o23x6978] q23x8f4_part_0106 q23x8f4_part_0107
    q23x8f4_part_0112 q23x8f4_part_0117)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0119 : Tree := (.leaf [o23x6625, o23x6085,
   o23x6693, o23x6932, o23x6714, o23x6102, o23x6230, o23x7107, o23x6708])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0120 : Tree := (.leaf
    [o23x6693,o23x6211,o23x6316,o23x6658,o23x6714,o23x6977,o23x6230,o23x7107])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0121 : Tree := (.leaf [o23x6625, o23x6085, o23x6932,
    o23x6316, o23x6100, o23x6977, o23x6066, o23x6102,
   o23x6311, o23x7107])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0122 : Tree := (.leaf
    [o23x6693,o23x6932,o23x6211,o23x6316,o23x6977,o23x6147])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0123 : Tree := (.split [o23x6165, o23x6118, o23x6086,
   o23x6143, o23x6686, o23x6088, o23x6062, o23x6182, o23x6236, o23x6729, o23x6095, o23x6718,
   o23x6557, o23x6762, o23x7113, o23x6734, o23x6078, o23x6178] q23x8f4_part_0119 q23x8f4_part_0120
    q23x8f4_part_0121 q23x8f4_part_0122)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0124 : Tree := (.leaf [o23x6118,
   o23x6088, o23x6714, o23x6762, o23x6078, o23x7107, o23x6727])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0125 : Tree := (.leaf [o23x6179, o23x6979, o23x6240,
    o23x6123, o23x6770, o23x6449, o23x6762, o23x6724,
   o23x6194, o23x6727])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0126 : Tree := (.leaf [o23x6118,o23x6088,o23x6449,o23x6078])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0127 : Tree := (.leaf
    [o23x6209,o23x6979,o23x6266,o23x6727,o23x6342])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0128 : Tree := (.split [o23x6165, o23x6086, o23x6143,
    o23x6686, o23x6693, o23x6062, o23x6182, o23x6236,
   o23x6211, o23x6729, o23x6316, o23x6226, o23x6977, o23x6718, o23x6069, o23x6719, o23x6557,
   o23x7113, o23x6734, o23x6529, o23x6203, o23x6147, o23x6223, o23x6978] q23x8f4_part_0124
    q23x8f4_part_0125 q23x8f4_part_0126 q23x8f4_part_0127)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0129 : Tree := (.leaf [o23x6165,
   o23x6734])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0130 : Tree := (.leaf [o23x6165,o23x6734])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0132 : Tree := (.leaf [o23x6165,o23x6734])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0133 : Tree := (.split [o23x6829, o23x6272, o23x6087,
    o23x6182, o23x6932, o23x6316, o23x6786] q23x8f4_part_0129 q23x8f4_part_0130 q23x8f4_part_0131
    q23x8f4_part_0132)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0134 : Tree := (.leaf [o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0135 : Tree := (.leaf [o23x6979,o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0136 : Tree := (.leaf [o23x6932,o23x6562])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0137 : Tree := (.leaf [o23x6979,o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0138 : Tree := (.split [o23x6209, o23x6272, o23x6165,
    o23x6236, o23x6316, o23x6820, o23x6977, o23x6472,
   o23x6734] q23x8f4_part_0134 q23x8f4_part_0135 q23x8f4_part_0136 q23x8f4_part_0137)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0139 : Tree := (.split [o23x6191, o23x6647, o23x6197,
    o23x6648, o23x6649, o23x6954, o23x6358, o23x6777,
   o23x6121, o23x6742, o23x6183, o23x6775, o23x6982, o23x6654, o23x6091, o23x6878, o23x6114,
   o23x6167, o23x6469, o23x6212, o23x6195, o23x6281, o23x6471, o23x6632, o23x6244, o23x6241,
   o23x6680, o23x6448, o23x6187, o23x6722, o23x7008, o23x6980, o23x6902, o23x6462, o23x6830,
   o23x6571, o23x6129, o23x7103, o23x6936, o23x6738] q23x8f4_part_0123 q23x8f4_part_0128
    q23x8f4_part_0133 q23x8f4_part_0138)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0140 : Tree := (.leaf [o23x6316, o23x6724, o23x6194,
    o23x6772])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0141 : Tree := (.leaf
    [o23x6743,o23x6808,o23x6141,o23x6176,o23x6266,o23x6772])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0142 : Tree := (.leaf
    [o23x6316,o23x6902,o23x6194,o23x6266,o23x6571,o23x6541])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0143 : Tree := (.leaf
    [o23x6316,o23x6141,o23x6902,o23x6266,o23x6772])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0144 : Tree := (.split [o23x6648, o23x6649, o23x6143,
    o23x6686, o23x6181, o23x6183, o23x6759, o23x6982,
   o23x6654, o23x6091, o23x6114, o23x6195, o23x6632, o23x6719, o23x7008, o23x6764, o23x6734,
   o23x6129, o23x6727] q23x8f4_part_0140 q23x8f4_part_0141 q23x8f4_part_0142 q23x8f4_part_0143)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0145 : Tree := (.leaf [o23x6648, o23x6143, o23x6749,
    o23x6982, o23x6743, o23x6632,
   o23x6129])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0146 : Tree := (.leaf [o23x6143,o23x6743,o23x6068,o23x6725])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0147 : Tree := (.leaf [o23x6648,o23x6632,o23x6725,o23x6129])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0148 : Tree := (.leaf [o23x6439,o23x6725])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0149 : Tree := (.split [o23x6844, o23x6686, o23x6181,
    o23x6125, o23x6183, o23x6759, o23x6654, o23x7049,
   o23x6114, o23x6195, o23x6808, o23x6559, o23x6141, o23x6885, o23x6734, o23x6266, o23x6726,
   o23x6727, o23x6772] q23x8f4_part_0145 q23x8f4_part_0146 q23x8f4_part_0147 q23x8f4_part_0148)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0150 : Tree := (.leaf [o23x6686,
   o23x6759, o23x6091, o23x7049, o23x6114, o23x6734, o23x6571, o23x6727])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0151 : Tree := (.leaf
    [o23x6686,o23x6759,o23x6091,o23x7049,o23x6852,o23x6734,o23x7075,o23x6727])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0152 : Tree := (.leaf [o23x6091,o23x6852,o23x6734,o23x6571])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0153 : Tree := (.leaf
    [o23x6882,o23x7049,o23x6852,o23x7101,o23x7075])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0154 : Tree := (.split [o23x6648, o23x6649, o23x6445,
    o23x6982, o23x6654, o23x6914, o23x6195, o23x6316,
   o23x6885, o23x6632, o23x7058, o23x7008, o23x6266, o23x6129, o23x6541] q23x8f4_part_0150
    q23x8f4_part_0151 q23x8f4_part_0152 q23x8f4_part_0153)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0155 : Tree := (.leaf [o23x6648, o23x6686, o23x6654,
    o23x6114,
   o23x6195, o23x6632, o23x6734, o23x6129, o23x6727])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0156 : Tree := (.leaf
    [o23x6357,o23x6844,o23x6181,o23x6125,o23x6439,o23x6114,o23x6141])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0157 : Tree := (.leaf
    [o23x6648,o23x6649,o23x6445,o23x6882,o23x6952,o23x6129])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0158 : Tree := (.leaf
    [o23x6357,o23x6844,o23x6181,o23x6445,o23x6882,o23x6886,o23x7068,o23x7065])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0159 : Tree := (.split [o23x6759, o23x7049, o23x6914,
    o23x6461, o23x6808, o23x6559, o23x6885, o23x6852,
   o23x7058, o23x6902, o23x7075, o23x6266] q23x8f4_part_0155 q23x8f4_part_0156 q23x8f4_part_0157
    q23x8f4_part_0158)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0160 : Tree := (.split [o23x6209, o23x6965, o23x6165,
    o23x6647, o23x6197, o23x6954, o23x6979, o23x6358,
   o23x6062, o23x6236, o23x6211, o23x6742, o23x6704, o23x6775, o23x7006, o23x6878, o23x7042,
   o23x6884, o23x6212, o23x6226, o23x6214, o23x6524, o23x6281, o23x6977, o23x6244, o23x6718,
   o23x6069, o23x6980, o23x6462, o23x6529, o23x6147, o23x7103, o23x6223, o23x6978, o23x6342]
    q23x8f4_part_0144 q23x8f4_part_0149 q23x8f4_part_0154 q23x8f4_part_0159)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0161 : Tree := (.split [o23x6740, o23x6748, o23x6710,
    o23x6155, o23x6703, o23x6180, o23x6699, o23x6154,
   o23x6757, o23x6705, o23x6184, o23x7007, o23x6235, o23x6760, o23x7050, o23x6096, o23x6696,
   o23x6730, o23x6873, o23x6746, o23x6731, o23x6711, o23x6715, o23x6459, o23x6115, o23x7044,
   o23x6128, o23x6723, o23x6172, o23x6871, o23x6237, o23x6744, o23x7004, o23x6460, o23x6737,
   o23x6082, o23x6966, o23x6107, o23x6224, o23x6728] q23x8f4_part_0101 q23x8f4_part_0118
    q23x8f4_part_0139 q23x8f4_part_0160)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0162 : Tree := (.leaf [o23x6246, o23x6810, o23x6481])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0163 : Tree := (.leaf [o23x6155,o23x6680])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0164 : Tree := (.leaf [o23x6246,o23x6486,o23x6810,o23x6481])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0165 : Tree := (.leaf [o23x6155,o23x7117,o23x7013,o23x6680])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0166 : Tree := (.split [o23x6821, o23x6275, o23x6091,
    o23x6655, o23x6467, o23x6992, o23x6662, o23x7043,
   o23x7011, o23x6482, o23x6635] q23x8f4_part_0162 q23x8f4_part_0163 q23x8f4_part_0164
    q23x8f4_part_0165)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0167 : Tree := (.leaf [o23x6180, o23x6467, o23x6067,
    o23x7043, o23x7011, o23x6482, o23x6635, o23x7111])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0168 : Tree := (.leaf [o23x6829,o23x6180,o23x6635,o23x6832])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0169 : Tree := (.leaf [o23x6819, o23x6467, o23x7117,
    o23x7043, o23x7011, o23x6482, o23x6635, o23x7013,
   o23x6832, o23x7118])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0170 : Tree := (.leaf [o23x6829,o23x6832,o23x7118])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0171 : Tree := (.split [o23x6155, o23x6649, o23x6651,
    o23x6091, o23x6655, o23x6662, o23x6680, o23x6076] q23x8f4_part_0167 q23x8f4_part_0168
    q23x8f4_part_0169 q23x8f4_part_0170)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0172 : Tree := (.leaf [o23x6821,
   o23x6486])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0173 : Tree := (.leaf [o23x6155,o23x6651,o23x6635])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0174 : Tree := (.leaf
    [o23x6155,o23x6416,o23x6821,o23x6908,o23x6635])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0175 : Tree := (.leaf [o23x6155,o23x6809,o23x6908,o23x6832])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0176 : Tree := (.split [o23x6817, o23x6275, o23x6819,
    o23x6091, o23x6252, o23x6655, o23x6467, o23x6662,
   o23x6810, o23x6347, o23x7043, o23x7011, o23x6482, o23x6481, o23x7118] q23x8f4_part_0172
    q23x8f4_part_0173 q23x8f4_part_0174 q23x8f4_part_0175)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0177 : Tree := (.leaf [o23x6819, o23x6091, o23x6252,
    o23x6655, o23x6662, o23x7011])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0178 : Tree := (.leaf [o23x6829,o23x6662])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0179 : Tree := (.leaf
    [o23x6777,o23x6819,o23x6252,o23x6809,o23x6662,o23x6908,o23x7011,o23x6907])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0180 : Tree := (.leaf [o23x6829,o23x6358,o23x6819,o23x6809])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0181 : Tree := (.split [o23x6155, o23x6649, o23x6808,
    o23x6347, o23x6482, o23x7013, o23x6680, o23x6832,
   o23x7118] q23x8f4_part_0177 q23x8f4_part_0178 q23x8f4_part_0179 q23x8f4_part_0180)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0182 : Tree := (.split [o23x6625,
   o23x6647, o23x6247, o23x6648, o23x6086, o23x6650, o23x6087, o23x6274, o23x6088, o23x6800,
   o23x6466, o23x6398, o23x6981, o23x6417, o23x7006, o23x6805, o23x7010, o23x6097, o23x6195,
   o23x6820, o23x6661, o23x6066, o23x6993, o23x6102, o23x6473, o23x6448, o23x6495, o23x6515,
   o23x6261, o23x6474, o23x6815, o23x6315, o23x6193, o23x6356, o23x6701, o23x6263, o23x6830]
    q23x8f4_part_0166 q23x8f4_part_0171 q23x8f4_part_0176 q23x8f4_part_0181)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0184 : Tree := (.leaf [o23x6358,o23x6100])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0185 : Tree := (.leaf [o23x6358])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0186 : Tree := (.leaf [o23x6358])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0187 : Tree := (.split [o23x6625, o23x6655, o23x6878,
    o23x6097,
   o23x7064, o23x6102, o23x6793] q23x8f4_part_0183 q23x8f4_part_0184 q23x8f4_part_0185
    q23x8f4_part_0186)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0188 : Tree := (.leaf [o23x6625,o23x6097])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0190 : Tree := (.leaf [o23x6097])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0192 : Tree := (.split
    [o23x6180,o23x6648,o23x6358,o23x6699,o23x6878,o23x6102] q23x8f4_part_0188 q23x8f4_part_0189
    q23x8f4_part_0190 q23x8f4_part_0191)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0193 : Tree := (.leaf [o23x6625, o23x6631,
   o23x7064, o23x6701])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0194 : Tree := (.leaf [o23x6625,o23x6878,o23x7064,o23x6701])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0195 : Tree := (.leaf [o23x6625,o23x6701])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0196 : Tree := (.leaf [o23x6831,o23x6784,o23x6878])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0197 : Tree := (.split [o23x6648, o23x6358, o23x6805,
    o23x6097, o23x6102, o23x6793] q23x8f4_part_0193 q23x8f4_part_0194 q23x8f4_part_0195
    q23x8f4_part_0196)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0198 : Tree := (.leaf [o23x6097,o23x6793])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0199 : Tree := (.leaf [o23x6550])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0200 : Tree := (.leaf [o23x6805,o23x6097,o23x6793,o23x6877])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0201 : Tree := (.leaf [o23x6550,o23x6238])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0202 : Tree := (.split
    [o23x6358,o23x6699,o23x6878,o23x6949,o23x6874,o23x6175] q23x8f4_part_0198 q23x8f4_part_0199
    q23x8f4_part_0200 q23x8f4_part_0201)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0203 : Tree := (.split [o23x6829, o23x6647, o23x6649,
    o23x6954, o23x6182, o23x6091, o23x6760, o23x7119,
   o23x6195, o23x6316, o23x6820, o23x6993, o23x6471, o23x7120, o23x6193, o23x7052, o23x6902,
   o23x6832, o23x7118, o23x6830, o23x6771] q23x8f4_part_0187 q23x8f4_part_0192 q23x8f4_part_0197
    q23x8f4_part_0202)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0204 : Tree := (.leaf [o23x6647, o23x6821, o23x6091])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0205 : Tree := (.leaf [o23x6647,o23x6091,o23x6907])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0206 : Tree := (.leaf [o23x6245,o23x6821,o23x6784])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0207 : Tree := (.leaf
    [o23x6245,o23x6784,o23x6806,o23x6907,o23x6832])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0208 : Tree := (.split [o23x6625,
   o23x6650, o23x6088, o23x6250, o23x6819, o23x6466, o23x6981, o23x6655, o23x6820, o23x6809,
   o23x6662, o23x7011, o23x6515, o23x6474, o23x6481] q23x8f4_part_0204 q23x8f4_part_0205
    q23x8f4_part_0206 q23x8f4_part_0207)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0210 : Tree := (.leaf [o23x6358])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0211 : Tree := (.leaf [o23x6831])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0212 : Tree := (.leaf [o23x6358])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0213 : Tree := (.split
    [o23x6829,o23x6625,o23x6650,o23x6819,o23x6809,o23x6771] q23x8f4_part_0209 q23x8f4_part_0210
    q23x8f4_part_0211 q23x8f4_part_0212)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0214 : Tree := (.leaf [o23x6816,
   o23x6466])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0215 : Tree := (.leaf [o23x6818,o23x6981])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0216 : Tree := (.leaf [o23x6816,o23x6818])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0217 : Tree := (.leaf [o23x6818,o23x6582])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0218 : Tree := (.split [o23x6245, o23x6625, o23x6650,
    o23x6799, o23x6250, o23x6801, o23x6819, o23x6784,
   o23x6655, o23x6806, o23x6820, o23x6809, o23x7031, o23x6474, o23x6999] q23x8f4_part_0214
    q23x8f4_part_0215 q23x8f4_part_0216 q23x8f4_part_0217)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0219 : Tree := (.leaf [o23x6650])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0220 : Tree := (.leaf [o23x6819])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0221 : Tree := (.leaf [o23x6650])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0222 : Tree := (.leaf [o23x6277])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0223 : Tree := (.split [o23x6829, o23x6358, o23x6831,
    o23x6802, o23x6784, o23x6289, o23x6806, o23x6809,
   o23x6832, o23x6771] q23x8f4_part_0219 q23x8f4_part_0220 q23x8f4_part_0221 q23x8f4_part_0222)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0224 : Tree := (.split [o23x6155, o23x6247, o23x6648,
    o23x6649, o23x6086, o23x6087, o23x6777, o23x6274,
   o23x6800, o23x6398, o23x6417, o23x6251, o23x6252, o23x6371, o23x6805, o23x6807, o23x7010,
   o23x6097, o23x6195, o23x6808, o23x6908, o23x6066, o23x6347, o23x6993, o23x6988, o23x7045,
   o23x6482, o23x6102, o23x7013, o23x6473, o23x6875, o23x6495, o23x7106, o23x6815, o23x6315,
   o23x6193, o23x6701, o23x6263, o23x6451, o23x6265, o23x6793, o23x6830] q23x8f4_part_0208
    q23x8f4_part_0213 q23x8f4_part_0218 q23x8f4_part_0223)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0225 : Tree := (.leaf [o23x6650, o23x6809, o23x6701])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0226 : Tree := (.leaf [o23x6878,o23x6877])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0227 : Tree := (.leaf [o23x6819,o23x6809,o23x6877])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0228 : Tree := (.leaf [o23x6878,o23x6277,o23x6877])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0229 : Tree := (.split [o23x6648, o23x6784, o23x6760,
    o23x6805, o23x7119, o23x6097, o23x6156,
   o23x6993, o23x6902, o23x6830] q23x8f4_part_0225 q23x8f4_part_0226 q23x8f4_part_0227
    q23x8f4_part_0228)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0230 : Tree := (.leaf [o23x6648, o23x6760,
   o23x6805, o23x6097, o23x6156])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0231 : Tree := (.leaf
    [o23x6091,o23x6760,o23x7120,o23x6277,o23x6550,o23x6238])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0232 : Tree := (.leaf
    [o23x6648,o23x6248,o23x6784,o23x6805,o23x6277,o23x6263])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0233 : Tree := (.leaf
    [o23x6248,o23x6277,o23x6550,o23x6263,o23x6238])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0234 : Tree := (.split [o23x6878, o23x7119, o23x6993,
    o23x6902, o23x6877, o23x6830] q23x8f4_part_0230 q23x8f4_part_0231 q23x8f4_part_0232
    q23x8f4_part_0233)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0235 : Tree := (.leaf [o23x6289, o23x6806])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0236 : Tree := (.leaf [o23x6878])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0237 : Tree := (.leaf [o23x6289,o23x6806])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0238 : Tree := (.leaf [o23x6289,o23x6806])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0239 : Tree := (.split [o23x6648, o23x6248, o23x6776,
    o23x6833, o23x6784, o23x6805, o23x6809, o23x6277,
   o23x6263, o23x6451, o23x6877] q23x8f4_part_0235 q23x8f4_part_0236 q23x8f4_part_0237
    q23x8f4_part_0238)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0240 : Tree := (.leaf [o23x6805])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0241 : Tree := (.leaf [o23x6562])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0242 : Tree := (.leaf [o23x6805,o23x6256])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0243 : Tree := (.leaf [o23x6295,o23x6562])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0244 : Tree := (.split [o23x6248, o23x6776, o23x6397,
    o23x6833, o23x6784, o23x6878, o23x6277, o23x6263,
   o23x6902, o23x6238, o23x6877, o23x6830] q23x8f4_part_0240 q23x8f4_part_0241 q23x8f4_part_0242
    q23x8f4_part_0243)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0245 : Tree := (.split [o23x6829, o23x6246, o23x6247,
    o23x6649, o23x6358, o23x6249, o23x6087, o23x6831,
   o23x6252, o23x6195, o23x6316, o23x6523, o23x6908, o23x6949, o23x6874, o23x6832, o23x6793,
   o23x6771] q23x8f4_part_0229 q23x8f4_part_0234 q23x8f4_part_0239 q23x8f4_part_0244)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0246 : Tree := (.split [o23x6272, o23x6191, o23x6280,
    o23x6154, o23x6694, o23x6827, o23x6121, o23x6932,
   o23x6312, o23x6783, o23x7114, o23x6574, o23x6768, o23x7042, o23x6706, o23x6469, o23x6658,
   o23x6281, o23x6986, o23x6786, o23x6977, o23x6257, o23x6974, o23x6995, o23x6444, o23x6244,
   o23x7068, o23x6472, o23x6667, o23x6259, o23x6811, o23x6387, o23x7115, o23x6958, o23x6499,
   o23x6187, o23x6813, o23x6317, o23x7116, o23x6450, o23x6311, o23x6279] q23x8f4_part_0182
    q23x8f4_part_0203 q23x8f4_part_0224 q23x8f4_part_0245)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0247 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0248 : Tree := (.leaf [o23x6165,o23x6730])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0249 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0250 : Tree := (.leaf [o23x6730])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0251 : Tree := (.split [o23x6180, o23x6648, o23x6182,
    o23x6932, o23x6312, o23x6744] q23x8f4_part_0247 q23x8f4_part_0248 q23x8f4_part_0249
    q23x8f4_part_0250)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0252 : Tree := (.leaf [o23x6932,
   o23x6734])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0253 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0254 : Tree := (.leaf [o23x6932])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0255 : Tree := (.leaf [o23x6932])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0256 : Tree := (.split [o23x6165, o23x6312, o23x6235,
    o23x6730, o23x6562, o23x6744, o23x7004] q23x8f4_part_0252 q23x8f4_part_0253 q23x8f4_part_0254
    q23x8f4_part_0255)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0257 : Tree := (.leaf [o23x6949])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0258 : Tree := (.leaf [o23x6730,o23x6562])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0259 : Tree := (.leaf [o23x6949,o23x6874])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0260 : Tree := (.leaf [o23x6461,o23x6730,o23x6562,o23x6277])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0261 : Tree := (.split
    [o23x6362,o23x6932,o23x6312,o23x7120,o23x6550,o23x6238] q23x8f4_part_0257 q23x8f4_part_0258
    q23x8f4_part_0259 q23x8f4_part_0260)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0262 : Tree := (.leaf [o23x6165, o23x6312,
   o23x6217, o23x7004])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0263 : Tree := (.leaf [o23x6165,o23x6217,o23x6172,o23x7004])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0264 : Tree := (.leaf [o23x6362,o23x6312,o23x6295])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0265 : Tree := (.leaf [o23x6165,o23x6217])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0266 : Tree := (.split [o23x6180, o23x6932, o23x6461,
    o23x6730, o23x6562, o23x6744] q23x8f4_part_0262 q23x8f4_part_0263 q23x8f4_part_0264
    q23x8f4_part_0265)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0267 : Tree := (.split [o23x6272,
   o23x6155, o23x6197, o23x6699, o23x6121, o23x6091, o23x6760, o23x7124, o23x6281, o23x6873,
   o23x6786, o23x6715, o23x6257, o23x6471, o23x6519, o23x6244, o23x6561, o23x6472, o23x7052,
   o23x6462, o23x6175] q23x8f4_part_0251 q23x8f4_part_0256 q23x8f4_part_0261 q23x8f4_part_0266)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0268 : Tree := (.leaf [o23x6272, o23x6648, o23x6472,
    o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0269 : Tree := (.leaf
    [o23x6648,o23x7049,o23x7101,o23x6723,o23x7065,o23x7075,o23x6529,o23x6571])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0270 : Tree := (.leaf [o23x6272,o23x7120,o23x6472])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0271 : Tree := (.leaf [o23x6425, o23x7049, o23x6561,
    o23x6472, o23x7101, o23x6452, o23x6227, o23x7065,
   o23x7075, o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0272 : Tree := (.split [o23x6155, o23x6649, o23x6062,
    o23x6235, o23x6760, o23x6226,
   o23x6069, o23x6129] q23x8f4_part_0268 q23x8f4_part_0269 q23x8f4_part_0270 q23x8f4_part_0271)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0273 : Tree := (.leaf [o23x6649, o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0274 : Tree := (.leaf [o23x6844,o23x6360,o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0275 : Tree := (.leaf [o23x6649,o23x6886,o23x6452,o23x6227])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0276 : Tree := (.leaf [o23x6844,o23x6360,o23x6848,o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0277 : Tree := (.split [o23x6357, o23x6911, o23x7049,
    o23x6235, o23x6760, o23x6226, o23x6559, o23x7101,
   o23x7065, o23x7075, o23x6529] q23x8f4_part_0273 q23x8f4_part_0274 q23x8f4_part_0275
    q23x8f4_part_0276)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0278 : Tree := (.leaf [o23x6272, o23x6226])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0279 : Tree := (.leaf
    [o23x6425,o23x6235,o23x6823,o23x6760,o23x6226,o23x7075])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0280 : Tree := (.leaf [o23x6272,o23x6425,o23x6932,o23x6446])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0281 : Tree := (.leaf
    [o23x6425,o23x6441,o23x6823,o23x6446,o23x6226,o23x6294,o23x7075,o23x6422])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0282 : Tree := (.split [o23x6155, o23x6649, o23x6254,
    o23x6561, o23x6472, o23x6893, o23x6227, o23x7065,
   o23x6129] q23x8f4_part_0278 q23x8f4_part_0279 q23x8f4_part_0280 q23x8f4_part_0281)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0283 : Tree := (.leaf [o23x6649,
   o23x6062, o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0284 : Tree := (.leaf [o23x6357,o23x6848])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0285 : Tree := (.leaf [o23x6649,o23x6446,o23x6472,o23x6294])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0286 : Tree := (.leaf
    [o23x6357,o23x6741,o23x6649,o23x6294,o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0287 : Tree := (.split [o23x6390, o23x6425, o23x6911,
    o23x7049, o23x6235, o23x6823, o23x6760, o23x6360,
   o23x6226, o23x6886, o23x6561, o23x7101, o23x6893, o23x7065, o23x7075] q23x8f4_part_0283
    q23x8f4_part_0284 q23x8f4_part_0285 q23x8f4_part_0286)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0288 : Tree := (.split [o23x6165, o23x6703, o23x6180,
    o23x6846, o23x6197, o23x6979, o23x6757, o23x6236,
   o23x6445, o23x6742, o23x6882, o23x6484, o23x6914, o23x6461, o23x6884, o23x6212, o23x6214,
   o23x6281, o23x6730, o23x6215, o23x6873, o23x6885, o23x6217, o23x6715, o23x6852, o23x6974,
   o23x6975, o23x6244, o23x6980, o23x6462, o23x6744, o23x6952, o23x6753, o23x6971, o23x6966,
   o23x6976, o23x7053] q23x8f4_part_0272 q23x8f4_part_0277 q23x8f4_part_0282 q23x8f4_part_0287)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0289 : Tree := (.leaf [o23x6091, o23x6760, o23x6949,
    o23x6874, o23x6877, o23x6175])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0290 : Tree := (.leaf
    [o23x6180,o23x6091,o23x6461,o23x6730,o23x6684])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0291 : Tree := (.leaf
    [o23x6833,o23x6885,o23x6949,o23x6874,o23x6877])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0292 : Tree := (.leaf
    [o23x6180,o23x6833,o23x6295,o23x6461,o23x6885,o23x6877])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0293 : Tree := (.split [o23x6312, o23x7124, o23x6257,
    o23x6244, o23x6277, o23x6462] q23x8f4_part_0289 q23x8f4_part_0290 q23x8f4_part_0291
    q23x8f4_part_0292)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0294 : Tree := (.leaf [o23x6312, o23x6277])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0295 : Tree := (.leaf [o23x6236,o23x6446,o23x6217])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0296 : Tree := (.leaf [o23x6312,o23x6277,o23x6877])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0297 : Tree := (.leaf [o23x6425,o23x6446,o23x6277])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0298 : Tree := (.split [o23x6180, o23x6091, o23x6295,
    o23x7124, o23x6461, o23x6730, o23x6257, o23x6244,
   o23x6684, o23x6462] q23x8f4_part_0294 q23x8f4_part_0295 q23x8f4_part_0296 q23x8f4_part_0297)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0299 : Tree := (.leaf [o23x6793])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0300 : Tree := (.leaf [o23x6461])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0301 : Tree := (.leaf [o23x6784,o23x6793])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0302 : Tree := (.leaf [o23x6461,o23x6961])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0303 : Tree := (.split [o23x6248, o23x6776, o23x6397,
    o23x6833, o23x6312, o23x6295, o23x6885, o23x6257,
   o23x6244, o23x6277, o23x6874, o23x6877] q23x8f4_part_0299 q23x8f4_part_0300 q23x8f4_part_0301
    q23x8f4_part_0302)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0304 : Tree := (.leaf [o23x6312])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0305 : Tree := (.leaf [o23x6304,o23x6847])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0306 : Tree := (.leaf [o23x6304,o23x6847])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0307 : Tree := (.leaf [o23x6343,o23x6304])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0308 : Tree := (.split [o23x6180, o23x6248, o23x6397,
    o23x6833, o23x6295, o23x6461, o23x6446, o23x6885,
   o23x6900, o23x6277, o23x6877] q23x8f4_part_0304 q23x8f4_part_0305 q23x8f4_part_0306
    q23x8f4_part_0307)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0309 : Tree := (.split [o23x6272, o23x6155, o23x6846,
    o23x6844, o23x6362, o23x6757, o23x6827, o23x6932,
   o23x6823, o23x6986, o23x6873, o23x6786, o23x6519, o23x6562, o23x6472, o23x6550, o23x6294,
   o23x6238] q23x8f4_part_0293 q23x8f4_part_0298 q23x8f4_part_0303 q23x8f4_part_0308)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0310 : Tree := (.leaf [o23x6362])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0311 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0312 : Tree := (.leaf [o23x6362])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0313 : Tree := (.leaf [o23x6362])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0314 : Tree := (.split [o23x6272,
   o23x6165, o23x6425, o23x6236, o23x6446, o23x6519] q23x8f4_part_0310 q23x8f4_part_0311
    q23x8f4_part_0312 q23x8f4_part_0313)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0315 : Tree := (.leaf [o23x6197,
   o23x6760, o23x6422])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0316 : Tree := (.leaf [o23x6357,o23x6197,o23x6760])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0317 : Tree := (.leaf
    [o23x6816,o23x6295,o23x6304,o23x6472,o23x6422])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0318 : Tree := (.leaf [o23x6816,o23x6357,o23x6295])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0319 : Tree := (.split [o23x6165, o23x6425, o23x6979,
    o23x6236, o23x6742, o23x6909, o23x6235, o23x6212,
   o23x6446, o23x6226, o23x6281, o23x6886, o23x7075, o23x6753, o23x7053] q23x8f4_part_0315
    q23x8f4_part_0316 q23x8f4_part_0317 q23x8f4_part_0318)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0320 : Tree := (.leaf [o23x6425])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0321 : Tree := (.leaf [o23x6425])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0322 : Tree := (.leaf [o23x6877])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0323 : Tree := (.leaf [o23x6425])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0324 : Tree := (.split [o23x6272, o23x6296, o23x6362,
    o23x6932, o23x6295, o23x6304, o23x6847, o23x6446,
   o23x6519, o23x6472] q23x8f4_part_0320 q23x8f4_part_0321 q23x8f4_part_0322 q23x8f4_part_0323)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0325 : Tree := (.leaf [o23x6979,
   o23x6212])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0326 : Tree := (.leaf [o23x6245,o23x6979])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0327 : Tree := (.leaf [o23x6401,o23x6843])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0328 : Tree := (.leaf [o23x6245,o23x6979])
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0329 : Tree := (.split [o23x6165, o23x6816, o23x6425,
    o23x6307, o23x6343, o23x6236, o23x6909, o23x6235,
   o23x6295, o23x6304, o23x6534, o23x6446, o23x6281, o23x7057, o23x7053] q23x8f4_part_0325
    q23x8f4_part_0326 q23x8f4_part_0327 q23x8f4_part_0328)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0330 : Tree := (.split [o23x6155, o23x6703, o23x6180,
    o23x6846, o23x6649, o23x6757, o23x6445, o23x6441,
   o23x6882, o23x6402, o23x6804, o23x6914, o23x6860, o23x6823, o23x6461, o23x6884, o23x6730,
   o23x6215, o23x6873, o23x6254, o23x6885, o23x6217, o23x6715, o23x6900, o23x6974, o23x6975,
   o23x6244, o23x6562, o23x6956, o23x6450, o23x6457, o23x6980, o23x6294, o23x6462, o23x6893,
   o23x6227, o23x6744, o23x7065, o23x6971, o23x6455, o23x6976, o23x6158] q23x8f4_part_0314
    q23x8f4_part_0319 q23x8f4_part_0324 q23x8f4_part_0329)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0331 : Tree := (.split [o23x6829, o23x6965, o23x6710,
    o23x6954, o23x6358, o23x6249, o23x6705, o23x6577,
   o23x6775, o23x6184, o23x7121, o23x6253, o23x6878, o23x6574, o23x6458, o23x7042, o23x6316,
   o23x6523, o23x6820, o23x6119, o23x6977, o23x7045, o23x7068, o23x7058, o23x6315, o23x6311,
   o23x6902, o23x6279, o23x6832, o23x6830, o23x6794, o23x6736, o23x6969, o23x6460, o23x6266,
   o23x6147, o23x7122, o23x7102, o23x6579, o23x7103, o23x7123, o23x6978] q23x8f4_part_0267
    q23x8f4_part_0288 q23x8f4_part_0309 q23x8f4_part_0330)
/-- Generated certificate helper. -/
noncomputable def q23x8f4_part_0332 : Tree := (.split [] q23x8f4_part_0080 q23x8f4_part_0161
    q23x8f4_part_0246 q23x8f4_part_0331)

/-- Generated certificate tree. -/
noncomputable def q23x8f4 : Tree := q23x8f4_part_0332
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
