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


/-- Subdivision tree `q23x8f1` for the tripleq23x8face1 case. -/
noncomputable def q23x8f1Part0000 : Tree := (.leaf [o23x6066])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0002 : Tree := (.leaf [o23x6821])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0003 : Tree := (.leaf [o23x6066])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0004 : Tree := (.split [o23x6816, o23x6625, o23x6280,
    o23x6817, o23x6818, o23x6819, o23x6820,
    o23x6281, o23x6666, o23x6317, o23x6193, o23x6311] q23x8f1Part0000 q23x8f1Part0001
    q23x8f1Part0002 q23x8f1Part0003)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0005 : Tree := (.leaf [o23x6625, o23x6280,
   o23x6819, o23x6311])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0006 : Tree := (.leaf [o23x6817,o23x6822,o23x6303])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0007 : Tree := (.leaf [o23x6625,o23x6822,o23x6819])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0008 : Tree := (.leaf [o23x6280,o23x6823,o23x6317])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0009 : Tree := (.split [o23x6282, o23x6816, o23x6818,
    o23x6706, o23x6330, o23x6293] q23x8f1Part0005 q23x8f1Part0006 q23x8f1Part0007
    q23x8f1Part0008)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0010 : Tree := (.leaf [o23x6416, o23x6818, o23x6820,
    o23x6281])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0011 : Tree := (.leaf [o23x6282,o23x6416,o23x6293])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0012 : Tree := (.leaf [o23x6282,o23x6416,o23x6306,o23x6293])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0013 : Tree := (.leaf [o23x6282,o23x6820,o23x6311])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0014 : Tree := (.split [o23x6284, o23x6625, o23x6817,
    o23x6821, o23x6822, o23x6824, o23x6706, o23x6825,
   o23x6826, o23x6681] q23x8f1Part0010 q23x8f1Part0011 q23x8f1Part0012 q23x8f1Part0013)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0015 : Tree := (.leaf [o23x6829, o23x6625, o23x6830])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0016 : Tree := (.leaf [o23x6829])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0017 : Tree := (.leaf [o23x6816,o23x6625,o23x6817,o23x6819])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0018 : Tree := (.leaf [o23x6829,o23x6831,o23x6832])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0019 : Tree := (.split [o23x6280, o23x6818, o23x6827,
    o23x6281, o23x6666, o23x6828, o23x6317, o23x6193,
   o23x6311] q23x8f1Part0015 q23x8f1Part0016 q23x8f1Part0017 q23x8f1Part0018)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0020 : Tree := (.split [o23x6272, o23x6191, o23x6648,
    o23x6649, o23x6086, o23x6799, o23x6087, o23x6273, o23x6274,
    o23x6800, o23x6801, o23x6802, o23x6803, o23x6312, o23x6804, o23x6805, o23x6289, o23x6806,
    o23x6807, o23x6808, o23x6696, o23x6658, o23x6809, o23x6810, o23x6244, o23x6277, o23x6102,
    o23x6582, o23x6473, o23x6811, o23x6495, o23x6812, o23x6813, o23x6814, o23x6815, o23x6315,
    o23x6701] q23x8f1Part0004 q23x8f1Part0009 q23x8f1Part0014 q23x8f1Part0019)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0021 : Tree := (.leaf [o23x6086, o23x6822, o23x6658])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0022 : Tree := (.leaf
    [o23x6846,o23x6822,o23x6847,o23x6848,o23x6448,o23x6336,o23x6338])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0023 : Tree := (.leaf [o23x6817,o23x6086,o23x6822,o23x6847])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0024 : Tree := (.leaf
    [o23x6846,o23x6086,o23x6847,o23x6848,o23x6658,o23x6336])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0025 : Tree := (.split [o23x6272, o23x6648, o23x6844,
    o23x6818, o23x6312, o23x6655, o23x6805,
   o23x6807, o23x6244, o23x6811, o23x6812, o23x6845] q23x8f1Part0021 q23x8f1Part0022
    q23x8f1Part0023 q23x8f1Part0024)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0026 : Tree := (.leaf [o23x6800, o23x6818, o23x6401,
    o23x6312,
   o23x6303, o23x6807, o23x6852])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0027 : Tree := (.leaf [o23x6853,o23x6303,o23x6304,o23x6854])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0028 : Tree := (.leaf
    [o23x6855,o23x6303,o23x6304,o23x6805,o23x6807,o23x6440,o23x6422,o23x6856])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0029 : Tree := (.leaf
    [o23x6853,o23x6818,o23x6401,o23x6304,o23x6854])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0030 : Tree := (.split [o23x6849, o23x6850, o23x6846,
    o23x6844, o23x6822, o23x6851, o23x6847, o23x6298,
   o23x6335, o23x6336, o23x6299, o23x6493] q23x8f1Part0026 q23x8f1Part0027 q23x8f1Part0028
    q23x8f1Part0029)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0031 : Tree := (.leaf [o23x6855, o23x6817,
   o23x6648, o23x6655, o23x6857])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0032 : Tree := (.leaf
    [o23x6855,o23x6849,o23x6817,o23x6655,o23x6856,o23x6858])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0033 : Tree := (.leaf
    [o23x6855,o23x6849,o23x6817,o23x6648,o23x6655,o23x6859,o23x6857])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0034 : Tree := (.leaf [o23x6849,o23x6648,o23x6655])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0035 : Tree := (.split [o23x6850, o23x6306, o23x6822,
    o23x6851, o23x6312, o23x6303, o23x6805, o23x6847,
   o23x6807, o23x6848, o23x6811, o23x6495, o23x6812, o23x6338] q23x8f1Part0031 q23x8f1Part0032
    q23x8f1Part0033 q23x8f1Part0034)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0036 : Tree := (.leaf [o23x6272, o23x6244,
   o23x6812, o23x6845])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0037 : Tree := (.leaf [o23x6861,o23x6338,o23x6299])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0038 : Tree := (.leaf
    [o23x6822,o23x6655,o23x6812,o23x6845,o23x6338])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0039 : Tree := (.leaf [o23x6272,o23x6710,o23x6861,o23x6238])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0040 : Tree := (.split [o23x6850, o23x6846, o23x6648,
    o23x6844, o23x6818, o23x6401, o23x6312, o23x6860,
   o23x6847, o23x6807, o23x6446, o23x6448, o23x6811, o23x6336] q23x8f1Part0036 q23x8f1Part0037
    q23x8f1Part0038 q23x8f1Part0039)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0041 : Tree := (.split [o23x6282, o23x6284, o23x6816,
    o23x6085, o23x6442, o23x6286, o23x6799, o23x6287,
   o23x6827, o23x6833, o23x6802, o23x6834, o23x6288, o23x6804, o23x6824, o23x6823, o23x6500,
   o23x6289, o23x6806, o23x6835, o23x6290, o23x6808, o23x6345, o23x6291, o23x6836, o23x6837,
   o23x6838, o23x6330, o23x6839, o23x6293, o23x6840, o23x6491, o23x6841, o23x6455, o23x6842,
   o23x6843] q23x8f1Part0025 q23x8f1Part0030 q23x8f1Part0035 q23x8f1Part0040)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0042 : Tree := (.leaf [o23x6625, o23x6706, o23x6808])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0043 : Tree := (.leaf [o23x6625,o23x6808])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0044 : Tree := (.leaf [o23x6310,o23x6808])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0045 : Tree := (.leaf [o23x6625,o23x6808])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0046 : Tree := (.split [o23x6272, o23x6855, o23x6416,
    o23x6306, o23x6087, o23x6091, o23x6813, o23x6869] q23x8f1Part0042 q23x8f1Part0043
    q23x8f1Part0044 q23x8f1Part0045)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0047 : Tree := (.leaf [o23x6272, o23x6416, o23x6087])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0048 : Tree := (.leaf [o23x6849,o23x6442])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0049 : Tree := (.leaf [o23x6849])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0050 : Tree := (.leaf [o23x6442,o23x6087,o23x6871,o23x6569])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0051 : Tree := (.split [o23x6855, o23x6306, o23x6286,
    o23x6287, o23x6310, o23x6835, o23x6291, o23x6338,
   o23x6870, o23x6857] q23x8f1Part0047 q23x8f1Part0048 q23x8f1Part0049 q23x8f1Part0050)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0052 : Tree := (.leaf [o23x6272, o23x6405])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0053 : Tree := (.leaf [o23x6853])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0054 : Tree := (.leaf [o23x6272,o23x6853])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0055 : Tree := (.leaf [o23x6272,o23x6808,o23x6869])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0056 : Tree := (.split [o23x6855, o23x6416, o23x6306,
    o23x6087, o23x6310, o23x6091, o23x6835, o23x6399,
   o23x6813, o23x6857] q23x8f1Part0052 q23x8f1Part0053 q23x8f1Part0054 q23x8f1Part0055)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0057 : Tree := (.leaf [o23x6625,
   o23x6306])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0058 : Tree := (.leaf [o23x6855,o23x6306])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0059 : Tree := (.leaf [o23x6855,o23x6306])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0060 : Tree := (.leaf [o23x6306,o23x6287,o23x6835,o23x6696])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0061 : Tree := (.split [o23x6272, o23x6649, o23x6087,
    o23x6273, o23x6808, o23x6813, o23x6869] q23x8f1Part0057 q23x8f1Part0058 q23x8f1Part0059
    q23x8f1Part0060)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0062 : Tree := (.split [o23x6282, o23x6284, o23x6816,
    o23x6085, o23x6817, o23x6648, o23x6862, o23x6799,
   o23x6822, o23x6274, o23x6800, o23x6801, o23x6833, o23x6802, o23x6401, o23x6863, o23x6288,
   o23x6297, o23x6655, o23x6303, o23x6824, o23x6805, o23x6289, o23x6806, o23x6290, o23x6836,
   o23x6837, o23x6864, o23x6865, o23x6811, o23x6495, o23x6866, o23x6499, o23x6812, o23x6293,
   o23x6845, o23x6157, o23x6867, o23x6106, o23x6868, o23x6455, o23x6842, o23x6309] q23x8f1Part0046
    q23x8f1Part0051 q23x8f1Part0056 q23x8f1Part0061)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0063 : Tree := (.leaf [o23x6832])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0064 : Tree := (.leaf [o23x6832,o23x6238])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0066 : Tree := (.leaf [o23x6832,o23x6238])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0067 : Tree := (.split [o23x6829, o23x6831,
   o23x6805, o23x6289, o23x6806, o23x6244] q23x8f1Part0063 q23x8f1Part0064 q23x8f1Part0065
    q23x8f1Part0066)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0068 : Tree := (.leaf [o23x6757,o23x6806,o23x6244])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0069 : Tree := (.leaf [o23x6757,o23x6878,o23x6806])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0070 : Tree := (.leaf [o23x6806,o23x6244,o23x6336])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0071 : Tree := (.leaf [o23x6757,o23x6244])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0072 : Tree := (.split
    [o23x6829,o23x6846,o23x6289,o23x6446,o23x6562] q23x8f1Part0068 q23x8f1Part0069
    q23x8f1Part0070 q23x8f1Part0071)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0073 : Tree := (.leaf [o23x6829])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0074 : Tree := (.leaf [o23x6710,o23x6846,o23x6860,o23x6448])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0075 : Tree := (.leaf [o23x6280,o23x6835])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0076 : Tree := (.leaf [o23x6829,o23x6846])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0077 : Tree := (.split [o23x6282, o23x6086, o23x6287,
    o23x6805, o23x6289, o23x6806, o23x6706, o23x6696,
   o23x6658, o23x6244, o23x6293] q23x8f1Part0073 q23x8f1Part0074 q23x8f1Part0075
    q23x8f1Part0076)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0079 : Tree := (.leaf [o23x6830])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0080 : Tree := (.leaf [o23x6806])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0081 : Tree := (.leaf [o23x6830])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0082 : Tree := (.split
    [o23x6829,o23x6846,o23x6757,o23x6878,o23x6244,o23x6562,o23x6238] q23x8f1Part0078
    q23x8f1Part0079 q23x8f1Part0080 q23x8f1Part0081)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0083 : Tree := (.split [o23x6272, o23x6191, o23x6816,
    o23x6155, o23x6648, o23x6649, o23x6844, o23x6872,
   o23x6087, o23x6274, o23x6800, o23x6818, o23x6827, o23x6833, o23x6276, o23x6312, o23x6804,
   o23x6823, o23x6807, o23x6808, o23x6281, o23x6809, o23x6873, o23x6277, o23x6874, o23x6838,
   o23x6330, o23x6875, o23x6811, o23x6812, o23x6876, o23x6877] q23x8f1Part0067 q23x8f1Part0072
    q23x8f1Part0077 q23x8f1Part0082)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0084 : Tree := (.split [o23x6245, o23x6246, o23x6247,
    o23x6248, o23x6249, o23x6776, o23x6777,
    o23x6250, o23x6778, o23x6779, o23x6780, o23x6121, o23x6781, o23x6782, o23x6783, o23x6784,
    o23x6251, o23x6252, o23x6253, o23x6785, o23x6195, o23x6786, o23x6256, o23x6257, o23x6787,
    o23x6258, o23x6788, o23x6261, o23x6789, o23x6262, o23x6483, o23x6790, o23x6263, o23x6451,
    o23x6791, o23x6264, o23x6792, o23x6265, o23x6793, o23x6794, o23x6266, o23x6267, o23x6268,
    o23x6269, o23x6270, o23x6400, o23x6795, o23x6796, o23x6271, o23x6797, o23x6798]
    q23x8f1Part0020 q23x8f1Part0041 q23x8f1Part0062 q23x8f1Part0083)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0085 : Tree := (.leaf [o23x6276, o23x6269])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0086 : Tree := (.leaf [o23x6855,o23x6359,o23x6819,o23x6904])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0087 : Tree := (.leaf
    [o23x6855,o23x6819,o23x6904,o23x6905,o23x6261])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0088 : Tree := (.leaf [o23x6906,o23x6907,o23x6261])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0089 : Tree := (.split [o23x6282, o23x6247, o23x6844,
    o23x6248, o23x6249, o23x6851, o23x6827, o23x6833,
   o23x6854, o23x6838, o23x6902, o23x6903] q23x8f1Part0085 q23x8f1Part0086 q23x8f1Part0087
    q23x8f1Part0088)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0090 : Tree := (.leaf [o23x6248, o23x6249, o23x6827,
    o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0091 : Tree := (.leaf [o23x6855])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0092 : Tree := (.leaf [o23x6855,o23x6249,o23x6819])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0093 : Tree := (.leaf [o23x6390,o23x6248,o23x6827,o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0094 : Tree := (.split [o23x6282, o23x6844, o23x6362,
    o23x6359, o23x6363, o23x6833, o23x6904, o23x6906,
   o23x6854, o23x6838] q23x8f1Part0090 q23x8f1Part0091 q23x8f1Part0092 q23x8f1Part0093)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0095 : Tree := (.leaf [o23x6261])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0096 : Tree := (.leaf [o23x6854])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0098 : Tree := (.leaf [o23x6854])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0099 : Tree := (.split [o23x6282, o23x6855, o23x6247,
    o23x6249, o23x6351, o23x6819, o23x6904, o23x6382,
   o23x6908, o23x6451] q23x8f1Part0095 q23x8f1Part0096 q23x8f1Part0097 q23x8f1Part0098)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0100 : Tree := (.leaf [o23x6247,
   o23x6860])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0101 : Tree := (.leaf [o23x6390,o23x6359,o23x6860])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0102 : Tree := (.leaf [o23x6247,o23x6359])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0103 : Tree := (.leaf [o23x6390,o23x6235,o23x6860])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0104 : Tree := (.split [o23x6748, o23x6844, o23x6248,
    o23x6363, o23x6827, o23x6833, o23x6909, o23x6441,
   o23x6371, o23x6906, o23x6910, o23x6556, o23x6854, o23x6902, o23x6411] q23x8f1Part0100
    q23x8f1Part0101 q23x8f1Part0102 q23x8f1Part0103)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0105 : Tree := (.split [o23x6245, o23x6284, o23x6816,
    o23x6442, o23x6897, o23x6780, o23x6802, o23x6834, o23x6393,
   o23x6898, o23x6252, o23x6295, o23x6304, o23x6500, o23x6847, o23x6305, o23x6899, o23x6344,
   o23x6486, o23x6825, o23x6535, o23x6900, o23x6419, o23x6348, o23x6292, o23x6606, o23x6901]
    q23x8f1Part0089 q23x8f1Part0094 q23x8f1Part0099 q23x8f1Part0104)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0107 : Tree := (.leaf [o23x6395])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0108 : Tree := (.leaf [o23x6395])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0109 : Tree := (.leaf [o23x6395])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0110 : Tree := (.split [o23x6284,
   o23x6855, o23x6358, o23x6362, o23x6918, o23x6854, o23x6539] q23x8f1Part0106 q23x8f1Part0107
    q23x8f1Part0108 q23x8f1Part0109)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0111 : Tree := (.leaf [o23x6362])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0112 : Tree := (.leaf [o23x6572])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0113 : Tree := (.leaf [o23x6362])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0114 : Tree := (.leaf [o23x6741])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0115 : Tree := (.split [o23x6284, o23x6855, o23x6358,
    o23x6918, o23x6395, o23x6807, o23x6919, o23x6539,
   o23x6550] q23x8f1Part0111 q23x8f1Part0112 q23x8f1Part0113 q23x8f1Part0114)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0116 : Tree := (.leaf [o23x6854])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0117 : Tree := (.leaf [o23x6807,o23x6379])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0118 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0119 : Tree := (.leaf [o23x6358,o23x6807])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0120 : Tree := (.split [o23x6284, o23x6855, o23x6362,
    o23x6918, o23x6920, o23x6395, o23x6919, o23x6539] q23x8f1Part0116 q23x8f1Part0117
    q23x8f1Part0118 q23x8f1Part0119)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0121 : Tree := (.leaf [o23x6284,o23x6539])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0122 : Tree := (.leaf [o23x6855,o23x6919,o23x6388,o23x6539])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0123 : Tree := (.leaf [o23x6284,o23x6855,o23x6919,o23x6539])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0124 : Tree := (.leaf [o23x6919])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0125 : Tree := (.split
    [o23x6179,o23x6741,o23x6358,o23x6395,o23x6807] q23x8f1Part0121 q23x8f1Part0122
    q23x8f1Part0123 q23x8f1Part0124)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0126 : Tree := (.split [o23x6282, o23x6245, o23x6357,
    o23x6366, o23x6911, o23x6799, o23x6594, o23x6363,
   o23x6818, o23x6310, o23x6833, o23x6912, o23x6913, o23x6904, o23x6914, o23x6289, o23x6243,
   o23x6535, o23x6915, o23x6396, o23x6391, o23x6916, o23x6368, o23x6917] q23x8f1Part0110
    q23x8f1Part0115 q23x8f1Part0120 q23x8f1Part0125)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0127 : Tree := (.leaf [o23x6816])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0130 : Tree := (.leaf [o23x6816])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0131 : Tree := (.split [o23x6245,
   o23x6247, o23x6819, o23x6500, o23x6908, o23x6922] q23x8f1Part0127 q23x8f1Part0128
    q23x8f1Part0129 q23x8f1Part0130)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0132 : Tree := (.leaf [o23x6245, o23x6247, o23x6363,
   o23x6500, o23x6908])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0133 : Tree := (.leaf
    [o23x6245,o23x6363,o23x6918,o23x6920,o23x6395,o23x6919,o23x6908])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0134 : Tree := (.leaf [o23x6247,o23x6821,o23x6925,o23x6908])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0135 : Tree := (.leaf [o23x6245,o23x6363,o23x6920,o23x6395])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0136 : Tree := (.split [o23x6833, o23x6923, o23x6243,
    o23x6924, o23x6922] q23x8f1Part0132 q23x8f1Part0133 q23x8f1Part0134 q23x8f1Part0135)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0137 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0140 : Tree := (.leaf [o23x6245])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0141 : Tree := (.split
    [o23x6247,o23x6821,o23x6500,o23x6925,o23x6908,o23x6924,o23x6922] q23x8f1Part0137
    q23x8f1Part0138 q23x8f1Part0139 q23x8f1Part0140)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0142 : Tree := (.leaf [o23x6247, o23x6819, o23x6908,
   o23x6854])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0143 : Tree := (.leaf [o23x6923,o23x6243,o23x6854])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0144 : Tree := (.leaf [o23x6247,o23x6819,o23x6908])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0145 : Tree := (.leaf [o23x6393,o23x6243,o23x6854,o23x6917])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0146 : Tree := (.split [o23x6245, o23x6363, o23x6833,
    o23x6500, o23x6922] q23x8f1Part0142 q23x8f1Part0143 q23x8f1Part0144 q23x8f1Part0145)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0147 : Tree := (.split [o23x6282, o23x6284, o23x6855,
    o23x6357, o23x6442, o23x6296, o23x6362, o23x6799,
   o23x6359, o23x6594, o23x6778, o23x6343, o23x6310, o23x6780, o23x6802, o23x6912, o23x6364,
   o23x6913, o23x6904, o23x6384, o23x6535, o23x6838, o23x6539, o23x6921] q23x8f1Part0131
    q23x8f1Part0136 q23x8f1Part0141 q23x8f1Part0146)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0148 : Tree := (.leaf [o23x6284, o23x6780, o23x6402,
    o23x6371])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0149 : Tree := (.leaf [o23x6741,o23x6359,o23x6310])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0150 : Tree := (.leaf
    [o23x6284,o23x6741,o23x6359,o23x6310,o23x6780])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0151 : Tree := (.leaf [o23x6180,o23x6741,o23x6402])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0152 : Tree := (.split [o23x6816, o23x6248, o23x6827,
   o23x6802, o23x6783, o23x6235, o23x6253, o23x6860, o23x6910, o23x6419, o23x6606, o23x6902]
    q23x8f1Part0148 q23x8f1Part0149 q23x8f1Part0150 q23x8f1Part0151)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0153 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0154 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0155 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0156 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0157 : Tree := (.split [o23x6179, o23x6741, o23x6366,
    o23x6594, o23x6225, o23x6395, o23x6910, o23x6396,
   o23x6368, o23x6928] q23x8f1Part0153 q23x8f1Part0154 q23x8f1Part0155 q23x8f1Part0156)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0158 : Tree := (.leaf [o23x6816,
   o23x6248, o23x6827, o23x6780, o23x6235, o23x6910, o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0159 : Tree := (.leaf [o23x6780,o23x6395,o23x6539])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0160 : Tree := (.leaf [o23x6855,o23x6780,o23x6539])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0161 : Tree := (.leaf
    [o23x6248,o23x6827,o23x6235,o23x6860,o23x6910,o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0162 : Tree := (.split [o23x6284, o23x6366, o23x6594,
    o23x6310, o23x6918, o23x6904, o23x6368] q23x8f1Part0158 q23x8f1Part0159 q23x8f1Part0160
    q23x8f1Part0161)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0163 : Tree := (.leaf [o23x6816, o23x6180, o23x6711,
   o23x6572])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0164 : Tree := (.leaf [o23x6180,o23x6366])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0165 : Tree := (.leaf [o23x6179,o23x6816,o23x6366,o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0166 : Tree := (.leaf [o23x6816,o23x6180,o23x6760,o23x6711])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0167 : Tree := (.split [o23x6741, o23x6248, o23x6594,
    o23x6827, o23x6236, o23x6235, o23x6253, o23x6860,
   o23x6910, o23x6396, o23x6241, o23x6368, o23x6928] q23x8f1Part0163 q23x8f1Part0164
    q23x8f1Part0165 q23x8f1Part0166)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0168 : Tree := (.split [o23x6282, o23x6245, o23x6357,
    o23x6390, o23x6844, o23x6442, o23x6358, o23x6296,
   o23x6818, o23x6833, o23x6909, o23x6912, o23x6295, o23x6847, o23x6807, o23x6344, o23x6501,
   o23x6900, o23x6926, o23x6556, o23x6854, o23x6927] q23x8f1Part0152 q23x8f1Part0157
    q23x8f1Part0162 q23x8f1Part0167)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0169 : Tree := (.split [o23x6853, o23x6318, o23x6319,
    o23x6850, o23x6879, o23x6846, o23x6776, o23x6286,
   o23x6880, o23x6822, o23x6881, o23x6274, o23x6287, o23x6779, o23x6320, o23x6288, o23x6882,
   o23x6883, o23x6322, o23x6784, o23x6823, o23x6835, o23x6290, o23x6884, o23x6836, o23x6885,
   o23x6886, o23x6323, o23x6324, o23x6887, o23x6327, o23x6888, o23x6328, o23x6889, o23x6875,
   o23x6890, o23x6891, o23x6332, o23x6294, o23x6892, o23x6335, o23x6336, o23x6893, o23x6337,
   o23x6338, o23x6894, o23x6895, o23x6339, o23x6299, o23x6268, o23x6342, o23x6896] q23x8f1Part0105
    q23x8f1Part0126 q23x8f1Part0147 q23x8f1Part0168)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0170 : Tree := (.leaf [o23x6245, o23x6648, o23x6091,
    o23x6257])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0171 : Tree := (.leaf [o23x6245,o23x6645,o23x6938,o23x6257])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0172 : Tree := (.leaf [o23x6938,o23x6648])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0173 : Tree := (.leaf [o23x6245,o23x6648,o23x6257,o23x6866])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0174 : Tree := (.split [o23x6416, o23x6650, o23x6249,
    o23x6862,
   o23x6934, o23x6783, o23x6251, o23x6655, o23x6935, o23x6499, o23x6438, o23x6483, o23x6936,
   o23x6937] q23x8f1Part0170 q23x8f1Part0171 q23x8f1Part0172 q23x8f1Part0173)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0175 : Tree := (.leaf [o23x6249,
   o23x6862, o23x6251, o23x6655, o23x6257, o23x6483])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0176 : Tree := (.leaf [o23x6319,o23x6442,o23x6924])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0177 : Tree := (.leaf [o23x6442,o23x6655,o23x6924])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0178 : Tree := (.leaf
    [o23x6245,o23x6442,o23x6249,o23x6862,o23x6655,o23x6257,o23x6483])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0179 : Tree := (.split [o23x6850, o23x6938, o23x6407,
    o23x6880, o23x6934, o23x6382, o23x6935] q23x8f1Part0175 q23x8f1Part0176 q23x8f1Part0177
    q23x8f1Part0178)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0184 : Tree := (.split [o23x6645, o23x6938, o23x6416,
    o23x6862, o23x6934, o23x6655, o23x6935, o23x6438,
   o23x6483, o23x6937] q23x8f1Part0180 q23x8f1Part0181 q23x8f1Part0182 q23x8f1Part0183)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0185 : Tree := (.leaf [o23x6416, o23x6648, o23x6807])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0186 : Tree := (.leaf
    [o23x6850,o23x6416,o23x6442,o23x6880,o23x6939])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0187 : Tree := (.leaf [o23x6416,o23x6880,o23x6939])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0188 : Tree := (.leaf [o23x6850,o23x6442,o23x6804,o23x6807])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0189 : Tree := (.split [o23x6245, o23x6296, o23x6249,
    o23x6862, o23x6783, o23x6251, o23x6655, o23x6253,
   o23x6257, o23x6483, o23x6856, o23x6858] q23x8f1Part0185 q23x8f1Part0186 q23x8f1Part0187
    q23x8f1Part0188)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0190 : Tree := (.split [o23x6853, o23x6816, o23x6817,
    o23x6246, o23x6821, o23x6248, o23x6250, o23x6780, o23x6932,
   o23x6802, o23x6401, o23x6782, o23x6402, o23x6784, o23x6289, o23x6384, o23x6451, o23x6933,
   o23x6106, o23x6269, o23x6857, o23x6309] q23x8f1Part0174 q23x8f1Part0179 q23x8f1Part0184
    q23x8f1Part0189)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0191 : Tree := (.leaf [o23x6942, o23x6785, o23x6586,
    o23x6269])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0192 : Tree := (.leaf [o23x6846,o23x6425,o23x6294])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0193 : Tree := (.leaf [o23x6423,o23x6942,o23x6269])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0194 : Tree := (.leaf [o23x6846,o23x6425,o23x6294,o23x6269])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0195 : Tree := (.split [o23x6816,
   o23x6248, o23x6941, o23x6835, o23x6323] q23x8f1Part0191 q23x8f1Part0192 q23x8f1Part0193
    q23x8f1Part0194)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0196 : Tree := (.leaf [o23x6816])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0197 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0198 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0200 : Tree := (.split
    [o23x6357,o23x6846,o23x6835,o23x6943,o23x6323,o23x6539,o23x6337] q23x8f1Part0196
    q23x8f1Part0197 q23x8f1Part0198 q23x8f1Part0199)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0201 : Tree := (.leaf [o23x6816, o23x6941, o23x6944,
   o23x6160])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0202 : Tree := (.leaf [o23x6357,o23x6846,o23x6943,o23x6337])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0203 : Tree := (.leaf
    [o23x6816,o23x6425,o23x6407,o23x6944,o23x6160,o23x6943,o23x6492])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0204 : Tree := (.leaf
    [o23x6816,o23x6846,o23x6425,o23x6835,o23x6943])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0205 : Tree := (.split [o23x6248, o23x6423, o23x6942,
    o23x6323, o23x6539] q23x8f1Part0201 q23x8f1Part0202 q23x8f1Part0203 q23x8f1Part0204)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0206 : Tree := (.leaf [o23x6245])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0209 : Tree := (.leaf [o23x6245])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0210 : Tree := (.split
    [o23x6816,o23x6846,o23x6425,o23x6835,o23x6323,o23x6294] q23x8f1Part0206 q23x8f1Part0207
    q23x8f1Part0208 q23x8f1Part0209)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0211 : Tree := (.split [o23x6853, o23x6319, o23x6850,
    o23x6821, o23x6442, o23x6296, o23x6286, o23x6799,
   o23x6880, o23x6343, o23x6939, o23x6831, o23x6780, o23x6802, o23x6934, o23x6912, o23x6417,
   o23x6382, o23x6383, o23x6384, o23x6404, o23x6924, o23x6940, o23x6268] q23x8f1Part0195
    q23x8f1Part0200 q23x8f1Part0205 q23x8f1Part0210)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0212 : Tree := (.leaf [o23x6946])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0213 : Tree := (.leaf [o23x6319,o23x6850,o23x6924,o23x6492])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0214 : Tree := (.leaf [o23x6319,o23x6924,o23x6946,o23x6947])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0215 : Tree := (.leaf [o23x6850,o23x6924])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0216 : Tree := (.split [o23x6645,
   o23x6416, o23x6932, o23x6402, o23x6944] q23x8f1Part0212 q23x8f1Part0213 q23x8f1Part0214
    q23x8f1Part0215)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0217 : Tree := (.leaf [o23x6932, o23x6402])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0218 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0219 : Tree := (.leaf [o23x6402,o23x6948])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0220 : Tree := (.leaf [o23x6269])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0221 : Tree := (.split [o23x6319, o23x6850, o23x6407,
    o23x6831, o23x6944, o23x6160, o23x6924, o23x6492] q23x8f1Part0217 q23x8f1Part0218
    q23x8f1Part0219 q23x8f1Part0220)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0222 : Tree := (.leaf [o23x6416])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0223 : Tree := (.leaf [o23x6831])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0224 : Tree := (.leaf [o23x6866])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0225 : Tree := (.leaf [o23x6831])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0226 : Tree := (.split [o23x6319, o23x6850, o23x6407,
    o23x6932, o23x6402, o23x6944, o23x6949, o23x6924,
   o23x6946] q23x8f1Part0222 q23x8f1Part0223 q23x8f1Part0224 q23x8f1Part0225)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0227 : Tree := (.leaf [o23x6944])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0228 : Tree := (.leaf [o23x6944])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0229 : Tree := (.leaf [o23x6944])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0230 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0231 : Tree := (.split
    [o23x6319,o23x6850,o23x6407,o23x6831,o23x6932,o23x6924,o23x6269] q23x8f1Part0227
    q23x8f1Part0228 q23x8f1Part0229 q23x8f1Part0230)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0232 : Tree := (.split [o23x6853, o23x6816, o23x6938,
    o23x6821, o23x6248, o23x6880, o23x6343, o23x6275,
   o23x6941, o23x6401, o23x6934, o23x6417, o23x6382, o23x6942, o23x6847, o23x6383, o23x6384,
   o23x6935, o23x6586, o23x6618, o23x6940, o23x6428, o23x6945, o23x6937] q23x8f1Part0216
    q23x8f1Part0221 q23x8f1Part0226 q23x8f1Part0231)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0233 : Tree := (.leaf [o23x6817, o23x6251, o23x6655])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0234 : Tree := (.leaf [o23x6846,o23x6939])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0235 : Tree := (.leaf [o23x6817,o23x6939,o23x6251])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0236 : Tree := (.leaf [o23x6846,o23x6251])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0237 : Tree := (.split [o23x6085, o23x6246, o23x6248,
    o23x6249, o23x6777, o23x6250, o23x6833,
   o23x6941, o23x6804, o23x6403, o23x6257, o23x6859, o23x6483, o23x6268, o23x6269, o23x6857]
    q23x8f1Part0233 q23x8f1Part0234 q23x8f1Part0235 q23x8f1Part0236)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0238 : Tree := (.leaf [o23x6269])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0239 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0240 : Tree := (.leaf [o23x6269])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0241 : Tree := (.leaf [o23x6952])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0242 : Tree := (.split [o23x6853, o23x6319, o23x6846,
    o23x6425, o23x6951, o23x6827, o23x6904, o23x6382,
   o23x6900, o23x6294] q23x8f1Part0238 q23x8f1Part0239 q23x8f1Part0240 q23x8f1Part0241)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0243 : Tree := (.leaf [o23x6817, o23x6249, o23x6833,
    o23x6257])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0244 : Tree := (.leaf [o23x6319,o23x6425,o23x6827])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0245 : Tree := (.leaf [o23x6319])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0246 : Tree := (.leaf [o23x6249,o23x6827,o23x6833,o23x6257])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0247 : Tree := (.split [o23x6853, o23x6246, o23x6248,
    o23x6939, o23x6831, o23x6941, o23x6382, o23x6403,
   o23x6268, o23x6269] q23x8f1Part0243 q23x8f1Part0244 q23x8f1Part0245 q23x8f1Part0246)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0248 : Tree := (.leaf [o23x6403, o23x6952, o23x6422])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0249 : Tree := (.leaf
    [o23x6319,o23x6425,o23x6382,o23x6953,o23x6952])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0250 : Tree := (.leaf [o23x6319,o23x6425,o23x6939,o23x6382])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0251 : Tree := (.leaf [o23x6872,o23x6854])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0252 : Tree := (.split [o23x6853, o23x6246, o23x6846,
    o23x6248, o23x6249, o23x6827, o23x6833, o23x6320,
   o23x6324, o23x6257, o23x6268, o23x6269] q23x8f1Part0248 q23x8f1Part0249 q23x8f1Part0250
    q23x8f1Part0251)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0253 : Tree := (.split [o23x6245, o23x6816, o23x6850,
    o23x6442, o23x6296, o23x6287, o23x6780, o23x6430,
   o23x6782, o23x6322, o23x6803, o23x6784, o23x6303, o23x6823, o23x6289, o23x6806, o23x6835,
   o23x6785, o23x6848, o23x6345, o23x6348, o23x6451, o23x6940, o23x6901, o23x6856, o23x6858,
   o23x6950] q23x8f1Part0237 q23x8f1Part0242 q23x8f1Part0247 q23x8f1Part0252)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0254 : Tree := (.split [o23x6282, o23x6284, o23x6855,
    o23x6849, o23x6247, o23x6306, o23x6301, o23x6822,
   o23x6274, o23x6851, o23x6778, o23x6310, o23x6397, o23x6834, o23x6288, o23x6882, o23x6297,
   o23x6398, o23x6883, o23x6252, o23x6295, o23x6500, o23x6899, o23x6290, o23x6836, o23x6925,
   o23x6908, o23x6347, o23x6399, o23x6887, o23x6837, o23x6929, o23x6930, o23x6325, o23x6838,
   o23x6839, o23x6931, o23x6293, o23x6840, o23x6922, o23x6481, o23x6263, o23x6335, o23x6903,
   o23x6338, o23x6870, o23x6493, o23x6455, o23x6400, o23x6842, o23x6795, o23x6341] q23x8f1Part0190
    q23x8f1Part0211 q23x8f1Part0232 q23x8f1Part0253)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0255 : Tree := (.leaf [o23x6244])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0256 : Tree := (.leaf [o23x6304])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0257 : Tree := (.leaf [o23x6244])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0258 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0259 : Tree := (.split [o23x6272, o23x6247, o23x6087,
    o23x6312,
   o23x6874, o23x6793, o23x6830] q23x8f1Part0255 q23x8f1Part0256 q23x8f1Part0257
    q23x8f1Part0258)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0260 : Tree := (.leaf [o23x6272, o23x6247])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0261 : Tree := (.leaf [o23x6965,o23x6500])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0262 : Tree := (.leaf [o23x6191,o23x6247,o23x6251,o23x6966])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0263 : Tree := (.leaf [o23x6272])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0264 : Tree := (.split [o23x6853, o23x6703, o23x6834,
    o23x6184, o23x6304, o23x6461, o23x6847, o23x6119,
   o23x6098, o23x6830, o23x6896] q23x8f1Part0260 q23x8f1Part0261 q23x8f1Part0262
    q23x8f1Part0263)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0265 : Tree := (.leaf [o23x6087,o23x6830])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0266 : Tree := (.leaf [o23x6853,o23x6304,o23x6837,o23x6874])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0267 : Tree := (.leaf [o23x6087,o23x6312,o23x6304])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0268 : Tree := (.leaf [o23x6853,o23x6087,o23x6304,o23x6874])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0269 : Tree := (.split
    [o23x6272,o23x6247,o23x6847,o23x6809,o23x6793] q23x8f1Part0265 q23x8f1Part0266
    q23x8f1Part0267 q23x8f1Part0268)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0270 : Tree := (.leaf [o23x6874,o23x6472])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0271 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0272 : Tree := (.leaf [o23x6874,o23x6472])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0273 : Tree := (.leaf [o23x6472])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0274 : Tree := (.split
    [o23x6272,o23x6362,o23x6304,o23x6461,o23x6830] q23x8f1Part0270 q23x8f1Part0271
    q23x8f1Part0272 q23x8f1Part0273)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0275 : Tree := (.split [o23x6829,
   o23x6245, o23x6710, o23x6155, o23x6246, o23x6180, o23x6649, o23x6248, o23x6872, o23x6249,
   o23x6757, o23x6276, o23x6401, o23x6445, o23x6882, o23x6402, o23x6252, o23x6371, o23x6878,
   o23x6195, o23x6446, o23x6820, o23x6254, o23x6277, o23x6238, o23x6877, o23x6453, o23x6268,
   o23x6579, o23x6964, o23x6455, o23x6427] q23x8f1Part0259 q23x8f1Part0264 q23x8f1Part0269
    q23x8f1Part0274)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0276 : Tree := (.leaf [o23x6879,
   o23x6834, o23x6500, o23x6098])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0277 : Tree := (.leaf [o23x6319,o23x6879])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0278 : Tree := (.leaf [o23x6319,o23x6879])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0279 : Tree := (.leaf [o23x6165,o23x6879])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0280 : Tree := (.split [o23x6829, o23x6155, o23x6757,
    o23x6749, o23x6254, o23x6460, o23x6224] q23x8f1Part0276 q23x8f1Part0277 q23x8f1Part0278
    q23x8f1Part0279)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0281 : Tree := (.leaf [o23x6829, o23x6254, o23x6224])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0282 : Tree := (.leaf [o23x6829,o23x6282])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0283 : Tree := (.leaf [o23x6282])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0284 : Tree := (.leaf [o23x6829,o23x6747])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0285 : Tree := (.split [o23x6319, o23x6879, o23x6741,
    o23x6880, o23x6757, o23x6760, o23x6500, o23x6556,
   o23x6892, o23x6460] q23x8f1Part0281 q23x8f1Part0282 q23x8f1Part0283 q23x8f1Part0284)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0286 : Tree := (.leaf [o23x6757, o23x6780, o23x6459,
    o23x6861])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0287 : Tree := (.leaf [o23x6318])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0288 : Tree := (.leaf [o23x6318,o23x6780])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0289 : Tree := (.leaf [o23x6829,o23x6741,o23x6757])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0290 : Tree := (.split [o23x6319, o23x6879, o23x6880,
    o23x6778, o23x6834, o23x6500, o23x6836, o23x6556,
   o23x6889, o23x6792] q23x8f1Part0286 q23x8f1Part0287 q23x8f1Part0288 q23x8f1Part0289)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0291 : Tree := (.leaf [o23x6165, o23x6254])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0292 : Tree := (.leaf [o23x6880,o23x6254])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0293 : Tree := (.leaf [o23x6165,o23x6254])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0294 : Tree := (.leaf [o23x6165,o23x6184,o23x6254])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0295 : Tree := (.split [o23x6829, o23x6319, o23x6879,
    o23x6741, o23x6757, o23x6760, o23x6460, o23x6224] q23x8f1Part0291 q23x8f1Part0292
    q23x8f1Part0293 q23x8f1Part0294)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0296 : Tree := (.split [o23x6853, o23x6245, o23x6748,
    o23x6850, o23x6180, o23x6390, o23x6248, o23x6296,
   o23x6307, o23x6822, o23x6881, o23x6394, o23x6818, o23x6225, o23x6343, o23x6445, o23x6288,
   o23x6882, o23x6883, o23x6898, o23x6439, o23x6235, o23x6304, o23x6461, o23x6847, o23x6711,
   o23x6967, o23x6926, o23x6328, o23x6927, o23x6875, o23x6292, o23x6968, o23x6433, o23x6336,
   o23x6221, o23x6969, o23x6572, o23x6970, o23x6971, o23x6579, o23x6608, o23x6896] q23x8f1Part0280
    q23x8f1Part0285 q23x8f1Part0290 q23x8f1Part0295)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0297 : Tree := (.leaf [o23x6829, o23x6191, o23x6874,
    o23x6569])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0298 : Tree := (.leaf
    [o23x6288,o23x6235,o23x6836,o23x6453,o23x6797])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0299 : Tree := (.leaf [o23x6836,o23x6839,o23x6569])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0300 : Tree := (.leaf [o23x6829,o23x6830,o23x6453,o23x6608])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0301 : Tree := (.split [o23x6284, o23x6246, o23x6180,
    o23x6247, o23x6818, o23x6401,
   o23x6402, o23x6251, o23x6878, o23x6289, o23x6809, o23x6837, o23x6579, o23x6966] q23x8f1Part0297
    q23x8f1Part0298 q23x8f1Part0299 q23x8f1Part0300)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0302 : Tree := (.leaf [o23x6318,
   o23x6180, o23x6235])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0303 : Tree := (.leaf
    [o23x6318,o23x6319,o23x6180,o23x6390,o23x6235,o23x6556,o23x6411])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0304 : Tree := (.leaf
    [o23x6318,o23x6319,o23x6390,o23x6235,o23x6419,o23x6606])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0305 : Tree := (.leaf
    [o23x6319,o23x6180,o23x6390,o23x6235,o23x6556])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0306 : Tree := (.split [o23x6284, o23x6879, o23x6320,
    o23x6288, o23x6402, o23x6898, o23x6878, o23x6289,
   o23x6461, o23x6486, o23x6836, o23x6967, o23x6890, o23x6971, o23x6579] q23x8f1Part0302
    q23x8f1Part0303 q23x8f1Part0304 q23x8f1Part0305)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0307 : Tree := (.leaf [o23x6282, o23x6818, o23x6401,
    o23x6806,
   o23x6269])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0308 : Tree := (.leaf
    [o23x6319,o23x6402,o23x6898,o23x6806,o23x6461,o23x6419,o23x6907,o23x6973])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0309 : Tree := (.leaf [o23x6282,o23x6898,o23x6806,o23x6269])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0310 : Tree := (.leaf
    [o23x6818,o23x6401,o23x6445,o23x6402,o23x6898,o23x6878,o23x6356])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0311 : Tree := (.split [o23x6318, o23x6284, o23x6246,
    o23x6247, o23x6320, o23x6288, o23x6289, o23x6887,
   o23x6837, o23x6890, o23x6839, o23x6797] q23x8f1Part0307 q23x8f1Part0308 q23x8f1Part0309
    q23x8f1Part0310)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0312 : Tree := (.leaf [o23x6703, o23x6247, o23x6289,
    o23x6119,
   o23x6486, o23x6837])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0313 : Tree := (.leaf [o23x6703,o23x6390,o23x6288,o23x6289])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0314 : Tree := (.leaf
    [o23x6247,o23x6288,o23x6289,o23x6486,o23x6836,o23x6837,o23x6966])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0315 : Tree := (.leaf [o23x6703,o23x6288,o23x6119])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0316 : Tree := (.split [o23x6829, o23x6246, o23x6180,
    o23x6401, o23x6402, o23x6235, o23x6878, o23x6461,
   o23x6830, o23x6453, o23x6579, o23x6608] q23x8f1Part0312 q23x8f1Part0313 q23x8f1Part0314
    q23x8f1Part0315)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0317 : Tree := (.split [o23x6853, o23x6245, o23x6748,
    o23x6850, o23x6248, o23x6296, o23x6249, o23x6822,
   o23x6287, o23x6778, o23x6343, o23x6780, o23x6834, o23x6883, o23x6439, o23x6252, o23x6371,
   o23x6304, o23x6500, o23x6835, o23x6847, o23x6825, o23x6254, o23x6972, o23x6787, o23x6582,
   o23x6328, o23x6875, o23x6292, o23x6449, o23x6336, o23x6792, o23x6299, o23x6268, o23x6964,
   o23x6342, o23x6896] q23x8f1Part0301 q23x8f1Part0306 q23x8f1Part0311 q23x8f1Part0316)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0318 : Tree := (.leaf [o23x6272, o23x6362, o23x6472])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0319 : Tree := (.leaf [o23x6165,o23x6245,o23x6390,o23x6425])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0320 : Tree := (.leaf [o23x6272])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0321 : Tree := (.leaf [o23x6272,o23x6165,o23x6244])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0322 : Tree := (.split [o23x6965, o23x6249, o23x6401,
    o23x6820, o23x6977, o23x6715,
   o23x6189, o23x6456, o23x6978] q23x8f1Part0318 q23x8f1Part0319 q23x8f1Part0320
    q23x8f1Part0321)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0323 : Tree := (.leaf [o23x6853, o23x6281, o23x6977])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0324 : Tree := (.leaf [o23x6853,o23x6879,o23x6741,o23x6896])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0325 : Tree := (.leaf [o23x6853,o23x6741,o23x6896])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0326 : Tree := (.leaf [o23x6741,o23x6979,o23x6820,o23x6281])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0327 : Tree := (.split [o23x6165, o23x6245, o23x6357,
    o23x6390, o23x6288, o23x6184, o23x6439, o23x6554,
   o23x6345, o23x6361] q23x8f1Part0323 q23x8f1Part0324 q23x8f1Part0325 q23x8f1Part0326)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0328 : Tree := (.leaf [o23x6965, o23x6252,
   o23x6978])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0329 : Tree := (.leaf [o23x6165,o23x6425,o23x6288])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0330 : Tree := (.leaf [o23x6390,o23x6288,o23x6898])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0331 : Tree := (.leaf [o23x6965,o23x6165,o23x6425,o23x6977])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0332 : Tree := (.split [o23x6853, o23x6245, o23x6401,
    o23x6184, o23x6964, o23x6896] q23x8f1Part0328 q23x8f1Part0329 q23x8f1Part0330
    q23x8f1Part0331)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0333 : Tree := (.leaf [o23x6980])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0334 : Tree := (.leaf [o23x6357])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0335 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0336 : Tree := (.leaf [o23x6980])
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0337 : Tree := (.split [o23x6965, o23x6165, o23x6245,
    o23x6390, o23x6425, o23x6401, o23x6820, o23x6281,
   o23x6977, o23x6715, o23x6189, o23x6978] q23x8f1Part0333 q23x8f1Part0334 q23x8f1Part0335
    q23x8f1Part0336)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0338 : Tree := (.split [o23x6829, o23x6710, o23x6155,
    o23x6703, o23x6180, o23x6296, o23x6307, o23x6343,
   o23x6757, o23x6445, o23x6749, o23x6882, o23x6402, o23x6371, o23x6878, o23x6304, o23x6461,
   o23x6847, o23x6305, o23x6360, o23x6446, o23x6119, o23x6098, o23x6254, o23x6217, o23x6974,
   o23x6975, o23x6744, o23x6877, o23x6830, o23x6453, o23x6460, o23x6971, o23x6579, o23x6843,
   o23x6976, o23x6421] q23x8f1Part0322 q23x8f1Part0327 q23x8f1Part0332 q23x8f1Part0337)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0339 : Tree := (.split [o23x6816, o23x6846, o23x6844,
    o23x6442, o23x6954, o23x6301, o23x6286, o23x6240,
   o23x6827, o23x6397, o23x6833, o23x6909, o23x6441, o23x6393, o23x6783, o23x6253, o23x6860,
   o23x6295, o23x6823, o23x6344, o23x6316, o23x6873, o23x6291, o23x6955, o23x6208, o23x6885,
   o23x6910, o23x6533, o23x6900, o23x6444, o23x6562, o23x6956, o23x6327, o23x6888, o23x6957,
   o23x6854, o23x6838, o23x6958, o23x6959, o23x6262, o23x6298, o23x6960, o23x6621, o23x6961,
   o23x6902, o23x6410, o23x6952, o23x6300, o23x6962, o23x6963, o23x6798] q23x8f1Part0275
    q23x8f1Part0296 q23x8f1Part0317 q23x8f1Part0338)
/-- Generated certificate helper. -/
noncomputable def q23x8f1Part0340 : Tree := (.split [] q23x8f1Part0084 q23x8f1Part0169
    q23x8f1Part0254 q23x8f1Part0339)

/-- Generated certificate tree. -/
noncomputable def q23x8f1 : Tree := q23x8f1Part0340
theorem okq23x8f1 : (covered 23 dirs23 (4, 0, 4) (-1, 0, 0) (0, 1, 1) q23x8f1 |||
  (sunMask% [
      "8020004z274/232z10/1z12/248z39/a0008z66/22z22/8048z64/8z108/80310022z24/4z295/",
      "1z21/8z44/1010800000008z11/8z15/4z32/8z188/984z11/1331000000198z10/98d06340000",
      "0023405000000002z43/84z66/28800000001z22/8z36/cz14/4z30/2008z19/85z23/20000220",
      "8z30/18z12/2000000004z12/208z38/101z12/4200001z144/208z53/4z13/2420008z18/az13",
      "/6z12/202002300004000102000408z14/8z74/2z112/4z48/18z22/8z30/20008z198/4z208/2",
      "z409/8z218/32z38/881z11/a44024004010000032z62/4z142/3100000018z50/2z130/400040",
      "4z554/2000001z695/3004z300/1810001000000004080004z13/1z91/4z69/4z10/81z12/4000",
      "004z54/1008z35/4z92/8100800008z10/402z22/4z218/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
