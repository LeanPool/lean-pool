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


/-- Subdivision tree `q23x8f3` for the tripleq23x8face3 case. -/
noncomputable def q23x8f3_part_0000 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0001 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0002 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0003 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0004 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0005 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0006 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0007 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0008 : Tree := (.leaf
    [o23x6245,o23x6249,o23x6484,o23x6253,o23x6746])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0009 : Tree := (.split [o23x6165, o23x6180, o23x6197,
    o23x6911, o23x6757, o23x6236, o23x6211, o23x6808,
   o23x6848, o23x6119, o23x6730, o23x6535, o23x6885, o23x6234, o23x7063, o23x7064, o23x6980,
   o23x7065, o23x6962, o23x6978, o23x6342] q23x8f3_part_0005 q23x8f3_part_0006 q23x8f3_part_0007
    q23x8f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0010 : Tree := (.split [o23x6280, o23x6357, o23x6844,
    o23x6143, o23x6872, o23x6918, o23x6320, o23x6704,
   o23x7054, o23x6774, o23x6729, o23x6439, o23x6760, o23x6712, o23x6360, o23x7055, o23x6226,
   o23x6559, o23x6141, o23x6281, o23x6361, o23x6239, o23x6886, o23x6665, o23x6915, o23x7056,
   o23x7057, o23x6543, o23x7058, o23x6354, o23x6550, o23x7059, o23x6462, o23x7060, o23x6572,
   o23x7061, o23x7062, o23x6117] q23x8f3_part_0002 q23x8f3_part_0003 q23x8f3_part_0004
    q23x8f3_part_0009)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0011 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0012 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0013 : Tree := (.leaf [o23x6360,o23x6886])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0014 : Tree := (.leaf [o23x6954,o23x6878,o23x6734,o23x6266])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0015 : Tree := (.split [o23x6155, o23x6647, o23x6686,
    o23x6699, o23x6704,
   o23x6125, o23x6729, o23x6743, o23x7006, o23x6141, o23x6873, o23x6115, o23x6723, o23x6237,
   o23x6725, o23x6726, o23x6727] q23x8f3_part_0011 q23x8f3_part_0012 q23x8f3_part_0013
    q23x8f3_part_0014)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0016 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0017 : Tree := (.leaf [o23x6846, o23x6704, o23x6743,
    o23x6873, o23x7045, o23x6723, o23x6266])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0018 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0019 : Tree := (.leaf
    [o23x6245,o23x6846,o23x6704,o23x6848,o23x6622,o23x6266])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0020 : Tree := (.leaf
    [o23x6245,o23x6846,o23x6848,o23x6873,o23x7068,o23x6266])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0021 : Tree := (.split [o23x6357, o23x6911, o23x6249,
    o23x6918, o23x6125, o23x6729, o23x6484, o23x7006,
   o23x6360, o23x6141, o23x6972, o23x6886, o23x6975, o23x6543, o23x7067, o23x7065, o23x6962]
    q23x8f3_part_0017 q23x8f3_part_0018 q23x8f3_part_0019 q23x8f3_part_0020)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0022 : Tree := (.leaf [o23x6965, o23x6704,
   o23x6125, o23x6878, o23x6141, o23x6723])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0023 : Tree := (.leaf
    [o23x6704,o23x6125,o23x6360,o23x6141,o23x6723,o23x6962])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0024 : Tree := (.leaf [o23x6965, o23x6882, o23x6878,
    o23x6807, o23x6360, o23x6848, o23x6141, o23x7068,
   o23x7065, o23x6579])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0025 : Tree := (.leaf
    [o23x6965,o23x6445,o23x6704,o23x6882,o23x6878,o23x6360,o23x7068,o23x6723,o23x7065])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0026 : Tree := (.split [o23x6357, o23x6647, o23x6846,
    o23x6911, o23x6484, o23x7006, o23x6873, o23x6972,
   o23x6886, o23x6975, o23x7045, o23x6237, o23x6266, o23x6728] q23x8f3_part_0022 q23x8f3_part_0023
    q23x8f3_part_0024 q23x8f3_part_0025)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0027 : Tree := (.split [o23x6165, o23x6280, o23x6180,
    o23x6197, o23x6844, o23x6358, o23x6062, o23x6757,
   o23x6236, o23x6320, o23x6211, o23x6742, o23x6439, o23x6760, o23x7066, o23x6096, o23x6808,
   o23x6226, o23x6214, o23x6559, o23x6119, o23x6281, o23x6730, o23x6746, o23x6361, o23x6239,
   o23x6885, o23x7063, o23x7064, o23x7058, o23x6980, o23x6462, o23x6969, o23x6460, o23x6082,
   o23x6107, o23x6978, o23x6342] q23x8f3_part_0015 q23x8f3_part_0016 q23x8f3_part_0021
    q23x8f3_part_0026)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0028 : Tree := (.split [o23x6829, o23x6703, o23x6979,
    o23x6181, o23x6627, o23x6775, o23x6521,
    o23x6759, o23x6522, o23x7049, o23x6235, o23x6114, o23x6243, o23x6906, o23x7050, o23x6212,
    o23x6756, o23x6523, o23x6524, o23x7051, o23x6525, o23x6069, o23x6146, o23x6457, o23x6528,
    o23x7052, o23x6832, o23x6238, o23x6529, o23x6221, o23x6753, o23x6737, o23x6147, o23x6682,
    o23x6767, o23x6223, o23x6708, o23x6976, o23x6709, o23x7053] q23x8f3_part_0000 q23x8f3_part_0001
    q23x8f3_part_0010 q23x8f3_part_0027)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0029 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0030 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0031 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0032 : Tree := (.leaf
    [o23x6755,o23x6319,o23x6290,o23x6214,o23x6921,o23x6969,o23x6340])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0033 : Tree := (.leaf
    [o23x6979,o23x6281,o23x6560,o23x7052,o23x6264,o23x6969])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0034 : Tree := (.split [o23x6829, o23x6165, o23x6296,
    o23x6577, o23x6760, o23x7050, o23x6769, o23x6713, o23x6239,
   o23x7058, o23x6544, o23x6415, o23x6737] q23x8f3_part_0030 q23x8f3_part_0031 q23x8f3_part_0032
    q23x8f3_part_0033)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0035 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0036 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0037 : Tree := (.leaf [o23x6310,o23x6969])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0038 : Tree := (.leaf [o23x6969])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0039 : Tree := (.split [o23x6755, o23x6209, o23x6319,
    o23x6951, o23x6210, o23x6290, o23x7082, o23x6214,
   o23x6921, o23x7083, o23x6340] q23x8f3_part_0035 q23x8f3_part_0036 q23x8f3_part_0037
    q23x8f3_part_0038)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0040 : Tree := (.leaf [o23x6209, o23x6165, o23x6135])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0041 : Tree := (.leaf [o23x6755,o23x6209,o23x6310])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0042 : Tree := (.leaf
    [o23x6853,o23x6846,o23x6881,o23x6225,o23x6310])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0043 : Tree := (.leaf [o23x6209,o23x6165,o23x6310])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0044 : Tree := (.split [o23x6282, o23x6849, o23x6319,
    o23x6879, o23x7084, o23x6366, o23x6296, o23x6343,
   o23x6321, o23x6835, o23x6785, o23x6290, o23x6534, o23x7085, o23x6399, o23x6921, o23x6969,
   o23x6870, o23x7086] q23x8f3_part_0040 q23x8f3_part_0041 q23x8f3_part_0042 q23x8f3_part_0043)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0045 : Tree := (.leaf [o23x6737])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0046 : Tree := (.leaf [o23x6366,o23x6321])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0047 : Tree := (.leaf [o23x6853,o23x6321])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0048 : Tree := (.leaf [o23x6831,o23x6321])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0049 : Tree := (.split [o23x6829, o23x6282, o23x6165,
    o23x6319, o23x6879, o23x6296, o23x6343, o23x6577,
   o23x6760, o23x6290, o23x6769, o23x6921, o23x6969, o23x6340] q23x8f3_part_0045 q23x8f3_part_0046
    q23x8f3_part_0047 q23x8f3_part_0048)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0050 : Tree := (.split [o23x6245, o23x6357, o23x7077,
    o23x6844,
   o23x6143, o23x6911, o23x6181, o23x6818, o23x6431, o23x7078, o23x6704, o23x6782, o23x6395,
   o23x6804, o23x6860, o23x6712, o23x6461, o23x6756, o23x6373, o23x7079, o23x6554, o23x6919,
   o23x6361, o23x6716, o23x6146, o23x6578, o23x6330, o23x6142, o23x6232, o23x6381, o23x6550,
   o23x7059, o23x7080, o23x6933, o23x6190, o23x6572, o23x6767, o23x7062, o23x7081] q23x8f3_part_0034
    q23x8f3_part_0039 q23x8f3_part_0044 q23x8f3_part_0049)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0051 : Tree := (.leaf [o23x6209, o23x6210, o23x6124,
    o23x6860])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0052 : Tree := (.leaf [o23x6685,o23x6697,o23x6745])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0053 : Tree := (.leaf [o23x6697,o23x6319])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0054 : Tree := (.leaf [o23x6209,o23x6319,o23x6860])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0055 : Tree := (.split [o23x6755, o23x7077,
   o23x6897, o23x6818, o23x6704, o23x7096, o23x6758, o23x6214, o23x6330, o23x7059, o23x6190,
   o23x7083, o23x7081] q23x8f3_part_0051 q23x8f3_part_0052 q23x8f3_part_0053 q23x8f3_part_0054)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0056 : Tree := (.leaf [o23x6745])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0057 : Tree := (.leaf [o23x6774])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0058 : Tree := (.leaf [o23x6745])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0059 : Tree := (.leaf [o23x6849])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0060 : Tree := (.split [o23x6755, o23x6685, o23x6697,
    o23x6704, o23x7096, o23x7097, o23x6214, o23x7061] q23x8f3_part_0056 q23x8f3_part_0057
    q23x8f3_part_0058 q23x8f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0061 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0063 : Tree := (.leaf [o23x6267])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0064 : Tree := (.leaf [o23x6267])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0065 : Tree := (.split
    [o23x6697,o23x6134,o23x7098,o23x6855,o23x6849,o23x6319,o23x7096,o23x7097] q23x8f3_part_0061
    q23x8f3_part_0062 q23x8f3_part_0063 q23x8f3_part_0064)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0066 : Tree := (.leaf [o23x6755, o23x6860])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0067 : Tree := (.leaf [o23x6755,o23x6697])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0068 : Tree := (.leaf [o23x6134,o23x6850,o23x7099,o23x6267])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0069 : Tree := (.leaf [o23x6860,o23x6316,o23x6267])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0070 : Tree := (.split [o23x6245, o23x6849, o23x6319,
    o23x6879, o23x7077, o23x6846, o23x6844, o23x6818,
   o23x6343, o23x6779, o23x6804, o23x6756, o23x6291, o23x6255, o23x6330, o23x7059, o23x7081]
    q23x8f3_part_0066 q23x8f3_part_0067 q23x8f3_part_0068 q23x8f3_part_0069)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0071 : Tree := (.split [o23x6282, o23x6135, o23x7084,
    o23x6366, o23x6911, o23x6880, o23x6881, o23x6951,
   o23x6939, o23x6310, o23x7087, o23x6920, o23x6321, o23x6782, o23x6395, o23x6304, o23x6712,
   o23x6835, o23x6461, o23x6379, o23x6290, o23x6884, o23x6373, o23x7082, o23x6554, o23x6919,
   o23x6836, o23x7088, o23x6367, o23x7089, o23x7090, o23x7091, o23x7092, o23x7093, o23x6389,
   o23x6232, o23x6349, o23x7094, o23x6381, o23x6550, o23x7095, o23x6933, o23x6921, o23x6453,
   o23x6572, o23x6340, o23x6727, o23x6583, o23x7062, o23x7086] q23x8f3_part_0055 q23x8f3_part_0060
    q23x8f3_part_0065 q23x8f3_part_0070)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0072 : Tree := (.leaf [o23x6939, o23x6804, o23x6860,
    o23x6712])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0073 : Tree := (.leaf [o23x6135,o23x6939,o23x6804,o23x7088])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0074 : Tree := (.leaf [o23x6855,o23x6939,o23x6913])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0075 : Tree := (.leaf [o23x6882,o23x6804])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0076 : Tree := (.split [o23x7084, o23x6844,
   o23x6379] q23x8f3_part_0072 q23x8f3_part_0073 q23x8f3_part_0074 q23x8f3_part_0075)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0077 : Tree := (.leaf [o23x6134,o23x7096])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0078 : Tree := (.leaf [o23x6134,o23x7096,o23x6364])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0079 : Tree := (.leaf [o23x6134,o23x6364,o23x6913])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0080 : Tree := (.leaf [o23x6135,o23x6844,o23x6913])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0081 : Tree := (.split [o23x6855,o23x6850,o23x6939,o23x6539]
    q23x8f3_part_0077 q23x8f3_part_0078 q23x8f3_part_0079 q23x8f3_part_0080)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0086 : Tree := (.split
    [o23x6855,o23x6850,o23x6913,o23x6388,o23x6539,o23x6893] q23x8f3_part_0082 q23x8f3_part_0083
    q23x8f3_part_0084 q23x8f3_part_0085)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0087 : Tree := (.leaf [o23x7084,o23x6804])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0088 : Tree := (.leaf [o23x6855,o23x6539])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0089 : Tree := (.leaf [o23x6855,o23x6850,o23x6539])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0090 : Tree := (.leaf [o23x6850,o23x6327])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0091 : Tree := (.split [o23x6844,o23x6882,o23x6913]
    q23x8f3_part_0087 q23x8f3_part_0088 q23x8f3_part_0089 q23x8f3_part_0090)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0092 : Tree := (.split [o23x6853, o23x6282, o23x6245,
    o23x6319, o23x6357, o23x6879, o23x6846, o23x6366,
   o23x6911, o23x6358, o23x6286, o23x6880, o23x6881, o23x6818, o23x6343, o23x6310, o23x6779,
   o23x6288, o23x6920, o23x6883, o23x6395, o23x6904, o23x6823, o23x7099, o23x6835, o23x6906,
   o23x6290, o23x6884, o23x6919, o23x6836, o23x6361, o23x6255, o23x6828, o23x6330, o23x6381,
   o23x6550, o23x6337, o23x6921, o23x6572, o23x6267, o23x6583] q23x8f3_part_0076 q23x8f3_part_0081
    q23x8f3_part_0086 q23x8f3_part_0091)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0093 : Tree := (.leaf [o23x6829, o23x6165, o23x7077])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0094 : Tree := (.leaf [o23x6209,o23x6165,o23x7077])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0095 : Tree := (.leaf [o23x7077,o23x6180,o23x6332,o23x6336])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0096 : Tree := (.leaf [o23x6829,o23x6165,o23x6295,o23x6337])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0097 : Tree := (.split [o23x6181, o23x6577, o23x6760,
    o23x6712, o23x6769, o23x6900,
   o23x6241, o23x6572, o23x7062] q23x8f3_part_0093 q23x8f3_part_0094 q23x8f3_part_0095
    q23x8f3_part_0096)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0098 : Tree := (.leaf [o23x6181, o23x6431, o23x7059])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0099 : Tree := (.leaf [o23x7084,o23x6431,o23x7059])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0101 : Tree := (.leaf [o23x6900,o23x6241])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0102 : Tree := (.split [o23x6366, o23x6310, o23x7078,
    o23x6920, o23x6712, o23x6550, o23x6337, o23x6572] q23x8f3_part_0098 q23x8f3_part_0099
    q23x8f3_part_0100 q23x8f3_part_0101)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0103 : Tree := (.leaf [o23x6241, o23x6572])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0104 : Tree := (.leaf [o23x7078,o23x6913])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0105 : Tree := (.leaf [o23x6850,o23x6913,o23x6919])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0106 : Tree := (.leaf [o23x6850,o23x6703,o23x6913,o23x6241])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0107 : Tree := (.split [o23x6366, o23x6310, o23x6920,
    o23x6836, o23x6900, o23x6327, o23x6550, o23x6337] q23x8f3_part_0103 q23x8f3_part_0104
    q23x8f3_part_0105 q23x8f3_part_0106)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0108 : Tree := (.leaf [o23x6829, o23x6850, o23x6769,
    o23x6711])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0109 : Tree := (.leaf [o23x6500])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0110 : Tree := (.leaf [o23x6850,o23x6274])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0111 : Tree := (.leaf [o23x6850,o23x6274,o23x6711])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0112 : Tree := (.split [o23x6703, o23x6180, o23x6295,
    o23x6760, o23x6836, o23x6900, o23x6327, o23x6241,
   o23x6332, o23x6336, o23x6337, o23x6460] q23x8f3_part_0108 q23x8f3_part_0109 q23x8f3_part_0110
    q23x8f3_part_0111)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0113 : Tree := (.split [o23x6853, o23x6282, o23x6245,
    o23x6319, o23x6357, o23x6879, o23x6844, o23x6911,
   o23x6358, o23x6296, o23x6301, o23x6880, o23x6822, o23x6881, o23x6818, o23x6225, o23x6343,
   o23x6831, o23x6779, o23x6288, o23x6321, o23x6782, o23x6804, o23x6860, o23x6835, o23x6906,
   o23x6847, o23x6290, o23x6361, o23x6399, o23x6875, o23x6890, o23x6921, o23x6969, o23x6339,
   o23x6267, o23x7100] q23x8f3_part_0097 q23x8f3_part_0102 q23x8f3_part_0107 q23x8f3_part_0112)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0114 : Tree := (.split [o23x6179, o23x6192, o23x6747,
    o23x6741, o23x6390, o23x6425, o23x6307, o23x7069,
   o23x6594, o23x6287, o23x6833, o23x6236, o23x6445, o23x6320, o23x6912, o23x6322, o23x6439,
   o23x6914, o23x7070, o23x6305, o23x7038, o23x6446, o23x7071, o23x6215, o23x6886, o23x6217,
   o23x6277, o23x6396, o23x6391, o23x7072, o23x6527, o23x6375, o23x6548, o23x6354, o23x7073,
   o23x6368, o23x7074, o23x6220, o23x6227, o23x6377, o23x7075, o23x6928, o23x6204, o23x7076,
   o23x6950, o23x6772, o23x6223, o23x6421] q23x8f3_part_0050 q23x8f3_part_0071 q23x8f3_part_0092
    q23x8f3_part_0113)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0115 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0116 : Tree := (.leaf [o23x6245,o23x6439])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0117 : Tree := (.leaf [o23x6245])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0118 : Tree := (.leaf [o23x6450])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0119 : Tree := (.split [o23x6965, o23x6445, o23x6742,
    o23x6878,
   o23x7066, o23x6214, o23x6529, o23x6105, o23x6579] q23x8f3_part_0115 q23x8f3_part_0116
    q23x8f3_part_0117 q23x8f3_part_0118)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0120 : Tree := (.leaf [o23x6965, o23x6445, o23x7066,
    o23x6214, o23x6622])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0121 : Tree := (.leaf [o23x7066,o23x6214,o23x6543,o23x6622])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0122 : Tree := (.leaf
    [o23x6390,o23x6445,o23x6543,o23x6622,o23x6579])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0123 : Tree := (.leaf
    [o23x6965,o23x6390,o23x6445,o23x7066,o23x6214,o23x6579])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0124 : Tree := (.split [o23x6245, o23x6296, o23x6742,
    o23x6759, o23x6522, o23x6439, o23x6756, o23x6746,
   o23x6525, o23x6529] q23x8f3_part_0120 q23x8f3_part_0121 q23x8f3_part_0122 q23x8f3_part_0123)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0125 : Tree := (.leaf [o23x6965, o23x6742, o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0126 : Tree := (.leaf [o23x6307,o23x6522,o23x6622])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0127 : Tree := (.leaf
    [o23x6954,o23x6307,o23x6343,o23x6833,o23x6956])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0128 : Tree := (.leaf
    [o23x6954,o23x6307,o23x6343,o23x6823,o23x6746,o23x6561,o23x6294])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0129 : Tree := (.split [o23x6741, o23x6390, o23x6296,
    o23x6445, o23x6784, o23x6756, o23x6339, o23x6579] q23x8f3_part_0125 q23x8f3_part_0126
    q23x8f3_part_0127 q23x8f3_part_0128)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0130 : Tree := (.leaf [o23x6823, o23x7066, o23x6214])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0131 : Tree := (.leaf [o23x6214])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0132 : Tree := (.leaf [o23x6823,o23x6294])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0133 : Tree := (.leaf [o23x6823,o23x6214,o23x6294])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0134 : Tree := (.split [o23x6965, o23x6741, o23x6390,
    o23x6445, o23x6742, o23x6756, o23x6450, o23x6529,
   o23x6579] q23x8f3_part_0130 q23x8f3_part_0131 q23x8f3_part_0132 q23x8f3_part_0133)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0135 : Tree := (.split [o23x6165, o23x6280, o23x6180,
    o23x6846,
   o23x6249, o23x6154, o23x6181, o23x6757, o23x6320, o23x6882, o23x6775, o23x6184, o23x6484,
   o23x7049, o23x7006, o23x6574, o23x7042, o23x6212, o23x6848, o23x6559, o23x6524, o23x6119,
   o23x6873, o23x6239, o23x6974, o23x7057, o23x7063, o23x7068, o23x7101, o23x6980, o23x6462,
   o23x6794, o23x6969, o23x6460, o23x6753, o23x6266, o23x6737, o23x7102, o23x7103, o23x6107,
   o23x6223, o23x6976, o23x7053, o23x6978] q23x8f3_part_0119 q23x8f3_part_0124 q23x8f3_part_0129
    q23x8f3_part_0134)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0136 : Tree := (.leaf [o23x6197, o23x6211, o23x6742,
    o23x6125, o23x6141, o23x6746, o23x7064, o23x6980])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0137 : Tree := (.leaf
    [o23x6197,o23x6143,o23x6431,o23x6445,o23x6211,o23x6774,o23x6141,o23x7104])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0138 : Tree := (.leaf
    [o23x6143,o23x6431,o23x6445,o23x6882,o23x6782,o23x7104,o23x6841])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0139 : Tree := (.leaf
    [o23x6846,o23x6445,o23x6882,o23x6184,o23x6980])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0140 : Tree := (.split [o23x6180, o23x6249, o23x6154,
    o23x6757, o23x6704, o23x7054, o23x6522, o23x6253,
   o23x6574, o23x6119, o23x6713, o23x7063, o23x6069, o23x6146, o23x6529, o23x6969, o23x6978]
    q23x8f3_part_0136 q23x8f3_part_0137 q23x8f3_part_0138 q23x8f3_part_0139)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0141 : Tree := (.leaf [o23x6154, o23x6757, o23x6774,
    o23x6141, o23x7063, o23x6525, o23x6069, o23x6117])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0142 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0143 : Tree := (.leaf
    [o23x6833,o23x6395,o23x7071,o23x6969,o23x6798])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0144 : Tree := (.leaf
    [o23x6154,o23x6757,o23x6833,o23x7063,o23x6069,o23x6969,o23x6841,o23x6798])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0145 : Tree := (.split [o23x7077, o23x6143, o23x6307,
    o23x6431, o23x6445, o23x6704, o23x6521, o23x6782,
   o23x6322, o23x6523, o23x6713, o23x6146, o23x6528, o23x7052, o23x6529, o23x7104] q23x8f3_part_0141
    q23x8f3_part_0142 q23x8f3_part_0143 q23x8f3_part_0144)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0146 : Tree := (.leaf [o23x6154, o23x6757, o23x6253])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0147 : Tree := (.leaf [o23x6747,o23x7077,o23x6713])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0148 : Tree := (.leaf [o23x6282,o23x6319,o23x6460,o23x6870])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0149 : Tree := (.leaf [o23x6282,o23x6757,o23x6253,o23x6340])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0150 : Tree := (.split [o23x6879, o23x6180, o23x6143,
    o23x6307, o23x6343, o23x6431, o23x6831, o23x6833,
   o23x6445, o23x6704, o23x6882, o23x6782, o23x6322, o23x6146, o23x6969, o23x6339, o23x7105]
    q23x8f3_part_0146 q23x8f3_part_0147 q23x8f3_part_0148 q23x8f3_part_0149)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0151 : Tree := (.leaf [o23x6846, o23x6249, o23x6184,
    o23x7054, o23x6873, o23x6978])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0152 : Tree := (.leaf
    [o23x6879,o23x6143,o23x6431,o23x6833,o23x6322,o23x6146])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0153 : Tree := (.leaf
    [o23x6879,o23x6846,o23x6143,o23x6833,o23x6322,o23x6443,o23x6956,o23x6928])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0154 : Tree := (.leaf
    [o23x6879,o23x6846,o23x6249,o23x6833,o23x6184,o23x6873,o23x6956])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0155 : Tree := (.split [o23x6180, o23x6954, o23x6154,
    o23x6307, o23x6343, o23x6757, o23x6831, o23x6445,
   o23x6882, o23x6782, o23x6253, o23x6098, o23x6528, o23x6969, o23x6339, o23x6579, o23x7053,
   o23x6224] q23x8f3_part_0151 q23x8f3_part_0152 q23x8f3_part_0153 q23x8f3_part_0154)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0156 : Tree := (.split [o23x6165, o23x6245, o23x6280,
    o23x6741, o23x6390, o23x6296, o23x6181, o23x6320,
   o23x6439, o23x6712, o23x6756, o23x6534, o23x6848, o23x6524, o23x6769, o23x6239, o23x7068,
   o23x6543, o23x7067, o23x6368, o23x6550, o23x7059, o23x6462, o23x6753, o23x6622, o23x6737]
    q23x8f3_part_0140 q23x8f3_part_0145 q23x8f3_part_0150 q23x8f3_part_0155)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0157 : Tree := (.leaf [o23x6154, o23x6778, o23x6184,
    o23x6524, o23x6737, o23x7053])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0158 : Tree := (.leaf
    [o23x6322,o23x6524,o23x6928,o23x6737,o23x7100,o23x7105])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0159 : Tree := (.leaf [o23x6322,o23x6928,o23x6426,o23x7105])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0160 : Tree := (.leaf
    [o23x6816,o23x6778,o23x6397,o23x6295,o23x6823])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0161 : Tree := (.split [o23x6165, o23x6280, o23x6846,
    o23x6098, o23x6873, o23x6769, o23x6563,
   o23x7059, o23x6753] q23x8f3_part_0157 q23x8f3_part_0158 q23x8f3_part_0159 q23x8f3_part_0160)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0162 : Tree := (.leaf [o23x6280, o23x6143, o23x6431,
   o23x6737])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0163 : Tree := (.leaf [o23x6853,o23x6280,o23x6319,o23x6143])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0164 : Tree := (.leaf [o23x6853,o23x6319,o23x6880])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0165 : Tree := (.leaf [o23x6853,o23x6280,o23x6319,o23x6880])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0166 : Tree := (.split [o23x6282, o23x6165, o23x6779,
    o23x6704, o23x6322, o23x6769, o23x7059, o23x6921,
   o23x6928, o23x6870, o23x7100, o23x7105, o23x6223] q23x8f3_part_0162 q23x8f3_part_0163
    q23x8f3_part_0164 q23x8f3_part_0165)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0167 : Tree := (.leaf
    [o23x6853,o23x6282,o23x6165,o23x6816,o23x6319,o23x6850])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0168 : Tree := (.leaf [o23x6749, o23x6184])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0169 : Tree := (.leaf [o23x6853,o23x6319,o23x6896])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0170 : Tree := (.leaf [o23x6853,o23x6319,o23x6896])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0171 : Tree := (.leaf [o23x6853,o23x6749,o23x6184,o23x6896])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0172 : Tree := (.split [o23x6165, o23x6816, o23x6710,
    o23x6155, o23x6846, o23x6397, o23x6295, o23x6823,
   o23x6345, o23x6873, o23x6711] q23x8f3_part_0168 q23x8f3_part_0169 q23x8f3_part_0170
    q23x8f3_part_0171)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0173 : Tree := (.split [o23x6245, o23x6879, o23x6180,
    o23x6741, o23x6390, o23x6296, o23x6307, o23x6343,
   o23x6757, o23x6831, o23x6833, o23x6445, o23x6320, o23x6288, o23x6882, o23x6782, o23x6253,
   o23x6847, o23x6756, o23x6534, o23x6446, o23x6443, o23x6773, o23x6399, o23x6956, o23x6560,
   o23x6368, o23x6264, o23x6771, o23x6969, o23x6339, o23x6460, o23x6841, o23x6950, o23x6579,
   o23x6224] q23x8f3_part_0161 q23x8f3_part_0166 q23x8f3_part_0167 q23x8f3_part_0172)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0174 : Tree := (.leaf [o23x6197, o23x6742])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0175 : Tree := (.leaf [o23x6154,o23x6343,o23x6737])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0176 : Tree := (.leaf [o23x6816,o23x6343,o23x6749,o23x6254])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0177 : Tree := (.leaf [o23x6816,o23x6343,o23x6749,o23x6254])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0178 : Tree := (.split [o23x6965, o23x6155, o23x6820,
    o23x6980, o23x7053,
   o23x6978] q23x8f3_part_0174 q23x8f3_part_0175 q23x8f3_part_0176 q23x8f3_part_0177)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0179 : Tree := (.leaf [o23x6154, o23x6820, o23x6315,
   o23x6980, o23x6737, o23x6978])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0180 : Tree := (.leaf [o23x6154,o23x6524,o23x6737,o23x6978])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0181 : Tree := (.leaf [o23x6816,o23x6295,o23x6773])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0182 : Tree := (.leaf
    [o23x6816,o23x6749,o23x6295,o23x6820,o23x6978])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0183 : Tree := (.split [o23x6181, o23x6307, o23x6343,
    o23x6574, o23x7053] q23x8f3_part_0179 q23x8f3_part_0180 q23x8f3_part_0181 q23x8f3_part_0182)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0184 : Tree := (.leaf [o23x6820, o23x6254, o23x6978])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0185 : Tree := (.leaf [o23x6879])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0186 : Tree := (.leaf [o23x6879,o23x6254])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0187 : Tree := (.leaf [o23x6820,o23x6254])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0188 : Tree := (.split [o23x6816, o23x6155, o23x6286,
    o23x6181, o23x6343, o23x6397, o23x6749, o23x6295] q23x8f3_part_0184 q23x8f3_part_0185
    q23x8f3_part_0186 q23x8f3_part_0187)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0189 : Tree := (.leaf [o23x6980, o23x7053])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0190 : Tree := (.leaf [o23x6397,o23x6980])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0191 : Tree := (.leaf [o23x6397])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0192 : Tree := (.leaf [o23x6397,o23x6980])
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0193 : Tree := (.split [o23x6965, o23x6816, o23x6155,
    o23x6343, o23x6749, o23x6295, o23x6820, o23x6254,
   o23x6978] q23x8f3_part_0189 q23x8f3_part_0190 q23x8f3_part_0191 q23x8f3_part_0192)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0194 : Tree := (.split [o23x6165, o23x6245, o23x6710,
    o23x6180, o23x6846, o23x6741, o23x6390, o23x6954,
   o23x6296, o23x6757, o23x6445, o23x6882, o23x6775, o23x6184, o23x6484, o23x7006, o23x6823,
   o23x6458, o23x6756, o23x6534, o23x6446, o23x6119, o23x6098, o23x6873, o23x6443, o23x6715,
   o23x6956, o23x6560, o23x6171, o23x6294, o23x6189, o23x7059, o23x6462, o23x6969, o23x6339,
   o23x6753, o23x6970, o23x6579] q23x8f3_part_0178 q23x8f3_part_0183 q23x8f3_part_0188
    q23x8f3_part_0193)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0195 : Tree := (.split [o23x6829, o23x6357, o23x6703,
    o23x6844, o23x6911, o23x6979, o23x6358, o23x6236,
   o23x6577, o23x6804, o23x6235, o23x6860, o23x6760, o23x6461, o23x6807, o23x6785, o23x6360,
   o23x6808, o23x6554, o23x6226, o23x6281, o23x6972, o23x6361, o23x6885, o23x6886, o23x6900,
   o23x6975, o23x7058, o23x6553, o23x6744, o23x6190, o23x7065, o23x6410, o23x6895, o23x6299,
   o23x6572, o23x7076, o23x6971, o23x6342] q23x8f3_part_0135 q23x8f3_part_0156 q23x8f3_part_0173
    q23x8f3_part_0194)
/-- Generated certificate helper. -/
noncomputable def q23x8f3_part_0196 : Tree := (.split [] q23x8f3_part_0028 q23x8f3_part_0029
    q23x8f3_part_0114 q23x8f3_part_0195)

/-- Generated certificate tree. -/
noncomputable def q23x8f3 : Tree := q23x8f3_part_0196
theorem okq23x8f3 : (covered 23 dirs23 (4, 0, 4) (0, -1, 0) (1, 0, 1) q23x8f3 |||
  (sunMask% [
      "8020004z964/8002z13/4z51/8z15/2z141/8z20/8172z16/1c80000000068000000020020400c",
      "a904z21/33z20/98006000000002z135/21000008000008z44/a88ca0000010000008c0000001z",
      "399/400002z213/8z19/2z41/800000002z19/324z38/8000000904z180/40008000000021z11/",
      "8z69/1z338/c200801z53/2004018z12/3z108/1z63/8z495/2z1412/1c009z10/400c80064000",
      "4z24/12102z12/18002z10/400100008z44/4z56/2z12/10021z14/8z32/8z19/33z17/8z20/20",
      "000000906002z12/185008000000000508048402z62/8000000048z17/110000018z18/4210000",
      "00000200048z19/21z11/801z15/81008000000001000080406z15/21z11/830004z56/1z23/30",
      "400000002z58/281428z11/8000402z14/1020000140008z70/8z85/200210000000842z24/210",
      "0000000800800000"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
