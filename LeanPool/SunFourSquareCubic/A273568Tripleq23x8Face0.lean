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


/-- Subdivision tree `q23x8f0` for the tripleq23x8face0 case. -/
noncomputable def q23x8f0_part_0000 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0001 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0002 : Tree := (.leaf [o23x6678,o23x6114])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0003 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0004 : Tree := (.leaf [o23x6143,o23x6114,o23x6157])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0005 : Tree := (.split [o23x6110, o23x6405, o23x6416,
    o23x6673, o23x6123, o23x6674, o23x6170, o23x6122,
   o23x6174, o23x6675, o23x6112, o23x6676, o23x6677] q23x8f0_part_0001 q23x8f0_part_0002
    q23x8f0_part_0003 q23x8f0_part_0004)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0006 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0007 : Tree := (.leaf [o23x6405, o23x6197, o23x6123,
    o23x6469, o23x6122, o23x6139])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0008 : Tree := (.leaf
    [o23x6110,o23x6143,o23x6123,o23x6477,o23x6174])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0009 : Tree := (.leaf
    [o23x6110,o23x6405,o23x6197,o23x6673,o23x6123,o23x6122])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0010 : Tree := (.leaf
    [o23x6180,o23x6197,o23x6143,o23x6684,o23x6139])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0011 : Tree := (.split [o23x6118, o23x6273, o23x6114,
    o23x6679, o23x6458, o23x6674, o23x6119, o23x6519,
   o23x6170, o23x6680, o23x6488, o23x6157, o23x6681, o23x6496, o23x6682, o23x6683] q23x8f0_part_0007
    q23x8f0_part_0008 q23x8f0_part_0009 q23x8f0_part_0010)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0012 : Tree := (.split [o23x6645, o23x6646, o23x6647,
    o23x6648, o23x6649,
    o23x6086, o23x6650, o23x6651, o23x6087, o23x6088, o23x6089, o23x6652, o23x6090, o23x6653,
    o23x6654, o23x6091, o23x6655, o23x6092, o23x6095, o23x6468, o23x6656, o23x6657, o23x6097,
    o23x6658, o23x6659, o23x6660, o23x6661, o23x6662, o23x6663, o23x6100, o23x6664, o23x6665,
    o23x6666, o23x6102, o23x6667, o23x6128, o23x6668, o23x6104, o23x6187, o23x6669, o23x6222,
    o23x6670, o23x6108, o23x6130, o23x6671, o23x6672] q23x8f0_part_0000 q23x8f0_part_0005
    q23x8f0_part_0006 q23x8f0_part_0011)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0013 : Tree := (.leaf [o23x6131])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0014 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0015 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0016 : Tree := (.leaf [o23x6143,o23x6114,o23x6696,o23x6139])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0017 : Tree := (.split [o23x6405, o23x6646, o23x6647,
    o23x6416, o23x6086,
   o23x6087, o23x6693, o23x6089, o23x6694, o23x6653, o23x6654, o23x6661, o23x6099, o23x6470,
   o23x6130] q23x8f0_part_0013 q23x8f0_part_0014 q23x8f0_part_0015 q23x8f0_part_0016)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0018 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0019 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0020 : Tree := (.leaf [o23x6416, o23x6694, o23x6470,
    o23x6701, o23x6684])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0021 : Tree := (.leaf [o23x6134,o23x6702])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0022 : Tree := (.leaf [o23x6131,o23x6134,o23x6694,o23x6470])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0023 : Tree := (.leaf [o23x6703,o23x6694,o23x6704,o23x6146])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0024 : Tree := (.split [o23x6697, o23x6135, o23x6698,
    o23x6086, o23x6143, o23x6699, o23x6693, o23x6089,
   o23x6654, o23x6114, o23x6097, o23x6696, o23x6658, o23x6661, o23x6119, o23x6098, o23x6700,
   o23x6130] q23x8f0_part_0020 q23x8f0_part_0021 q23x8f0_part_0022 q23x8f0_part_0023)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0025 : Tree := (.split [o23x6685, o23x6678, o23x6645,
    o23x6686, o23x6651, o23x6088, o23x6652, o23x6090,
   o23x6123, o23x6124, o23x6211, o23x6125, o23x6092, o23x6095, o23x6168, o23x6674, o23x6656,
   o23x6657, o23x6659, o23x6660, o23x6687, o23x6100, o23x6688, o23x6667, o23x6689, o23x6104,
   o23x6515, o23x6187, o23x6690, o23x6174, o23x6529, o23x6112, o23x6691, o23x6669, o23x6676,
   o23x6127, o23x6565, o23x6692] q23x8f0_part_0017 q23x8f0_part_0018 q23x8f0_part_0019
    q23x8f0_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0026 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0027 : Tree := (.leaf [o23x6710, o23x6118, o23x6703])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0028 : Tree := (.leaf [o23x6678,o23x6710,o23x6703])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0029 : Tree := (.leaf [o23x6123,o23x6104])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0030 : Tree := (.leaf [o23x6710,o23x6118,o23x6703])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0031 : Tree := (.split [o23x6646, o23x6180, o23x6650,
    o23x6154, o23x6273,
   o23x6088, o23x6652, o23x6092, o23x6696, o23x6659, o23x6662, o23x6102, o23x6667, o23x6684,
   o23x6139] q23x8f0_part_0027 q23x8f0_part_0028 q23x8f0_part_0029 q23x8f0_part_0030)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0032 : Tree := (.leaf [o23x6646, o23x6155, o23x6154,
    o23x6157])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0033 : Tree := (.leaf [o23x6697,o23x6155,o23x6146])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0034 : Tree := (.leaf [o23x6697,o23x6655])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0035 : Tree := (.leaf [o23x6697,o23x6155,o23x6154,o23x6157])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0036 : Tree := (.split [o23x6678, o23x6710, o23x6703,
    o23x6088, o23x6696, o23x6659, o23x6687, o23x6156,
   o23x6667, o23x6684] q23x8f0_part_0032 q23x8f0_part_0033 q23x8f0_part_0034 q23x8f0_part_0035)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0037 : Tree := (.leaf [o23x6696, o23x6157, o23x6139])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0038 : Tree := (.leaf [o23x6696,o23x6684,o23x6139])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0039 : Tree := (.leaf [o23x6405])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0040 : Tree := (.leaf [o23x6703,o23x6696,o23x6157,o23x6139])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0041 : Tree := (.split [o23x6678, o23x6646, o23x6647,
    o23x6416, o23x6650, o23x6088, o23x6123, o23x6655,
   o23x6092, o23x6659, o23x6102, o23x6667, o23x6104] q23x8f0_part_0037 q23x8f0_part_0038
    q23x8f0_part_0039 q23x8f0_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0042 : Tree := (.leaf [o23x6118])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0043 : Tree := (.leaf [o23x6697])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0045 : Tree := (.leaf [o23x6697])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0046 : Tree := (.split [o23x6678, o23x6710, o23x6646,
    o23x6155, o23x6703, o23x6180, o23x6154, o23x6711,
   o23x6185, o23x6157] q23x8f0_part_0042 q23x8f0_part_0043 q23x8f0_part_0044 q23x8f0_part_0045)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0047 : Tree := (.split [o23x6110, o23x6645, o23x6648,
    o23x6649, o23x6086, o23x6143, o23x6699, o23x6651,
   o23x6693, o23x6089, o23x6090, o23x6653, o23x6705, o23x6124, o23x6654, o23x6114, o23x6095,
   o23x6706, o23x6674, o23x6656, o23x6097, o23x6658, o23x6660, o23x6661, o23x6119, o23x6098,
   o23x6663, o23x6100, o23x6170, o23x6150, o23x6187, o23x6151, o23x6707, o23x6152, o23x6219,
   o23x6700, o23x6174, o23x6675, o23x6691, o23x6669, o23x6126, o23x6683, o23x6708, o23x6709,
   o23x6130, o23x6565, o23x6671] q23x8f0_part_0031 q23x8f0_part_0036 q23x8f0_part_0041
    q23x8f0_part_0046)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0048 : Tree := (.split [o23x6060, o23x6625, o23x6626,
    o23x6627, o23x6628, o23x6062, o23x6182,
    o23x6206, o23x6629, o23x6063, o23x6630, o23x6064, o23x6065, o23x6631, o23x6067, o23x6632,
    o23x6633, o23x6634, o23x6068, o23x6069, o23x6635, o23x6636, o23x6070, o23x6637, o23x6073,
    o23x6074, o23x6075, o23x6638, o23x6076, o23x6639, o23x6640, o23x6193, o23x6077, o23x6516,
    o23x6641, o23x6078, o23x6642, o23x6643, o23x6079, o23x6080, o23x6081, o23x6082, o23x6083,
    o23x6644, o23x6178, o23x6084] q23x8f0_part_0012 q23x8f0_part_0025 q23x8f0_part_0026
    q23x8f0_part_0047)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0049 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0050 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0051 : Tree := (.leaf [o23x6060])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0053 : Tree := (.leaf [o23x6060])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0054 : Tree := (.leaf [o23x6740])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0055 : Tree := (.split [o23x6191, o23x6192, o23x6739,
   o23x6648, o23x6649, o23x6086, o23x6705, o23x6711, o23x6157, o23x6675] q23x8f0_part_0051
    q23x8f0_part_0052 q23x8f0_part_0053 q23x8f0_part_0054)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0056 : Tree := (.leaf [o23x6086, o23x6098, o23x6746,
   o23x6156])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0057 : Tree := (.leaf [o23x6747])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0058 : Tree := (.leaf [o23x6098,o23x6746,o23x6156])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0059 : Tree := (.leaf [o23x6098,o23x6746,o23x6711])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0060 : Tree := (.split [o23x6192, o23x6739, o23x6197,
    o23x6741, o23x6627, o23x6236, o23x6742, o23x6743,
   o23x6235, o23x6141, o23x6744, o23x6745, o23x6147] q23x8f0_part_0056 q23x8f0_part_0057
    q23x8f0_part_0058 q23x8f0_part_0059)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0061 : Tree := (.leaf [o23x6060, o23x6648, o23x6705,
    o23x6711])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0062 : Tree := (.leaf [o23x6060,o23x6235])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0063 : Tree := (.leaf [o23x6060,o23x6648,o23x6643])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0064 : Tree := (.leaf [o23x6192,o23x6648,o23x6705,o23x6711])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0065 : Tree := (.split [o23x6191, o23x6739, o23x6086,
    o23x6742, o23x6205, o23x6141, o23x6098, o23x6156,
   o23x6684, o23x6147] q23x8f0_part_0061 q23x8f0_part_0062 q23x8f0_part_0063 q23x8f0_part_0064)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0066 : Tree := (.leaf [o23x6191,
   o23x6740, o23x6086])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0067 : Tree := (.leaf [o23x6627,o23x6745])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0068 : Tree := (.leaf [o23x6191,o23x6739,o23x6086])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0069 : Tree := (.leaf [o23x6191,o23x6740,o23x6086])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0070 : Tree := (.split [o23x6748, o23x6197, o23x6648,
    o23x6705, o23x6236, o23x6211, o23x6742, o23x6749,
   o23x6743, o23x6141, o23x6098, o23x6746, o23x6156, o23x6711, o23x6744] q23x8f0_part_0066
    q23x8f0_part_0067 q23x8f0_part_0068 q23x8f0_part_0069)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0071 : Tree := (.split [o23x6685, o23x6179, o23x6155,
    o23x6703, o23x6626, o23x6180,
   o23x6154, o23x6181, o23x6628, o23x6062, o23x6182, o23x6629, o23x6704, o23x6063, o23x6183,
   o23x6610, o23x6184, o23x6729, o23x6654, o23x6114, o23x6696, o23x6214, o23x6658, o23x6119,
   o23x6144, o23x6730, o23x6731, o23x6634, o23x6068, o23x6185, o23x6069, o23x6636, o23x6070,
   o23x6230, o23x6186, o23x6151, o23x6732, o23x6733, o23x6152, o23x6188, o23x6734, o23x6735,
   o23x6736, o23x6737, o23x6709, o23x6738, o23x6671] q23x8f0_part_0055 q23x8f0_part_0060
    q23x8f0_part_0065 q23x8f0_part_0070)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0072 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0073 : Tree := (.leaf [o23x6086, o23x6089, o23x6577,
    o23x6643])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0074 : Tree := (.leaf [o23x6755,o23x6702,o23x6577,o23x6756])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0075 : Tree := (.leaf [o23x6134,o23x6702])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0076 : Tree := (.leaf
    [o23x6741,o23x6577,o23x6756,o23x6156,o23x6217])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0077 : Tree := (.split [o23x6060, o23x6703, o23x6626,
    o23x6135, o23x6698,
   o23x6182, o23x6704, o23x6063, o23x6654, o23x6114, o23x6696, o23x6214, o23x6658, o23x6119,
   o23x6098, o23x6730, o23x6070, o23x6732] q23x8f0_part_0073 q23x8f0_part_0074 q23x8f0_part_0075
    q23x8f0_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0078 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0079 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0080 : Tree := (.leaf [o23x6626,
   o23x6654, o23x6098, o23x6746])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0081 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0082 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0083 : Tree := (.leaf [o23x6755])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0084 : Tree := (.split [o23x6192, o23x6747, o23x6703,
    o23x6197, o23x6741, o23x6181, o23x6757, o23x6577,
   o23x6704, o23x6063, o23x6114, o23x6756, o23x6758, o23x6214, o23x6732] q23x8f0_part_0080
    q23x8f0_part_0081 q23x8f0_part_0082 q23x8f0_part_0083)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0085 : Tree := (.split [o23x6685, o23x6179, o23x6739,
    o23x6627, o23x6750, o23x6652, o23x6628, o23x6062,
   o23x6206, o23x6629, o23x6211, o23x6742, o23x6751, o23x6183, o23x6610, o23x6530, o23x6729,
   o23x6743, o23x6205, o23x6141, o23x6144, o23x6634, o23x6068, o23x6688, o23x6069, o23x6635,
   o23x6636, o23x6752, o23x6232, o23x6733, o23x6734, o23x6112, o23x6736, o23x6753, o23x6745,
   o23x6113, o23x6147, o23x6754] q23x8f0_part_0077 q23x8f0_part_0078 q23x8f0_part_0079
    q23x8f0_part_0084)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0086 : Tree := (.leaf [o23x6626, o23x6647, o23x6648,
    o23x6746, o23x6156])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0087 : Tree := (.leaf
    [o23x6685,o23x6747,o23x6647,o23x6627,o23x6210,o23x6773])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0088 : Tree := (.leaf
    [o23x6685,o23x6626,o23x6627,o23x6774,o23x6634])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0089 : Tree := (.leaf
    [o23x6747,o23x6647,o23x6627,o23x6775,o23x6746,o23x6773])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0090 : Tree := (.split [o23x6740, o23x6749, o23x6610,
    o23x6654, o23x6768, o23x6094,
   o23x6658, o23x6769, o23x6711, o23x6185, o23x6186, o23x6770, o23x6735, o23x6771, o23x6129,
   o23x6772] q23x8f0_part_0086 q23x8f0_part_0087 q23x8f0_part_0088 q23x8f0_part_0089)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0091 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0092 : Tree := (.leaf [o23x6626, o23x6654, o23x6711])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0093 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0094 : Tree := (.leaf [o23x6739,o23x6654])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0095 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0096 : Tree := (.split [o23x6685, o23x6747, o23x6741,
    o23x6627, o23x6210, o23x6610, o23x6773, o23x6634,
   o23x6688, o23x6185, o23x6636, o23x6548, o23x6735] q23x8f0_part_0092 q23x8f0_part_0093
    q23x8f0_part_0094 q23x8f0_part_0095)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0097 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0098 : Tree := (.split [o23x6179, o23x6748, o23x6155,
    o23x6703, o23x6180, o23x6197, o23x6181, o23x6062,
   o23x6757, o23x6236, o23x6629, o23x6211, o23x6742, o23x6704, o23x6183, o23x6530, o23x6759,
   o23x6729, o23x6743, o23x6235, o23x6114, o23x6760, o23x6226, o23x6214, o23x6141, o23x6119,
   o23x6144, o23x6730, o23x6068, o23x6761, o23x6762, o23x6763, o23x6151, o23x6564, o23x6732,
   o23x6764, o23x6188, o23x6734, o23x6765, o23x6237, o23x6744, o23x6736, o23x6745, o23x6766,
   o23x6147, o23x6767] q23x8f0_part_0090 q23x8f0_part_0091 q23x8f0_part_0096 q23x8f0_part_0097)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0099 : Tree := (.split [o23x6697, o23x6165, o23x6143,
    o23x6686, o23x6699, o23x6651, o23x6693, o23x6090,
   o23x6123, o23x6124, o23x6712, o23x6167, o23x6169, o23x6713, o23x6714, o23x6715, o23x6716,
   o23x6717, o23x6718, o23x6171, o23x6719, o23x6146, o23x6720, o23x6637, o23x6639, o23x6640,
   o23x6721, o23x6722, o23x6723, o23x6172, o23x6724, o23x6700, o23x6174, o23x6529, o23x6691,
   o23x6669, o23x6126, o23x6176, o23x6177, o23x6725, o23x6726, o23x6082, o23x6727, o23x6178,
   o23x6084, o23x6728] q23x8f0_part_0071 q23x8f0_part_0072 q23x8f0_part_0085 q23x8f0_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x8f0_part_0100 : Tree := (.split [] q23x8f0_part_0048 q23x8f0_part_0049
    q23x8f0_part_0050 q23x8f0_part_0099)

/-- Generated certificate tree. -/
noncomputable def q23x8f0 : Tree := q23x8f0_part_0100
theorem okq23x8f0 : (covered 23 dirs23 (4, 0, 4) (1, 0, 0) (0, 1, 1) q23x8f0 |||
  (sunMask% [
      "2z114/1z204/201z33/2z14/40080200000001004z40/2z22/101z14/8z60/14z46/2z11/103z1",
      "4/8z23/2z71/8z20/1z93/48z21/10000002z175/4z81/cz15/801z80/1040008z30/2z32/1304",
      "z21/60800000000104002z29/4c08z41/c0800008102z218/214z37/2z77/8z320/4z81/4z197/",
      "400000001z60/4z41/1z313/2z57/cz11/2z140/2z131/8z285/1z63/200001z229/4z115/8z22",
      "/8z44/1004z257/804001z663/3z33/2z18/4z57/4z108/8050000000az22/8z104/4z76/80300",
      "08z20/2z26/1z135/201z19/1z183/1001000000002z76/3z24/2z110/1z89/800000000"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
