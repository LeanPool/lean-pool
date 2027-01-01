/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x11 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x11f1` for the tripleq19x11face1 case. -/
noncomputable def q19x11f1Part0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0004 : Tree := (.split [o19x6591, o19x6668, o19x6547,
    o19x5702, o19x5561] q19x11f1Part0000 q19x11f1Part0001 q19x11f1Part0002 q19x11f1Part0003)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0005 : Tree := (.leaf [o19x6591])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0009 : Tree := (.split
    [o19x6668,o19x5702,o19x5715,o19x6669,o19x6670,o19x5720] q19x11f1Part0005 q19x11f1Part0006
    q19x11f1Part0007 q19x11f1Part0008)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0010 : Tree := (.leaf [o19x6673])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0011 : Tree := (.leaf [o19x6673])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0012 : Tree := (.leaf [o19x6673])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0013 : Tree := (.leaf [o19x6668,o19x6547])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0014 : Tree := (.split
    [o19x5864,o19x5702,o19x5561,o19x6671,o19x6672] q19x11f1Part0010 q19x11f1Part0011
    q19x11f1Part0012 q19x11f1Part0013)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0015 : Tree := (.leaf [o19x5714])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0016 : Tree := (.leaf [o19x5714])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0017 : Tree := (.leaf [o19x5702,o19x5561])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0018 : Tree := (.leaf [o19x5714])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0019 : Tree := (.split
    [o19x6591,o19x6668,o19x6547,o19x5708,o19x6674] q19x11f1Part0015 q19x11f1Part0016
    q19x11f1Part0017 q19x11f1Part0018)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0020 : Tree := (.split [o19x5687, o19x5688, o19x6650,
    o19x6651, o19x5716, o19x6652, o19x5690, o19x6653, o19x5691, o19x5593, o19x5692, o19x6654,
    o19x6655, o19x6656, o19x5693, o19x6657, o19x6658, o19x6013, o19x5694, o19x5695, o19x6659,
    o19x6660, o19x6661, o19x6662, o19x6663, o19x6585, o19x5855, o19x5700, o19x5977, o19x5602,
    o19x6664, o19x5970, o19x5995, o19x6665, o19x6666, o19x5820, o19x6667, o19x5834]
    q19x11f1Part0004 q19x11f1Part0009 q19x11f1Part0014 q19x11f1Part0019)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0021 : Tree := (.leaf [o19x5688, o19x6651])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0022 : Tree := (.leaf [o19x6684,o19x5724,o19x6685,o19x5754])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0023 : Tree := (.leaf [o19x6684,o19x5688,o19x6651])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0024 : Tree := (.leaf [o19x5724,o19x5688,o19x6651])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0025 : Tree := (.split [o19x5687, o19x6650, o19x5727,
    o19x6681, o19x5733, o19x6682,
   o19x6683, o19x5691, o19x5593, o19x5606, o19x6654, o19x6585, o19x5602, o19x5820, o19x6667]
    q19x11f1Part0021 q19x11f1Part0022 q19x11f1Part0023 q19x11f1Part0024)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0026 : Tree := (.leaf [o19x5727, o19x6681, o19x5733,
    o19x6682, o19x5691])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0027 : Tree := (.leaf [o19x5728,o19x6688,o19x5691])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0028 : Tree := (.leaf [o19x6688,o19x5731,o19x5733])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0029 : Tree := (.leaf [o19x5728,o19x6689,o19x6682])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0030 : Tree := (.split [o19x6686, o19x5723, o19x6684,
    o19x5724, o19x5935, o19x5820, o19x6687, o19x6667] q19x11f1Part0026 q19x11f1Part0027
    q19x11f1Part0028 q19x11f1Part0029)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0031 : Tree := (.leaf [o19x5731, o19x6651, o19x5737,
   o19x6585])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0032 : Tree := (.leaf [o19x5723,o19x6690,o19x5935])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0033 : Tree := (.leaf [o19x5723,o19x6690,o19x6585,o19x5738])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0034 : Tree := (.leaf [o19x5723,o19x5727,o19x6682,o19x6585])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0035 : Tree := (.split [o19x6684, o19x5724, o19x6650,
    o19x6681, o19x5733, o19x5593, o19x5606, o19x5753,
   o19x6685, o19x5754, o19x5820, o19x6687, o19x6667] q19x11f1Part0031 q19x11f1Part0032
    q19x11f1Part0033 q19x11f1Part0034)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0036 : Tree := (.leaf [o19x6689, o19x5688, o19x6692,
   o19x5602])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0037 : Tree := (.leaf [o19x6686,o19x5823,o19x6687])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0038 : Tree := (.leaf [o19x6686,o19x6681,o19x5733,o19x5602])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0039 : Tree := (.leaf [o19x6686,o19x5823,o19x5602,o19x6693])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0040 : Tree := (.split [o19x6684, o19x5724, o19x5687,
    o19x5727, o19x6682, o19x6683, o19x5691, o19x6691,
   o19x6685, o19x5754, o19x5935, o19x5820, o19x6667] q19x11f1Part0036 q19x11f1Part0037
    q19x11f1Part0038 q19x11f1Part0039)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0041 : Tree := (.split [o19x6668, o19x5702, o19x5715,
    o19x5708, o19x6669, o19x6671, o19x5716, o19x6652,
   o19x6675, o19x5718, o19x5689, o19x5690, o19x6676, o19x6653, o19x5719, o19x6670, o19x6677,
   o19x5720, o19x5743, o19x5721, o19x6678, o19x6679, o19x5694, o19x6660, o19x6680, o19x6663,
   o19x5709, o19x5977] q19x11f1Part0025 q19x11f1Part0030 q19x11f1Part0035 q19x11f1Part0040)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0042 : Tree := (.leaf [o19x5864])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0044 : Tree := (.leaf [o19x5834])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0045 : Tree := (.leaf [o19x5834])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0046 : Tree := (.split [o19x6673, o19x5731, o19x5688,
    o19x5690, o19x6696] q19x11f1Part0042 q19x11f1Part0043 q19x11f1Part0044 q19x11f1Part0045)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0047 : Tree := (.leaf [o19x5688])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0048 : Tree := (.leaf [o19x6690,o19x6685])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0049 : Tree := (.leaf [o19x6690,o19x6685])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0050 : Tree := (.leaf [o19x5720,o19x6660,o19x6685])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0051 : Tree := (.split
    [o19x6673,o19x5731,o19x6697,o19x5690,o19x6676,o19x6696] q19x11f1Part0047 q19x11f1Part0048
    q19x11f1Part0049 q19x11f1Part0050)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0052 : Tree := (.leaf [o19x5688,o19x6699,o19x6660])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0053 : Tree := (.leaf [o19x6700,o19x6690,o19x6685])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0054 : Tree := (.leaf [o19x5728,o19x6568])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0055 : Tree := (.leaf [o19x5688,o19x5690])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0056 : Tree := (.split
    [o19x6673,o19x5731,o19x6697,o19x6696,o19x6698] q19x11f1Part0052 q19x11f1Part0053
    q19x11f1Part0054 q19x11f1Part0055)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0057 : Tree := (.leaf [o19x6673,
   o19x5720, o19x5834])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0058 : Tree := (.leaf [o19x5731,o19x5720])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0059 : Tree := (.leaf [o19x6673,o19x5731])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0060 : Tree := (.leaf [o19x5720,o19x5834])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0061 : Tree := (.split [o19x5687, o19x5688, o19x6669,
    o19x5690, o19x5602, o19x6701, o19x6666] q19x11f1Part0057 q19x11f1Part0058 q19x11f1Part0059
    q19x11f1Part0060)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0062 : Tree := (.split [o19x6668, o19x5702, o19x6650,
    o19x6651, o19x5715, o19x5708, o19x6671, o19x5737,
   o19x5716, o19x6652, o19x5733, o19x6653, o19x5593, o19x6670, o19x6694, o19x5606, o19x6654,
   o19x5694, o19x6606, o19x6663, o19x6585, o19x5977, o19x6664, o19x5820, o19x6695, o19x6667]
    q19x11f1Part0046 q19x11f1Part0051 q19x11f1Part0056 q19x11f1Part0061)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0063 : Tree := (.leaf [o19x6591])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0065 : Tree := (.leaf [o19x6666])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0066 : Tree := (.leaf [o19x6666])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0067 : Tree := (.split [o19x5714, o19x5622, o19x6651,
    o19x6653, o19x5747] q19x11f1Part0063 q19x11f1Part0064 q19x11f1Part0065 q19x11f1Part0066)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0068 : Tree := (.leaf [o19x6651])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0069 : Tree := (.leaf [o19x5823,o19x5754])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0070 : Tree := (.leaf [o19x6670,o19x5694,o19x5754])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0071 : Tree := (.leaf [o19x5823,o19x5754])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0072 : Tree := (.split
    [o19x5714,o19x5622,o19x5749,o19x5689,o19x6653,o19x5747] q19x11f1Part0068 q19x11f1Part0069
    q19x11f1Part0070 q19x11f1Part0071)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0073 : Tree := (.leaf [o19x5714,
   o19x6670, o19x6666])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0074 : Tree := (.leaf [o19x5622,o19x6670])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0075 : Tree := (.leaf [o19x6670,o19x6666])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0076 : Tree := (.leaf [o19x5714,o19x5622])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0077 : Tree := (.split [o19x6650, o19x6651, o19x5715,
    o19x6653, o19x6585, o19x5618, o19x5834] q19x11f1Part0073 q19x11f1Part0074 q19x11f1Part0075
    q19x11f1Part0076)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0078 : Tree := (.leaf [o19x6651,o19x5905,o19x5694])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0079 : Tree := (.leaf [o19x5725,o19x5823,o19x5754])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0080 : Tree := (.leaf [o19x6651,o19x6653])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0081 : Tree := (.leaf [o19x6688,o19x5824])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0082 : Tree := (.split
    [o19x5714,o19x5622,o19x5749,o19x5747,o19x5748] q19x11f1Part0078 q19x11f1Part0079
    q19x11f1Part0080 q19x11f1Part0081)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0083 : Tree := (.split [o19x6668, o19x5702, o19x5687,
    o19x5688, o19x5708, o19x6669, o19x6671, o19x6692,
   o19x5716, o19x6652, o19x5690, o19x6682, o19x6683, o19x5691, o19x6655, o19x5745, o19x5720,
   o19x6660, o19x6663, o19x5636, o19x5977, o19x5602, o19x5995, o19x6702, o19x5820, o19x6667]
    q19x11f1Part0067 q19x11f1Part0072 q19x11f1Part0077 q19x11f1Part0082)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0084 : Tree := (.split [o19x5659, o19x6590, o19x6626,
    o19x5660, o19x6627, o19x5661, o19x5662,
    o19x6628, o19x6629, o19x5663, o19x5664, o19x6630, o19x5665, o19x5666, o19x5667, o19x6631,
    o19x6632, o19x6633, o19x5668, o19x5669, o19x6634, o19x6635, o19x6636, o19x5804, o19x5607,
    o19x6637, o19x6638, o19x5671, o19x5672, o19x5673, o19x6639, o19x5675, o19x5677, o19x5678,
    o19x6640, o19x6641, o19x6642, o19x6643, o19x6644, o19x6645, o19x5683, o19x6646, o19x5684,
    o19x6647, o19x6648, o19x5685, o19x6649, o19x5686] q19x11f1Part0020 q19x11f1Part0041
    q19x11f1Part0062 q19x11f1Part0083)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0085 : Tree := (.leaf [o19x5659, o19x6590])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0086 : Tree := (.leaf [o19x5731,o19x6689,o19x5758,o19x6714])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0087 : Tree := (.leaf [o19x5731,o19x5659,o19x5761])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0088 : Tree := (.leaf [o19x6689,o19x6590,o19x6715])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0089 : Tree := (.split [o19x5708, o19x6671, o19x5884,
    o19x5716, o19x6713, o19x6652, o19x5663, o19x6630] q19x11f1Part0085 q19x11f1Part0086
    q19x11f1Part0087 q19x11f1Part0088)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0090 : Tree := (.leaf [o19x5731])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0091 : Tree := (.leaf [o19x5731])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0092 : Tree := (.leaf [o19x5731])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0093 : Tree := (.leaf [o19x6689])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0094 : Tree := (.split [o19x6716, o19x5657, o19x5758,
    o19x6714, o19x5771, o19x6717, o19x6718, o19x5910] q19x11f1Part0090 q19x11f1Part0091
    q19x11f1Part0092 q19x11f1Part0093)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0095 : Tree := (.leaf [o19x6713])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0096 : Tree := (.leaf [o19x5782])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0097 : Tree := (.leaf [o19x5782])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0099 : Tree := (.split [o19x5731,o19x5758,o19x5771,o19x5761]
    q19x11f1Part0095 q19x11f1Part0096 q19x11f1Part0097 q19x11f1Part0098)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0100 : Tree := (.leaf [o19x5884])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0101 : Tree := (.leaf [o19x6719])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0103 : Tree := (.leaf [o19x6719])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0104 : Tree := (.split [o19x6689,o19x6714,o19x6717,o19x6715]
    q19x11f1Part0100 q19x11f1Part0101 q19x11f1Part0102 q19x11f1Part0103)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0105 : Tree := (.split [o19x6668, o19x5702, o19x6710,
    o19x5755, o19x6626, o19x5660, o19x5711, o19x6711, o19x5725,
   o19x6700, o19x6670, o19x6712, o19x5729, o19x5720, o19x5862, o19x6680, o19x5709]
    q19x11f1Part0089 q19x11f1Part0094 q19x11f1Part0099 q19x11f1Part0104)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0106 : Tree := (.leaf [o19x5669, o19x6731, o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0107 : Tree := (.leaf [o19x6732,o19x5777,o19x5780,o19x6616])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0108 : Tree := (.leaf [o19x5669,o19x6731])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0109 : Tree := (.leaf [o19x6635,o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0110 : Tree := (.split [o19x5731, o19x6689,
   o19x5758, o19x6714, o19x5711, o19x6711, o19x5690, o19x6653, o19x6001, o19x6715, o19x6730,
   o19x5761, o19x6646, o19x5685] q19x11f1Part0106 q19x11f1Part0107 q19x11f1Part0108
    q19x11f1Part0109)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0111 : Tree := (.leaf [o19x5711, o19x6711, o19x6646,
    o19x5685])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0113 : Tree := (.leaf [o19x5711,o19x6646])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0114 : Tree := (.leaf [o19x6711,o19x5685])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0115 : Tree := (.split [o19x5731, o19x6689, o19x5758,
    o19x6714, o19x6732, o19x5777, o19x5780, o19x6616,
   o19x6001, o19x6730] q19x11f1Part0111 q19x11f1Part0112 q19x11f1Part0113 q19x11f1Part0114)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0116 : Tree := (.leaf [o19x6711, o19x6653, o19x5669,
    o19x6715, o19x5685])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0117 : Tree := (.leaf [o19x6689,o19x6714,o19x6732,o19x6001])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0118 : Tree := (.leaf [o19x6653,o19x5669])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0119 : Tree := (.leaf
    [o19x6689,o19x6714,o19x6732,o19x6711,o19x6653,o19x6001,o19x5685])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0120 : Tree := (.split [o19x5731, o19x5758, o19x5711,
    o19x5777, o19x6616, o19x6700, o19x6730, o19x6733,
   o19x6731, o19x6646] q19x11f1Part0116 q19x11f1Part0117 q19x11f1Part0118 q19x11f1Part0119)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0121 : Tree := (.leaf [o19x5711, o19x5690, o19x6635,
    o19x5761, o19x6646])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0122 : Tree := (.leaf [o19x5731,o19x5758,o19x5777,o19x6730])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0123 : Tree := (.leaf
    [o19x5731,o19x5758,o19x5711,o19x5777,o19x5690,o19x6730,o19x6646])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0124 : Tree := (.leaf [o19x5690,o19x6635])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0125 : Tree := (.split [o19x6689, o19x6714, o19x6732,
    o19x6711, o19x5780, o19x5725, o19x6001, o19x5928,
   o19x5764, o19x5685] q19x11f1Part0121 q19x11f1Part0122 q19x11f1Part0123 q19x11f1Part0124)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0126 : Tree := (.split [o19x6710, o19x6716, o19x5755,
    o19x5657, o19x6720, o19x5767, o19x5768, o19x6721,
   o19x5769, o19x6722, o19x6723, o19x5771, o19x6724, o19x5756, o19x6717, o19x6725, o19x5872,
   o19x6726, o19x6727, o19x6728, o19x5791, o19x6729, o19x5910] q19x11f1Part0110 q19x11f1Part0115
    q19x11f1Part0120 q19x11f1Part0125)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0127 : Tree := (.leaf [o19x5702])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0128 : Tree := (.leaf [o19x6736,o19x6737,o19x6648])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0129 : Tree := (.leaf [o19x6737,o19x6648])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0130 : Tree := (.leaf [o19x5702])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0131 : Tree := (.split [o19x6668, o19x6626, o19x5662,
    o19x5690, o19x5744, o19x6735] q19x11f1Part0127 q19x11f1Part0128 q19x11f1Part0129
    q19x11f1Part0130)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0132 : Tree := (.leaf [o19x6626, o19x6648])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0133 : Tree := (.leaf [o19x5777,o19x6616,o19x6733])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0134 : Tree := (.leaf
    [o19x5777,o19x6616,o19x5763,o19x6740,o19x6733,o19x6648])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0135 : Tree := (.leaf [o19x5777,o19x6711,o19x6616,o19x6733])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0136 : Tree := (.split [o19x5755, o19x6736, o19x6737,
    o19x6726, o19x6738, o19x6730, o19x5791, o19x6729,
   o19x6739] q19x11f1Part0132 q19x11f1Part0133 q19x11f1Part0134 q19x11f1Part0135)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0137 : Tree := (.leaf [o19x6668, o19x5744])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0138 : Tree := (.leaf [o19x5755,o19x6736,o19x5784,o19x6739])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0139 : Tree := (.leaf [o19x6668,o19x6736,o19x6744])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0140 : Tree := (.leaf [o19x6668,o19x6626,o19x6736])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0141 : Tree := (.split [o19x5662, o19x6741, o19x5763,
    o19x6630, o19x6737, o19x6742, o19x6743, o19x6726,
   o19x6738, o19x6648] q19x11f1Part0137 q19x11f1Part0138 q19x11f1Part0139 q19x11f1Part0140)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0142 : Tree := (.leaf [o19x6668, o19x5660, o19x6735])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0143 : Tree := (.leaf [o19x6737])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0144 : Tree := (.leaf [o19x6737])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0145 : Tree := (.leaf [o19x6689,o19x6714,o19x5725])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0146 : Tree := (.split [o19x5755, o19x5657, o19x6626,
    o19x6736, o19x6711, o19x5690, o19x6742, o19x6726,
   o19x6729, o19x5685] q19x11f1Part0142 q19x11f1Part0143 q19x11f1Part0144 q19x11f1Part0145)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0147 : Tree := (.split [o19x5731, o19x6710, o19x6716,
    o19x5758, o19x5782, o19x5767, o19x5711, o19x6721,
   o19x5963, o19x5769, o19x6722, o19x6700, o19x6653, o19x5771, o19x6670, o19x6712, o19x6717,
   o19x6725, o19x5872, o19x5783, o19x5669, o19x6734, o19x6728, o19x5761, o19x6731, o19x6646]
    q19x11f1Part0131 q19x11f1Part0136 q19x11f1Part0141 q19x11f1Part0146)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0148 : Tree := (.leaf [o19x6668])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0149 : Tree := (.leaf [o19x5810,o19x5778,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0150 : Tree := (.leaf [o19x6668])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0151 : Tree := (.leaf [o19x5778,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0152 : Tree := (.split [o19x5702, o19x5660, o19x6628,
    o19x6747, o19x6653, o19x5862] q19x11f1Part0148 q19x11f1Part0149 q19x11f1Part0150
    q19x11f1Part0151)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0153 : Tree := (.leaf [o19x5660, o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0154 : Tree := (.leaf [o19x6732,o19x5780,o19x5928])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0155 : Tree := (.leaf [o19x6732,o19x5711,o19x5780,o19x5928])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0156 : Tree := (.leaf
    [o19x6732,o19x5780,o19x6748,o19x5790,o19x5928,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0157 : Tree := (.split [o19x6710, o19x5810, o19x5778,
    o19x6001, o19x6726, o19x6727, o19x5775, o19x5791,
   o19x5773] q19x11f1Part0153 q19x11f1Part0154 q19x11f1Part0155 q19x11f1Part0156)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0158 : Tree := (.leaf [o19x5702, o19x6626, o19x5862])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0159 : Tree := (.leaf [o19x5778])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0160 : Tree := (.leaf [o19x5731,o19x5758,o19x6700])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0161 : Tree := (.leaf [o19x5778])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0162 : Tree := (.split [o19x6710, o19x6716, o19x5660,
    o19x5711, o19x5810, o19x6653, o19x6001, o19x6727,
   o19x5791, o19x6646] q19x11f1Part0158 q19x11f1Part0159 q19x11f1Part0160 q19x11f1Part0161)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0163 : Tree := (.leaf [o19x5702, o19x6747])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0164 : Tree := (.leaf [o19x6710,o19x5810,o19x6749,o19x5775])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0165 : Tree := (.leaf [o19x5702,o19x5660,o19x5810])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0166 : Tree := (.leaf [o19x5702,o19x5810,o19x6750])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0167 : Tree := (.split [o19x6628, o19x5648, o19x6748,
    o19x5663, o19x5778, o19x6001, o19x5791, o19x5640,
   o19x5773, o19x5684] q19x11f1Part0163 q19x11f1Part0164 q19x11f1Part0165 q19x11f1Part0166)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0168 : Tree := (.split [o19x6689, o19x5755, o19x5657,
    o19x6714, o19x6719, o19x6720, o19x5768, o19x6711,
   o19x6745, o19x5769, o19x6722, o19x5725, o19x5690, o19x5771, o19x6724, o19x5756, o19x6717,
   o19x5729, o19x5720, o19x6746, o19x6635, o19x5786, o19x6715, o19x5910, o19x5764, o19x5685]
    q19x11f1Part0152 q19x11f1Part0157 q19x11f1Part0162 q19x11f1Part0167)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0169 : Tree := (.split [o19x5728, o19x6688, o19x6684,
    o19x5724, o19x5715, o19x6669, o19x6627, o19x5661,
   o19x6703, o19x5717, o19x6704, o19x5750, o19x5691, o19x6654, o19x6705, o19x5806, o19x5751,
   o19x6706, o19x6707, o19x5809, o19x6708, o19x6709, o19x5726, o19x5752, o19x6685]
    q19x11f1Part0105 q19x11f1Part0126 q19x11f1Part0147 q19x11f1Part0168)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0170 : Tree := (.leaf [o19x5737, o19x5801])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0171 : Tree := (.leaf [o19x5800,o19x6675,o19x5801,o19x5870])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0172 : Tree := (.leaf [o19x5801,o19x5870])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0173 : Tree := (.leaf [o19x5737,o19x5801])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0174 : Tree := (.split [o19x6568, o19x6651,
   o19x5660, o19x6671, o19x6627, o19x5661, o19x6606] q19x11f1Part0170 q19x11f1Part0171
    q19x11f1Part0172 q19x11f1Part0173)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0175 : Tree := (.leaf [o19x6671])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0176 : Tree := (.leaf [o19x6684])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0177 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0178 : Tree := (.leaf [o19x6684])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0179 : Tree := (.split
    [o19x6688,o19x5724,o19x5811,o19x6710,o19x5660,o19x5754] q19x11f1Part0175 q19x11f1Part0176
    q19x11f1Part0177 q19x11f1Part0178)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0180 : Tree := (.leaf [o19x5661,
   o19x6606])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0181 : Tree := (.leaf [o19x6710,o19x6721,o19x6766])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0182 : Tree := (.leaf [o19x6721,o19x6766])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0183 : Tree := (.leaf [o19x6688,o19x6710])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0184 : Tree := (.split [o19x6568, o19x5811, o19x6651,
    o19x5800, o19x5801, o19x5870, o19x6765] q19x11f1Part0180 q19x11f1Part0181 q19x11f1Part0182
    q19x11f1Part0183)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0185 : Tree := (.leaf [o19x5690])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0186 : Tree := (.leaf [o19x6688])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0187 : Tree := (.leaf [o19x6688])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0188 : Tree := (.leaf [o19x5724,o19x5690])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0189 : Tree := (.split [o19x6671, o19x6627, o19x5661,
    o19x6681, o19x6675, o19x6635, o19x6767, o19x5941,
   o19x5671] q19x11f1Part0185 q19x11f1Part0186 q19x11f1Part0187 q19x11f1Part0188)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0190 : Tree := (.split [o19x6673, o19x5728, o19x6650,
   o19x5716, o19x6759, o19x6760, o19x5795, o19x5689, o19x5796, o19x6653, o19x6761, o19x5593,
   o19x5663, o19x6762, o19x5664, o19x6690, o19x6631, o19x6763, o19x6735, o19x6699, o19x5816,
   o19x6637, o19x6764, o19x6696, o19x6649, o19x5686, o19x6695] q19x11f1Part0174 q19x11f1Part0179
    q19x11f1Part0184 q19x11f1Part0189)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0191 : Tree := (.leaf [o19x5796])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0192 : Tree := (.leaf [o19x6737])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0193 : Tree := (.leaf [o19x5796])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0195 : Tree := (.split [o19x6673, o19x5801,
   o19x6735, o19x6769] q19x11f1Part0191 q19x11f1Part0192 q19x11f1Part0193 q19x11f1Part0194)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0196 : Tree := (.leaf [o19x6673,
   o19x5717])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0197 : Tree := (.leaf [o19x6673,o19x5717])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0198 : Tree := (.leaf [o19x6673,o19x6770])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0199 : Tree := (.leaf [o19x5963,o19x5717])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0200 : Tree := (.split [o19x6744, o19x6722, o19x6704,
    o19x5771, o19x6707, o19x6769, o19x6737] q19x11f1Part0196 q19x11f1Part0197 q19x11f1Part0198
    q19x11f1Part0199)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0201 : Tree := (.leaf [o19x6735])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0205 : Tree := (.split [o19x6673,o19x5801,o19x6769,o19x6737]
    q19x11f1Part0201 q19x11f1Part0202 q19x11f1Part0203 q19x11f1Part0204)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0206 : Tree := (.leaf [o19x6769])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0207 : Tree := (.leaf [o19x6737])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0208 : Tree := (.leaf [o19x6769,o19x6737])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0210 : Tree := (.split [o19x5702,o19x5782,o19x5717,o19x5771]
    q19x11f1Part0206 q19x11f1Part0207 q19x11f1Part0208 q19x11f1Part0209)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0211 : Tree := (.split [o19x5728, o19x6688, o19x6684,
    o19x5724, o19x6710, o19x6716, o19x6669, o19x5661,
   o19x6692, o19x5767, o19x6721, o19x6653, o19x5691, o19x5763, o19x5872, o19x5805, o19x5798,
   o19x6708, o19x5761, o19x5752, o19x6768, o19x5807, o19x6648] q19x11f1Part0195 q19x11f1Part0200
    q19x11f1Part0205 q19x11f1Part0210)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0212 : Tree := (.leaf [o19x6554])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0213 : Tree := (.leaf [o19x6710,o19x6737])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0214 : Tree := (.leaf [o19x6554,o19x6737,o19x5799])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0215 : Tree := (.leaf [o19x6710,o19x6631])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0216 : Tree := (.split [o19x6568, o19x5795, o19x5593,
    o19x6765, o19x5686, o19x6772] q19x11f1Part0212 q19x11f1Part0213 q19x11f1Part0214
    q19x11f1Part0215)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0217 : Tree := (.leaf [o19x6688])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0218 : Tree := (.leaf [o19x6688])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0219 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0220 : Tree := (.leaf [o19x6688])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0221 : Tree := (.split [o19x6684, o19x5724, o19x5782,
    o19x5767, o19x5800, o19x5803, o19x6773, o19x6014] q19x11f1Part0217 q19x11f1Part0218
    q19x11f1Part0219 q19x11f1Part0220)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0226 : Tree := (.split [o19x6568, o19x5724, o19x5586,
    o19x5767, o19x6774, o19x6775, o19x5593, o19x6765,
   o19x6737, o19x6773] q19x11f1Part0222 q19x11f1Part0223 q19x11f1Part0224 q19x11f1Part0225)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0227 : Tree := (.leaf [o19x6684])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0228 : Tree := (.leaf [o19x6684])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0229 : Tree := (.leaf [o19x6684])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0230 : Tree := (.leaf [o19x6684])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0231 : Tree := (.split
    [o19x6688,o19x5724,o19x6710,o19x5767,o19x6653,o19x5593,o19x5803] q19x11f1Part0227
    q19x11f1Part0228 q19x11f1Part0229 q19x11f1Part0230)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0232 : Tree := (.split [o19x6673, o19x5728, o19x5811,
    o19x6716, o19x6650, o19x6669, o19x6721, o19x6759,
   o19x5689, o19x5796, o19x5741, o19x6771, o19x5663, o19x5763, o19x5801, o19x5872, o19x5870,
   o19x6766, o19x5797, o19x6769, o19x6637, o19x6764, o19x5941, o19x6696, o19x5802]
    q19x11f1Part0216 q19x11f1Part0221 q19x11f1Part0226 q19x11f1Part0231)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0233 : Tree := (.leaf [o19x6681])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0234 : Tree := (.leaf [o19x5728])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0235 : Tree := (.leaf [o19x5728])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0236 : Tree := (.leaf [o19x6681])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0237 : Tree := (.split [o19x6650, o19x5733, o19x5796,
    o19x5690, o19x5719, o19x6761, o19x6762, o19x5606, o19x5667,
   o19x6635, o19x6699, o19x6637, o19x5738] q19x11f1Part0233 q19x11f1Part0234 q19x11f1Part0235
    q19x11f1Part0236)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0238 : Tree := (.leaf [o19x6713,
   o19x5725, o19x5720])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0239 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0240 : Tree := (.leaf [o19x6713])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0241 : Tree := (.leaf [o19x6713,o19x5725,o19x5720])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0242 : Tree := (.split [o19x5728, o19x6710, o19x5750,
    o19x6761, o19x5691, o19x6699, o19x5761] q19x11f1Part0238 q19x11f1Part0239 q19x11f1Part0240
    q19x11f1Part0241)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0243 : Tree := (.leaf
    [o19x6673,o19x5728,o19x5796,o19x5801,o19x6699,o19x6769])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0244 : Tree := (.leaf [o19x6590])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0246 : Tree := (.leaf [o19x6637])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0247 : Tree := (.leaf [o19x6590])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0248 : Tree := (.split [o19x5728, o19x6710, o19x6713,
    o19x5725, o19x5691, o19x5720, o19x6699, o19x6636,
   o19x5882] q19x11f1Part0244 q19x11f1Part0245 q19x11f1Part0246 q19x11f1Part0247)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0249 : Tree := (.split [o19x6688, o19x5702, o19x6684,
    o19x5724, o19x6626, o19x5660, o19x6669, o19x6671,
   o19x6627, o19x5661, o19x5716, o19x6675, o19x5718, o19x5689, o19x6776, o19x6653, o19x6735,
   o19x5941, o19x6639, o19x5813, o19x6691, o19x5678, o19x5709, o19x5812, o19x5754]
    q19x11f1Part0237 q19x11f1Part0242 q19x11f1Part0243 q19x11f1Part0248)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0250 : Tree := (.split [o19x6668, o19x5731, o19x5723,
    o19x5715, o19x5708, o19x5758, o19x5662, o19x6697,
   o19x6741, o19x6703, o19x6700, o19x5744, o19x6670, o19x6712, o19x6654, o19x6630, o19x5703,
   o19x6751, o19x6633, o19x5669, o19x5670, o19x6752, o19x6753, o19x6754, o19x5694, o19x6742,
   o19x5772, o19x6663, o19x6755, o19x6756, o19x6757, o19x5732, o19x6645, o19x5848, o19x5793,
   o19x6685, o19x6647, o19x6758, o19x5794, o19x6667] q19x11f1Part0190 q19x11f1Part0211
    q19x11f1Part0232 q19x11f1Part0249)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0251 : Tree := (.leaf [o19x6692, o19x6785])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0252 : Tree := (.leaf [o19x6786,o19x5718,o19x6785,o19x6787])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0253 : Tree := (.leaf [o19x6692,o19x6785])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0254 : Tree := (.leaf [o19x6785,o19x6787])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0255 : Tree := (.split [o19x5824, o19x5688,
   o19x6626, o19x5708, o19x6627, o19x5661, o19x5636] q19x11f1Part0251 q19x11f1Part0252
    q19x11f1Part0253 q19x11f1Part0254)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0256 : Tree := (.leaf [o19x5708])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0257 : Tree := (.leaf [o19x5724])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0258 : Tree := (.leaf [o19x5724])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0259 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0260 : Tree := (.split
    [o19x5728,o19x6684,o19x6788,o19x5755,o19x6626,o19x6685] q19x11f1Part0256 q19x11f1Part0257
    q19x11f1Part0258 q19x11f1Part0259)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0261 : Tree := (.leaf [o19x6653])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0262 : Tree := (.leaf [o19x5728])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0263 : Tree := (.leaf [o19x6684,o19x6653])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0264 : Tree := (.leaf [o19x5728])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0265 : Tree := (.split [o19x5708, o19x6627, o19x5661,
    o19x5727, o19x5718, o19x5669, o19x6789, o19x6790,
   o19x6640] q19x11f1Part0261 q19x11f1Part0262 q19x11f1Part0263 q19x11f1Part0264)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0266 : Tree := (.leaf [o19x6627,
   o19x5636])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0267 : Tree := (.leaf [o19x5755,o19x5768,o19x5830])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0268 : Tree := (.leaf [o19x5728,o19x5755])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0269 : Tree := (.leaf [o19x5768,o19x5830])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0270 : Tree := (.split [o19x5824, o19x6788, o19x5688,
    o19x6786, o19x6785, o19x6787, o19x5975] q19x11f1Part0266 q19x11f1Part0267 q19x11f1Part0268
    q19x11f1Part0269)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0271 : Tree := (.split [o19x5714, o19x6688, o19x5687,
   o19x6652, o19x5899, o19x6760, o19x5795, o19x5690, o19x6676, o19x6784, o19x5821, o19x6629,
   o19x5766, o19x6655, o19x6630, o19x5823, o19x5665, o19x5862, o19x5905, o19x6752, o19x5804,
   o19x6753, o19x5736, o19x5747, o19x6649, o19x5686, o19x6702] q19x11f1Part0255 q19x11f1Part0260
    q19x11f1Part0265 q19x11f1Part0270)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0272 : Tree := (.leaf [o19x6784])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0273 : Tree := (.leaf [o19x5778])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0274 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0275 : Tree := (.leaf [o19x6784])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0276 : Tree := (.split [o19x5714, o19x6785,
   o19x5862, o19x5825] q19x11f1Part0272 q19x11f1Part0273 q19x11f1Part0274 q19x11f1Part0275)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0277 : Tree := (.leaf [o19x5714,
   o19x6703])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0278 : Tree := (.leaf [o19x5714,o19x6703])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0279 : Tree := (.leaf [o19x6745,o19x6703])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0280 : Tree := (.leaf [o19x5714,o19x6794])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0281 : Tree := (.split [o19x6750, o19x5769, o19x5750,
    o19x6717, o19x5825, o19x5778, o19x5809] q19x11f1Part0277 q19x11f1Part0278 q19x11f1Part0279
    q19x11f1Part0280)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0282 : Tree := (.leaf [o19x5825])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0283 : Tree := (.leaf [o19x5778])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0284 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0285 : Tree := (.leaf [o19x5825,o19x5778])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0286 : Tree := (.split [o19x6668,o19x6719,o19x6703,o19x6717]
    q19x11f1Part0282 q19x11f1Part0283 q19x11f1Part0284 q19x11f1Part0285)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0287 : Tree := (.leaf [o19x5862])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0288 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0289 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0290 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0291 : Tree := (.split [o19x5714,o19x6785,o19x5825,o19x5778]
    q19x11f1Part0287 q19x11f1Part0288 q19x11f1Part0289 q19x11f1Part0290)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0292 : Tree := (.split [o19x5728, o19x6688, o19x6684,
    o19x5724, o19x5755, o19x5657, o19x5715, o19x6627,
   o19x5737, o19x6720, o19x5768, o19x5690, o19x6748, o19x6724, o19x6654, o19x6791, o19x6792,
   o19x6709, o19x6715, o19x5726, o19x6793, o19x5684, o19x5641] q19x11f1Part0276 q19x11f1Part0281
    q19x11f1Part0286 q19x11f1Part0291)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0293 : Tree := (.leaf [o19x5727])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0294 : Tree := (.leaf [o19x6688])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0295 : Tree := (.leaf [o19x5727])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0296 : Tree := (.leaf [o19x6688])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0297 : Tree := (.split [o19x5687, o19x6682, o19x6784,
    o19x6653, o19x5821, o19x6683, o19x6677, o19x5766, o19x6632,
   o19x5669, o19x5905, o19x5804, o19x6693] q19x11f1Part0293 q19x11f1Part0294 q19x11f1Part0295
    q19x11f1Part0296)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0298 : Tree := (.leaf [o19x5884,
   o19x6700, o19x6670])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0299 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0300 : Tree := (.leaf [o19x5884,o19x6700,o19x6670])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0301 : Tree := (.leaf [o19x5884])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0302 : Tree := (.split [o19x6688, o19x5755, o19x6704,
    o19x5766, o19x6654, o19x5905, o19x6715] q19x11f1Part0298 q19x11f1Part0299 q19x11f1Part0300
    q19x11f1Part0301)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0303 : Tree := (.leaf [o19x5659])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0304 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0305 : Tree := (.leaf [o19x5659])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0306 : Tree := (.leaf [o19x5804])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0307 : Tree := (.split [o19x6688, o19x5755, o19x5884,
    o19x6700, o19x6670, o19x6654, o19x5905, o19x5607,
   o19x6797] q19x11f1Part0303 q19x11f1Part0304 q19x11f1Part0305 q19x11f1Part0306)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0308 : Tree := (.leaf
    [o19x5714,o19x6688,o19x6784,o19x6785,o19x5905,o19x5825])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0309 : Tree := (.split [o19x5728, o19x6668, o19x6684,
    o19x5724, o19x6626, o19x5660, o19x5715, o19x5708,
   o19x6627, o19x5661, o19x6652, o19x6675, o19x5718, o19x5788, o19x5690, o19x6676, o19x5862,
   o19x6638, o19x6680, o19x6795, o19x6790, o19x5682, o19x6796, o19x5753, o19x6685]
    q19x11f1Part0297 q19x11f1Part0302 q19x11f1Part0307 q19x11f1Part0308)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0310 : Tree := (.leaf [o19x5568])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0311 : Tree := (.leaf [o19x5755,o19x5778])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0312 : Tree := (.leaf [o19x5755,o19x5665])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0313 : Tree := (.leaf [o19x5568,o19x5778,o19x6800])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0314 : Tree := (.split [o19x5824, o19x6760, o19x6655,
    o19x5975, o19x6649, o19x5833] q19x11f1Part0310 q19x11f1Part0311 q19x11f1Part0312
    q19x11f1Part0313)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0315 : Tree := (.leaf [o19x5728])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0316 : Tree := (.leaf [o19x5728])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0317 : Tree := (.leaf [o19x5728])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0318 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0319 : Tree := (.split [o19x6684, o19x5724, o19x6719,
    o19x6720, o19x6786, o19x6801, o19x6802, o19x5826] q19x11f1Part0315 q19x11f1Part0316
    q19x11f1Part0317 q19x11f1Part0318)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0320 : Tree := (.leaf [o19x5724])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0321 : Tree := (.leaf [o19x5724])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0322 : Tree := (.leaf [o19x5724])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0323 : Tree := (.leaf [o19x5724])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0324 : Tree := (.split
    [o19x5728,o19x6684,o19x5755,o19x6720,o19x5690,o19x6655,o19x6801] q19x11f1Part0320
    q19x11f1Part0321 q19x11f1Part0322 q19x11f1Part0323)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0325 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0326 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0327 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0328 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0329 : Tree := (.split [o19x5824, o19x6684, o19x6803,
    o19x6720, o19x5901, o19x5949, o19x6655, o19x5778,
   o19x5975, o19x5826] q19x11f1Part0325 q19x11f1Part0326 q19x11f1Part0327 q19x11f1Part0328)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0330 : Tree := (.split [o19x5714, o19x6688, o19x5687,
    o19x6788, o19x5657, o19x5715, o19x5768, o19x5899,
   o19x6676, o19x6784, o19x6748, o19x6785, o19x6724, o19x6798, o19x5829, o19x6630, o19x5830,
   o19x6787, o19x6752, o19x5825, o19x5804, o19x5736, o19x6790, o19x5747, o19x6799]
    q19x11f1Part0314 q19x11f1Part0319 q19x11f1Part0324 q19x11f1Part0329)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0331 : Tree := (.split [o19x6686, o19x5702, o19x6689,
    o19x6669, o19x6671, o19x6714, o19x5749, o19x6628,
   o19x5648, o19x5717, o19x5725, o19x6747, o19x5691, o19x5663, o19x5729, o19x5720, o19x6777,
   o19x5815, o19x5666, o19x5797, o19x6635, o19x6778, o19x5789, o19x5816, o19x6660, o19x5787,
   o19x6779, o19x5675, o19x6780, o19x5699, o19x6781, o19x5977, o19x5817, o19x5818, o19x5683,
   o19x6782, o19x5754, o19x5820, o19x5765, o19x6783] q19x11f1Part0271 q19x11f1Part0292
    q19x11f1Part0309 q19x11f1Part0330)
/-- Generated certificate helper. -/
noncomputable def q19x11f1Part0332 : Tree := (.split [] q19x11f1Part0084
    q19x11f1Part0169 q19x11f1Part0250 q19x11f1Part0331)

/-- Generated certificate tree. -/
noncomputable def q19x11f1 : Tree := q19x11f1Part0332
theorem okq19x11f1 : (covered 19 dirs19 (5, 3, 3) (-1, 0, 0) (0, 1, 1) q19x11f1 |||
  (sunMask% [
      "128000000218z18/240000000b0006102z57/49008z21/40900004z89/80000100000808z34/1z",
      "178/4z190/1z67/4a000000086z19/900000002c00184z58/12z26/2z105/302z20/4000000000",
      "10020408z14/1z77/40001z72/2z47/4z216/10000000001z28/b00061000000000100020002z4",
      "7/8z124/4z26/4z21/402z22/1z64/4z67/20000000004z61/8z147/4z21/10000008z20/55b00",
      "0000c97z18/5b90aa4006e05dc71044z15/1z17/8z19/832100000642z14/1212000004z97/80a",
      "4202908z24/908000400010000000400020401z22/2z174/10008z49/1z35/2z45/4z14/2z34/1",
      "0000000008z17/4z21/5az19/1b81771cz60/2z56/5z17/4z24/4008z11/2z319/8z94/8z80/10",
      "ez31/6e05dc7z195/1z95/41z24/4z44/14z15/2z54/1z94/1z135/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
