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


/-- Subdivision tree `q19x11f5` for the tripleq19x11face5 case. -/
noncomputable def q19x11f5Part0000 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0001 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0002 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0003 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0004 : Tree := (.leaf [o19x6696])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0005 : Tree := (.leaf [o19x6766,o19x6964])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0006 : Tree := (.split [o19x5864, o19x6607, o19x6710,
    o19x6650,
   o19x5711, o19x6810, o19x6963] q19x11f5Part0002 q19x11f5Part0003 q19x11f5Part0004
    q19x11f5Part0005)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0007 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0008 : Tree := (.leaf [o19x5864, o19x6568])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0009 : Tree := (.leaf [o19x6710,o19x5652])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0010 : Tree := (.leaf [o19x6568,o19x6626])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0011 : Tree := (.leaf [o19x6568])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0012 : Tree := (.split [o19x5582, o19x5583, o19x6650,
    o19x5708, o19x6810, o19x6670, o19x6965, o19x5870,
   o19x5852, o19x6696, o19x5843, o19x6966] q19x11f5Part0008 q19x11f5Part0009 q19x11f5Part0010
    q19x11f5Part0011)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0013 : Tree := (.leaf [o19x5582, o19x6810, o19x6766,
    o19x5652, o19x6963, o19x5843])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0014 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0015 : Tree := (.leaf [o19x5728,o19x5582,o19x6712,o19x6740])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0016 : Tree := (.leaf [o19x5728,o19x6712,o19x6766,o19x6740])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0017 : Tree := (.split [o19x6710, o19x6650, o19x5711,
    o19x6670, o19x6964, o19x6554, o19x5852, o19x6967] q19x11f5Part0013 q19x11f5Part0014
    q19x11f5Part0015 q19x11f5Part0016)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0018 : Tree := (.split [o19x6716, o19x6571, o19x5586,
    o19x5835, o19x5612, o19x6741, o19x5990, o19x6775,
   o19x5869, o19x5872, o19x6579, o19x5751, o19x6961, o19x6737, o19x5599, o19x5842, o19x6726,
   o19x6840, o19x6755, o19x6844, o19x6962] q19x11f5Part0006 q19x11f5Part0007 q19x11f5Part0012
    q19x11f5Part0017)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0019 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0020 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0021 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0022 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0023 : Tree := (.leaf
    [o19x6650,o19x6554,o19x5852,o19x5842,o19x6755])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0024 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0025 : Tree := (.split [o19x6571, o19x5711, o19x5869,
    o19x6712, o19x6911, o19x5872, o19x6914, o19x6737,
   o19x6840, o19x6968, o19x5943] q19x11f5Part0021 q19x11f5Part0022 q19x11f5Part0023
    q19x11f5Part0024)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0026 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0027 : Tree := (.split [o19x6710, o19x6716, o19x5586,
    o19x5835, o19x5612, o19x5856, o19x5990, o19x6766,
   o19x6964, o19x5751, o19x6740, o19x6912, o19x6726, o19x6002, o19x6844, o19x5996, o19x6967]
    q19x11f5Part0019 q19x11f5Part0020 q19x11f5Part0025 q19x11f5Part0026)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0028 : Tree := (.split [o19x6673, o19x5811, o19x6589,
    o19x6837, o19x5782, o19x5982, o19x6617,
    o19x6759, o19x6723, o19x5881, o19x5796, o19x5740, o19x6818, o19x6957, o19x6774, o19x5741,
    o19x5880, o19x5861, o19x6836, o19x5739, o19x5874, o19x6699, o19x6769, o19x5984, o19x6839,
    o19x6764, o19x6865, o19x5617, o19x5604, o19x6958, o19x6959, o19x6728, o19x5575, o19x5859,
    o19x5986, o19x5867, o19x6960, o19x5989, o19x5794, o19x5876] q19x11f5Part0000
    q19x11f5Part0001 q19x11f5Part0018 q19x11f5Part0027)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0029 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0030 : Tree := (.leaf [o19x6626, o19x6961, o19x5986])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0031 : Tree := (.leaf [o19x6626,o19x6961,o19x5986])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0032 : Tree := (.leaf [o19x6626])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0033 : Tree := (.leaf [o19x6961,o19x5986])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0034 : Tree := (.split [o19x6568,
   o19x5582, o19x6571, o19x5662, o19x6957, o19x5741, o19x6771, o19x5663, o19x5877, o19x6840,
   o19x6972] q19x11f5Part0030 q19x11f5Part0031 q19x11f5Part0032 q19x11f5Part0033)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0035 : Tree := (.leaf [o19x5662, o19x5741, o19x6771,
    o19x6972])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0036 : Tree := (.leaf [o19x6710,o19x5741])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0037 : Tree := (.leaf
    [o19x5662,o19x6745,o19x5741,o19x6771,o19x6972])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0038 : Tree := (.leaf
    [o19x6669,o19x6745,o19x6771,o19x5663,o19x6731,o19x6972])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0039 : Tree := (.split [o19x5582, o19x6571, o19x5982,
    o19x6957, o19x6712, o19x6554, o19x6740, o19x6961,
   o19x6973, o19x5599, o19x6840, o19x5986] q19x11f5Part0035 q19x11f5Part0036 q19x11f5Part0037
    q19x11f5Part0038)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0040 : Tree := (.leaf [o19x6571, o19x5877])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0041 : Tree := (.leaf [o19x6571,o19x6731])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0042 : Tree := (.leaf [o19x6850,o19x6851,o19x6731])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0043 : Tree := (.leaf [o19x6731])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0044 : Tree := (.split [o19x6568, o19x5731, o19x5582,
    o19x6669, o19x5662, o19x5741, o19x6771, o19x6637,
   o19x6742, o19x5897, o19x6972] q19x11f5Part0040 q19x11f5Part0041 q19x11f5Part0042
    q19x11f5Part0043)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0045 : Tree := (.leaf [o19x6571, o19x6637,
   o19x5986])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0046 : Tree := (.leaf [o19x5724,o19x6571,o19x5767,o19x5982])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0047 : Tree := (.leaf [o19x5724,o19x5767,o19x5749])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0048 : Tree := (.leaf [o19x5724,o19x5767,o19x5982,o19x5749])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0049 : Tree := (.split [o19x5731, o19x6669, o19x5662,
    o19x6745, o19x6700, o19x6771, o19x6712, o19x6961,
   o19x6973, o19x6742, o19x5897, o19x6731, o19x5685, o19x6972] q19x11f5Part0045 q19x11f5Part0046
    q19x11f5Part0047 q19x11f5Part0048)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0050 : Tree := (.split [o19x5728, o19x5811, o19x6650,
    o19x5708, o19x5586,
   o19x6837, o19x5835, o19x5612, o19x5990, o19x6971, o19x5881, o19x5796, o19x5740, o19x5869,
   o19x5763, o19x5801, o19x6579, o19x5870, o19x6593, o19x5874, o19x6765, o19x5984, o19x6764,
   o19x6696, o19x5617, o19x5842, o19x6958, o19x6726, o19x6844, o19x5876] q19x11f5Part0034
    q19x11f5Part0039 q19x11f5Part0044 q19x11f5Part0049)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0051 : Tree := (.leaf [o19x6840])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0052 : Tree := (.leaf [o19x6840,o19x5996])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0053 : Tree := (.leaf [o19x6669,o19x5767])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0054 : Tree := (.leaf [o19x6669,o19x5767,o19x5996])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0055 : Tree := (.split [o19x5728, o19x6710, o19x6650,
    o19x6571, o19x5586, o19x5758, o19x5835, o19x5796,
   o19x6911, o19x5763, o19x5984, o19x5842] q19x11f5Part0051 q19x11f5Part0052 q19x11f5Part0053
    q19x11f5Part0054)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0056 : Tree := (.leaf [o19x6571, o19x5835])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0057 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0058 : Tree := (.leaf [o19x5728,o19x6669,o19x6725])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0059 : Tree := (.leaf [o19x5728,o19x6669,o19x6725])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0060 : Tree := (.split [o19x6710, o19x5586, o19x5758,
    o19x5767, o19x6736, o19x5777, o19x5781, o19x5769,
   o19x5880, o19x6911, o19x5861, o19x6836, o19x5984, o19x6959, o19x5930, o19x6977]
    q19x11f5Part0056 q19x11f5Part0057 q19x11f5Part0058 q19x11f5Part0059)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0061 : Tree := (.leaf [o19x6971, o19x5796, o19x6771,
   o19x5897, o19x5685, o19x6972])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0062 : Tree := (.leaf [o19x5796,o19x6911,o19x5996])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0063 : Tree := (.leaf
    [o19x5749,o19x6971,o19x5796,o19x6771,o19x6751,o19x5685])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0064 : Tree := (.leaf [o19x6911,o19x6751,o19x6013,o19x5996])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0065 : Tree := (.split [o19x5728, o19x6650, o19x6669,
    o19x5586, o19x5758, o19x5767, o19x5662, o19x5763,
   o19x5870, o19x6746, o19x5984, o19x5842, o19x6978] q19x11f5Part0061 q19x11f5Part0062
    q19x11f5Part0063 q19x11f5Part0064)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0066 : Tree := (.leaf [o19x6650, o19x5586, o19x5777,
    o19x5984])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0067 : Tree := (.leaf
    [o19x5586,o19x5777,o19x5745,o19x5984,o19x6977])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0068 : Tree := (.leaf [o19x6650,o19x5586,o19x5745,o19x5670])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0069 : Tree := (.leaf [o19x5777,o19x5745,o19x5670])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0070 : Tree := (.split [o19x5728, o19x6669, o19x5758,
    o19x5767, o19x6736, o19x5769, o19x6911, o19x5763,
   o19x6725, o19x5870, o19x6766, o19x6746] q19x11f5Part0066 q19x11f5Part0067 q19x11f5Part0068
    q19x11f5Part0069)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0071 : Tree := (.split [o19x5731, o19x5724, o19x5811,
    o19x5982, o19x6721, o19x6745, o19x5612, o19x6617,
   o19x6723, o19x5990, o19x5881, o19x5740, o19x6818, o19x6957, o19x5692, o19x6712, o19x6593,
   o19x5783, o19x6964, o19x5874, o19x6740, o19x6917, o19x6912, o19x6973, o19x6764, o19x6974,
   o19x6726, o19x6002, o19x6844, o19x5859, o19x5986, o19x6731, o19x5807, o19x6975, o19x6976]
    q19x11f5Part0055 q19x11f5Part0060 q19x11f5Part0065 q19x11f5Part0070)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0072 : Tree := (.leaf [o19x5984])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0073 : Tree := (.leaf [o19x5984])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0074 : Tree := (.leaf [o19x5797,o19x6667])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0075 : Tree := (.leaf [o19x5724,o19x5767,o19x5941,o19x6667])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0076 : Tree := (.split [o19x6568, o19x5582, o19x5612,
    o19x6971, o19x5741, o19x6554] q19x11f5Part0072 q19x11f5Part0073 q19x11f5Part0074
    q19x11f5Part0075)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0077 : Tree := (.leaf [o19x5582, o19x6971, o19x5881])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0078 : Tree := (.leaf [o19x6971,o19x5881,o19x6980])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0079 : Tree := (.leaf [o19x6668,o19x6971,o19x6980,o19x6667])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0080 : Tree := (.leaf [o19x6668,o19x6667])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0081 : Tree := (.split [o19x5724, o19x5767, o19x6745,
    o19x6746, o19x5874, o19x6973, o19x5807, o19x5876] q19x11f5Part0077 q19x11f5Part0078
    q19x11f5Part0079 q19x11f5Part0080)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0082 : Tree := (.leaf [o19x6971])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0083 : Tree := (.leaf [o19x6971])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0084 : Tree := (.leaf [o19x5715])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0085 : Tree := (.leaf [o19x5715])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0086 : Tree := (.split [o19x6568, o19x6668, o19x5724,
    o19x5767, o19x5741, o19x5703, o19x5797, o19x6667] q19x11f5Part0082 q19x11f5Part0083
    q19x11f5Part0084 q19x11f5Part0085)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0087 : Tree := (.leaf [o19x5703])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0089 : Tree := (.leaf [o19x5715,o19x5703])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0090 : Tree := (.leaf [o19x5715,o19x5703])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0091 : Tree := (.split [o19x6668, o19x5724, o19x5767,
    o19x6745, o19x6766, o19x5670, o19x6746, o19x6667] q19x11f5Part0087 q19x11f5Part0088
    q19x11f5Part0089 q19x11f5Part0090)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0092 : Tree := (.split [o19x5728, o19x5731, o19x5811,
    o19x6650, o19x5708, o19x6669, o19x5586, o19x5758,
   o19x5662, o19x5749, o19x5796, o19x6700, o19x5744, o19x6771, o19x5663, o19x6712, o19x6654,
   o19x5763, o19x5801, o19x6579, o19x5870, o19x6751, o19x6765, o19x6637, o19x6764, o19x6742,
   o19x6696, o19x5842, o19x6726, o19x6979, o19x5676, o19x6731, o19x6648, o19x6014, o19x6856]
    q19x11f5Part0076 q19x11f5Part0081 q19x11f5Part0086 q19x11f5Part0091)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0093 : Tree := (.leaf [o19x5982, o19x5876])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0094 : Tree := (.leaf [o19x5982])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0095 : Tree := (.leaf [o19x6668,o19x5744])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0096 : Tree := (.leaf [o19x5982,o19x5691])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0097 : Tree := (.split [o19x5811, o19x6650,
   o19x5708, o19x5586, o19x5662, o19x5749, o19x5612, o19x6771, o19x5663, o19x6742, o19x6696,
   o19x5842, o19x6014, o19x6667] q19x11f5Part0093 q19x11f5Part0094 q19x11f5Part0095
    q19x11f5Part0096)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0098 : Tree := (.leaf [o19x5811, o19x6650, o19x5708,
    o19x5586, o19x5612, o19x5769, o19x5990, o19x5842])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0099 : Tree := (.leaf
    [o19x6688,o19x6692,o19x6736,o19x5777,o19x5612,o19x6617])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0100 : Tree := (.leaf
    [o19x6688,o19x5708,o19x6692,o19x5612,o19x6617,o19x5842])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0101 : Tree := (.leaf [o19x6688,o19x6692,o19x6736])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0102 : Tree := (.split [o19x5982, o19x5662, o19x5881,
    o19x6981, o19x6629, o19x6911, o19x6974, o19x6915] q19x11f5Part0098 q19x11f5Part0099
    q19x11f5Part0100 q19x11f5Part0101)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0103 : Tree := (.leaf [o19x5586, o19x5612])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0104 : Tree := (.leaf [o19x6688])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0105 : Tree := (.leaf [o19x6688])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0106 : Tree := (.leaf [o19x6688])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0107 : Tree := (.split [o19x6668, o19x6684, o19x6650,
    o19x5708, o19x5662, o19x5749, o19x5744, o19x6696,
   o19x6014, o19x6667] q19x11f5Part0103 q19x11f5Part0104 q19x11f5Part0105 q19x11f5Part0106)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0108 : Tree := (.leaf [o19x6014])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0109 : Tree := (.leaf [o19x6736])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0110 : Tree := (.leaf [o19x5661,o19x6653,o19x5744])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0111 : Tree := (.leaf [o19x5661,o19x5717,o19x6653])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0112 : Tree := (.split [o19x6688,o19x6668,o19x6684,o19x5708]
    q19x11f5Part0108 q19x11f5Part0109 q19x11f5Part0110 q19x11f5Part0111)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0113 : Tree := (.split [o19x5728, o19x5731, o19x5724,
    o19x6669, o19x5758, o19x5767, o19x6721, o19x6745,
   o19x6722, o19x6700, o19x5692, o19x6712, o19x5763, o19x6725, o19x5870, o19x6766, o19x5759,
   o19x5783, o19x5670, o19x6746, o19x6753, o19x6013, o19x6708, o19x6844, o19x6756, o19x5897,
   o19x5677, o19x6731, o19x5807, o19x6648, o19x6975, o19x6687] q19x11f5Part0097 q19x11f5Part0102
    q19x11f5Part0107 q19x11f5Part0112)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0114 : Tree := (.split [o19x6673, o19x6716, o19x5782,
    o19x5784, o19x5856, o19x6759, o19x5771, o19x6775,
   o19x5872, o19x6913, o19x6914, o19x5803, o19x5751, o19x5786, o19x5983, o19x6769, o19x6737,
   o19x6814, o19x6839, o19x5991, o19x6743, o19x6770, o19x6728, o19x6685, o19x6773, o19x5995,
   o19x6969, o19x6970, o19x6962] q19x11f5Part0050 q19x11f5Part0071 q19x11f5Part0092
    q19x11f5Part0113)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0115 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0116 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0117 : Tree := (.leaf
    [o19x5728,o19x6669,o19x5740,o19x5803,o19x5984,o19x5995,o19x6962])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0118 : Tree := (.leaf [o19x6987,o19x5995])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0119 : Tree := (.split [o19x6673, o19x5612, o19x5856,
    o19x6617,
   o19x6759, o19x5990, o19x6619, o19x6818, o19x5880, o19x5949, o19x6593, o19x6769, o19x6839,
   o19x6865] q19x11f5Part0115 q19x11f5Part0116 q19x11f5Part0117 q19x11f5Part0118)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0120 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0121 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0122 : Tree := (.leaf [o19x5654,o19x6759,o19x6619,o19x6818])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0123 : Tree := (.leaf
    [o19x6686,o19x5717,o19x6704,o19x6790,o19x5987,o19x6642])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0124 : Tree := (.split [o19x6987, o19x5610, o19x5620,
    o19x5643, o19x5780, o19x5612, o19x6616, o19x6617,
   o19x6722, o19x5990, o19x5796, o19x6008, o19x5819] q19x11f5Part0120 q19x11f5Part0121
    q19x11f5Part0122 q19x11f5Part0123)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0125 : Tree := (.leaf [o19x6818, o19x6593, o19x6769])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0126 : Tree := (.leaf [o19x5780,o19x6838])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0127 : Tree := (.leaf [o19x6593,o19x6769,o19x5914])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0128 : Tree := (.leaf [o19x6688,o19x5780])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0129 : Tree := (.split [o19x6673, o19x5728, o19x6669,
    o19x5612, o19x5856, o19x6617, o19x6759, o19x5990,
   o19x6619, o19x5949, o19x5745, o19x6705, o19x5803, o19x6865, o19x5677, o19x5995, o19x6962]
    q19x11f5Part0125 q19x11f5Part0126 q19x11f5Part0127 q19x11f5Part0128)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0130 : Tree := (.leaf [o19x5612, o19x6617,
   o19x5990, o19x6619, o19x5925, o19x6838])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0131 : Tree := (.leaf
    [o19x6987,o19x5610,o19x5620,o19x6617,o19x5990])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0132 : Tree := (.leaf [o19x6688,o19x6669,o19x6619,o19x5995])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0133 : Tree := (.leaf [o19x6688,o19x5755,o19x5925,o19x6779])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0134 : Tree := (.split [o19x5728, o19x6686, o19x5643,
    o19x6732, o19x6697, o19x5780, o19x5717, o19x6704,
   o19x5949, o19x5745, o19x6705, o19x6678, o19x6781, o19x5819] q19x11f5Part0130 q19x11f5Part0131
    q19x11f5Part0132 q19x11f5Part0133)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0135 : Tree := (.split [o19x6710, o19x5982, o19x5777,
    o19x5784, o19x5781, o19x6900, o19x5881,
   o19x6015, o19x6981, o19x5801, o19x5759, o19x6740, o19x6734, o19x6974, o19x6001, o19x6728,
   o19x5859, o19x6009, o19x6984, o19x5994, o19x5735, o19x5942, o19x6885, o19x6977, o19x6793,
   o19x6985, o19x6970, o19x6986, o19x6976] q19x11f5Part0119 q19x11f5Part0124 q19x11f5Part0129
    q19x11f5Part0134)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0136 : Tree := (.leaf [o19x6589, o19x6617, o19x5990,
   o19x6916, o19x5794])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0137 : Tree := (.leaf
    [o19x6686,o19x5755,o19x5657,o19x6589,o19x5791,o19x6642,o19x6916])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0138 : Tree := (.leaf
    [o19x6686,o19x5755,o19x5657,o19x6642,o19x6916,o19x6970])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0139 : Tree := (.leaf
    [o19x6686,o19x5755,o19x5657,o19x5791,o19x6642,o19x6916,o19x5794])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0140 : Tree := (.split [o19x6987, o19x5610, o19x5620,
    o19x5987, o19x6005] q19x11f5Part0136 q19x11f5Part0137 q19x11f5Part0138 q19x11f5Part0139)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0145 : Tree := (.split [o19x6987, o19x5610, o19x5620,
    o19x5755, o19x5657, o19x6749, o19x6868, o19x5677,
   o19x5791, o19x6642, o19x6916, o19x6005] q19x11f5Part0141 q19x11f5Part0142 q19x11f5Part0143
    q19x11f5Part0144)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0146 : Tree := (.leaf [o19x6987, o19x5610, o19x5620])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0147 : Tree := (.leaf [o19x6987,o19x5610,o19x5620])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0148 : Tree := (.leaf [o19x5691,o19x6779])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0149 : Tree := (.leaf
    [o19x6684,o19x5691,o19x6903,o19x6838,o19x6779])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0150 : Tree := (.split [o19x6686, o19x5755, o19x5657,
    o19x6697, o19x5745, o19x5830, o19x5666, o19x5759,
   o19x6678, o19x5927, o19x5791, o19x6642, o19x6970] q19x11f5Part0146 q19x11f5Part0147
    q19x11f5Part0148 q19x11f5Part0149)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0151 : Tree := (.leaf [o19x6987,
   o19x6916])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0152 : Tree := (.leaf
    [o19x6987,o19x6749,o19x6868,o19x6916,o19x6005])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0153 : Tree := (.leaf [o19x6987])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0154 : Tree := (.leaf [o19x6697,o19x6749,o19x6868])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0155 : Tree := (.split [o19x5610, o19x5620, o19x6686,
    o19x5723, o19x5755, o19x5657, o19x6714, o19x5830,
   o19x5666, o19x5759, o19x6903, o19x5927, o19x6988, o19x6779, o19x5791] q19x11f5Part0151
    q19x11f5Part0152 q19x11f5Part0153 q19x11f5Part0154)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0156 : Tree := (.split [o19x5643, o19x6710, o19x6720,
    o19x5982, o19x6732, o19x5777, o19x5780, o19x5784,
   o19x5781, o19x6616, o19x6900, o19x5717, o19x6722, o19x5881, o19x5725, o19x5949, o19x5925,
   o19x6787, o19x5950, o19x5919, o19x6919, o19x6001, o19x6623, o19x6906, o19x6008, o19x6790,
   o19x5732, o19x6781, o19x5735, o19x5942, o19x6885, o19x5819, o19x5764, o19x5935]
    q19x11f5Part0140 q19x11f5Part0145 q19x11f5Part0150 q19x11f5Part0155)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0157 : Tree := (.leaf [o19x6673, o19x6741, o19x6617,
   o19x5990, o19x5949, o19x6769, o19x6743])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0158 : Tree := (.leaf [o19x5780,o19x5856,o19x5717,o19x5949])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0159 : Tree := (.leaf
    [o19x6673,o19x5661,o19x6741,o19x5717,o19x6769,o19x6743,o19x6648])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0160 : Tree := (.leaf
    [o19x5661,o19x5780,o19x5717,o19x6653,o19x5949,o19x5763,o19x6779,o19x6648])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0161 : Tree := (.split [o19x5982, o19x5777, o19x6744,
    o19x6900, o19x5881, o19x6015,
   o19x5669, o19x5803, o19x6770, o19x6685, o19x5754] q19x11f5Part0157 q19x11f5Part0158
    q19x11f5Part0159 q19x11f5Part0160)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0162 : Tree := (.leaf [o19x6770, o19x6685])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0163 : Tree := (.leaf [o19x5755,o19x5725,o19x5791])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0164 : Tree := (.leaf [o19x5661,o19x6685])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0165 : Tree := (.leaf
    [o19x5755,o19x5661,o19x5791,o19x6729,o19x5754])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0166 : Tree := (.split [o19x5982, o19x5777, o19x5780,
    o19x6616, o19x6900, o19x5717, o19x5881, o19x6015,
   o19x5691, o19x5949, o19x5669, o19x6779] q19x11f5Part0162 q19x11f5Part0163 q19x11f5Part0164
    q19x11f5Part0165)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0167 : Tree := (.leaf [o19x6673, o19x5982, o19x6741,
   o19x6769])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0168 : Tree := (.leaf
    [o19x5982,o19x5777,o19x6900,o19x5881,o19x5949,o19x6779])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0169 : Tree := (.leaf
    [o19x6684,o19x5715,o19x5708,o19x6692,o19x6741])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0170 : Tree := (.leaf [o19x6684,o19x5715,o19x5777,o19x6741])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0171 : Tree := (.split [o19x6627, o19x5661, o19x6744,
    o19x5717, o19x6653, o19x5691, o19x6670, o19x5763,
   o19x5669, o19x6743, o19x5726, o19x6685, o19x6648] q19x11f5Part0167 q19x11f5Part0168
    q19x11f5Part0169 q19x11f5Part0170)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0172 : Tree := (.leaf [o19x5982, o19x5881, o19x6653,
    o19x6670,
   o19x6648])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0173 : Tree := (.leaf
    [o19x5982,o19x5881,o19x6670,o19x5791,o19x6729,o19x6648])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0174 : Tree := (.leaf [o19x6684,o19x6653,o19x5763,o19x6648])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0175 : Tree := (.leaf
    [o19x6684,o19x5881,o19x6653,o19x5791,o19x6729,o19x6648])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0176 : Tree := (.split [o19x5755, o19x6627, o19x5661,
    o19x5777, o19x6616, o19x6900, o19x5717, o19x5691,
   o19x5669, o19x6779, o19x5726, o19x5754] q19x11f5Part0172 q19x11f5Part0173 q19x11f5Part0174
    q19x11f5Part0175)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0177 : Tree := (.split [o19x5728, o19x6688, o19x6710,
    o19x6669, o19x5784, o19x5963, o19x6722, o19x6704,
   o19x6712, o19x6654, o19x5745, o19x5759, o19x5670, o19x6740, o19x6734, o19x6708, o19x6728,
   o19x6781, o19x5995] q19x11f5Part0161 q19x11f5Part0166 q19x11f5Part0171 q19x11f5Part0176)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0178 : Tree := (.leaf [o19x5925, o19x6001])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0179 : Tree := (.leaf [o19x6689,o19x6001])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0180 : Tree := (.leaf [o19x6627])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0181 : Tree := (.leaf [o19x6689,o19x6001])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0182 : Tree := (.split [o19x5982, o19x6732, o19x5784,
    o19x5881, o19x6903] q19x11f5Part0178 q19x11f5Part0179 q19x11f5Part0180 q19x11f5Part0181)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0183 : Tree := (.leaf [o19x5784])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0184 : Tree := (.leaf [o19x5784])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0185 : Tree := (.leaf [o19x5784])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0187 : Tree := (.split
    [o19x6689,o19x6684,o19x6714,o19x6732,o19x5881,o19x6903,o19x6001] q19x11f5Part0183
    q19x11f5Part0184 q19x11f5Part0185 q19x11f5Part0186)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0188 : Tree := (.leaf [o19x6732, o19x5784,
   o19x5669])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0189 : Tree := (.leaf [o19x6689,o19x6732,o19x5725,o19x6001])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0190 : Tree := (.leaf [o19x6684,o19x5669,o19x6740])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0191 : Tree := (.leaf
    [o19x6689,o19x6684,o19x6714,o19x6732,o19x6001])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0192 : Tree := (.split [o19x6627, o19x5661, o19x5881,
    o19x6629, o19x5726, o19x5754] q19x11f5Part0188 q19x11f5Part0189 q19x11f5Part0190
    q19x11f5Part0191)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0193 : Tree := (.leaf [o19x5881])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0195 : Tree := (.leaf [o19x5754])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0196 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0197 : Tree := (.split
    [o19x6689,o19x6684,o19x6714,o19x5661,o19x6732,o19x6001] q19x11f5Part0193 q19x11f5Part0194
    q19x11f5Part0195 q19x11f5Part0196)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0198 : Tree := (.split [o19x5728, o19x6688, o19x6710,
    o19x5755, o19x5657, o19x6697, o19x5777, o19x5780,
   o19x5781, o19x6616, o19x6900, o19x5717, o19x6722, o19x5691, o19x6694, o19x6654, o19x5745,
   o19x5759, o19x6705, o19x6734, o19x6779, o19x5775, o19x5791, o19x6729, o19x5819, o19x5764]
    q19x11f5Part0182 q19x11f5Part0187 q19x11f5Part0192 q19x11f5Part0197)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0199 : Tree := (.split [o19x5731, o19x6907, o19x5724,
    o19x6716, o19x5758, o19x5782, o19x5767, o19x6736,
   o19x6721, o19x6703, o19x5769, o19x6723, o19x6700, o19x6774, o19x6911, o19x6717, o19x6725,
   o19x5872, o19x6914, o19x6766, o19x5783, o19x6964, o19x6746, o19x6737, o19x6917, o19x5941,
   o19x6726, o19x6738, o19x6844, o19x6915, o19x6730, o19x5761, o19x6982, o19x6017, o19x6733,
   o19x5997, o19x5752, o19x5827, o19x6923, o19x6731, o19x6909, o19x6983, o19x6960, o19x5960,
   o19x6687] q19x11f5Part0135 q19x11f5Part0156 q19x11f5Part0177 q19x11f5Part0198)
/-- Generated certificate helper. -/
noncomputable def q19x11f5Part0200 : Tree := (.split [] q19x11f5Part0028
    q19x11f5Part0029 q19x11f5Part0114 q19x11f5Part0199)

/-- Generated certificate tree. -/
noncomputable def q19x11f5 : Tree := q19x11f5Part0200
theorem okq19x11f5 : (covered 19 dirs19 (5, 3, 3) (0, 0, -1) (1, 1, 0) q19x11f5 |||
  (sunMask% [
      "201d80000222z11/24200000006c02z36/4z23/400090001z16/1000004z15/4z54/2bz14/3000",
      "18004z62/80000001000000004z15/4z86/200000104z133/14000004z61/8z32/41z62/881600",
      "001024z11/9z12/84z18/4z39/11z26/1z120/16000000c000008z27/1z427/58z18/24z11/61z",
      "63/8z88/2119800002z15/200000000c001z18/508400020000002z122/18z18/8000000000200",
      "01z127/21008z164/cb7z11/12dd2dc5b96e00006e05dc7z58/721z20/643212100004z155/421",
      "z21/42000000004z392/8014z12/9701316e0000001b81771cz34/1z12/704100000608a208a01",
      "04z16/az19/82080000041z17/8z27/3040000000010000241a000002z175/1z147/1z21/20820",
      "0000104z16/2z28/45z16/28z82/25c04c5b80000006e05dc7z27/10000120000000480002z160",
      "/14408000801000002000000008z432/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
