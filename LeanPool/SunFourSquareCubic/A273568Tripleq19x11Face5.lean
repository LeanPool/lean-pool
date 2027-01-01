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
noncomputable def q19x11f5_part_0000 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0001 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0002 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0003 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0004 : Tree := (.leaf [o19x6696])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0005 : Tree := (.leaf [o19x6766,o19x6964])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0006 : Tree := (.split [o19x5864, o19x6607, o19x6710,
    o19x6650,
   o19x5711, o19x6810, o19x6963] q19x11f5_part_0002 q19x11f5_part_0003 q19x11f5_part_0004
    q19x11f5_part_0005)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0007 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0008 : Tree := (.leaf [o19x5864, o19x6568])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0009 : Tree := (.leaf [o19x6710,o19x5652])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0010 : Tree := (.leaf [o19x6568,o19x6626])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0011 : Tree := (.leaf [o19x6568])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0012 : Tree := (.split [o19x5582, o19x5583, o19x6650,
    o19x5708, o19x6810, o19x6670, o19x6965, o19x5870,
   o19x5852, o19x6696, o19x5843, o19x6966] q19x11f5_part_0008 q19x11f5_part_0009 q19x11f5_part_0010
    q19x11f5_part_0011)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0013 : Tree := (.leaf [o19x5582, o19x6810, o19x6766,
    o19x5652, o19x6963, o19x5843])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0014 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0015 : Tree := (.leaf [o19x5728,o19x5582,o19x6712,o19x6740])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0016 : Tree := (.leaf [o19x5728,o19x6712,o19x6766,o19x6740])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0017 : Tree := (.split [o19x6710, o19x6650, o19x5711,
    o19x6670, o19x6964, o19x6554, o19x5852, o19x6967] q19x11f5_part_0013 q19x11f5_part_0014
    q19x11f5_part_0015 q19x11f5_part_0016)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0018 : Tree := (.split [o19x6716, o19x6571, o19x5586,
    o19x5835, o19x5612, o19x6741, o19x5990, o19x6775,
   o19x5869, o19x5872, o19x6579, o19x5751, o19x6961, o19x6737, o19x5599, o19x5842, o19x6726,
   o19x6840, o19x6755, o19x6844, o19x6962] q19x11f5_part_0006 q19x11f5_part_0007 q19x11f5_part_0012
    q19x11f5_part_0017)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0019 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0020 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0021 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0022 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0023 : Tree := (.leaf
    [o19x6650,o19x6554,o19x5852,o19x5842,o19x6755])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0024 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0025 : Tree := (.split [o19x6571, o19x5711, o19x5869,
    o19x6712, o19x6911, o19x5872, o19x6914, o19x6737,
   o19x6840, o19x6968, o19x5943] q19x11f5_part_0021 q19x11f5_part_0022 q19x11f5_part_0023
    q19x11f5_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0026 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0027 : Tree := (.split [o19x6710, o19x6716, o19x5586,
    o19x5835, o19x5612, o19x5856, o19x5990, o19x6766,
   o19x6964, o19x5751, o19x6740, o19x6912, o19x6726, o19x6002, o19x6844, o19x5996, o19x6967]
    q19x11f5_part_0019 q19x11f5_part_0020 q19x11f5_part_0025 q19x11f5_part_0026)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0028 : Tree := (.split [o19x6673, o19x5811, o19x6589,
    o19x6837, o19x5782, o19x5982, o19x6617,
    o19x6759, o19x6723, o19x5881, o19x5796, o19x5740, o19x6818, o19x6957, o19x6774, o19x5741,
    o19x5880, o19x5861, o19x6836, o19x5739, o19x5874, o19x6699, o19x6769, o19x5984, o19x6839,
    o19x6764, o19x6865, o19x5617, o19x5604, o19x6958, o19x6959, o19x6728, o19x5575, o19x5859,
    o19x5986, o19x5867, o19x6960, o19x5989, o19x5794, o19x5876] q19x11f5_part_0000
    q19x11f5_part_0001 q19x11f5_part_0018 q19x11f5_part_0027)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0029 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0030 : Tree := (.leaf [o19x6626, o19x6961, o19x5986])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0031 : Tree := (.leaf [o19x6626,o19x6961,o19x5986])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0032 : Tree := (.leaf [o19x6626])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0033 : Tree := (.leaf [o19x6961,o19x5986])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0034 : Tree := (.split [o19x6568,
   o19x5582, o19x6571, o19x5662, o19x6957, o19x5741, o19x6771, o19x5663, o19x5877, o19x6840,
   o19x6972] q19x11f5_part_0030 q19x11f5_part_0031 q19x11f5_part_0032 q19x11f5_part_0033)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0035 : Tree := (.leaf [o19x5662, o19x5741, o19x6771,
    o19x6972])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0036 : Tree := (.leaf [o19x6710,o19x5741])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0037 : Tree := (.leaf
    [o19x5662,o19x6745,o19x5741,o19x6771,o19x6972])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0038 : Tree := (.leaf
    [o19x6669,o19x6745,o19x6771,o19x5663,o19x6731,o19x6972])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0039 : Tree := (.split [o19x5582, o19x6571, o19x5982,
    o19x6957, o19x6712, o19x6554, o19x6740, o19x6961,
   o19x6973, o19x5599, o19x6840, o19x5986] q19x11f5_part_0035 q19x11f5_part_0036 q19x11f5_part_0037
    q19x11f5_part_0038)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0040 : Tree := (.leaf [o19x6571, o19x5877])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0041 : Tree := (.leaf [o19x6571,o19x6731])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0042 : Tree := (.leaf [o19x6850,o19x6851,o19x6731])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0043 : Tree := (.leaf [o19x6731])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0044 : Tree := (.split [o19x6568, o19x5731, o19x5582,
    o19x6669, o19x5662, o19x5741, o19x6771, o19x6637,
   o19x6742, o19x5897, o19x6972] q19x11f5_part_0040 q19x11f5_part_0041 q19x11f5_part_0042
    q19x11f5_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0045 : Tree := (.leaf [o19x6571, o19x6637,
   o19x5986])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0046 : Tree := (.leaf [o19x5724,o19x6571,o19x5767,o19x5982])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0047 : Tree := (.leaf [o19x5724,o19x5767,o19x5749])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0048 : Tree := (.leaf [o19x5724,o19x5767,o19x5982,o19x5749])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0049 : Tree := (.split [o19x5731, o19x6669, o19x5662,
    o19x6745, o19x6700, o19x6771, o19x6712, o19x6961,
   o19x6973, o19x6742, o19x5897, o19x6731, o19x5685, o19x6972] q19x11f5_part_0045 q19x11f5_part_0046
    q19x11f5_part_0047 q19x11f5_part_0048)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0050 : Tree := (.split [o19x5728, o19x5811, o19x6650,
    o19x5708, o19x5586,
   o19x6837, o19x5835, o19x5612, o19x5990, o19x6971, o19x5881, o19x5796, o19x5740, o19x5869,
   o19x5763, o19x5801, o19x6579, o19x5870, o19x6593, o19x5874, o19x6765, o19x5984, o19x6764,
   o19x6696, o19x5617, o19x5842, o19x6958, o19x6726, o19x6844, o19x5876] q19x11f5_part_0034
    q19x11f5_part_0039 q19x11f5_part_0044 q19x11f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0051 : Tree := (.leaf [o19x6840])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0052 : Tree := (.leaf [o19x6840,o19x5996])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0053 : Tree := (.leaf [o19x6669,o19x5767])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0054 : Tree := (.leaf [o19x6669,o19x5767,o19x5996])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0055 : Tree := (.split [o19x5728, o19x6710, o19x6650,
    o19x6571, o19x5586, o19x5758, o19x5835, o19x5796,
   o19x6911, o19x5763, o19x5984, o19x5842] q19x11f5_part_0051 q19x11f5_part_0052 q19x11f5_part_0053
    q19x11f5_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0056 : Tree := (.leaf [o19x6571, o19x5835])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0057 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0058 : Tree := (.leaf [o19x5728,o19x6669,o19x6725])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0059 : Tree := (.leaf [o19x5728,o19x6669,o19x6725])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0060 : Tree := (.split [o19x6710, o19x5586, o19x5758,
    o19x5767, o19x6736, o19x5777, o19x5781, o19x5769,
   o19x5880, o19x6911, o19x5861, o19x6836, o19x5984, o19x6959, o19x5930, o19x6977]
    q19x11f5_part_0056 q19x11f5_part_0057 q19x11f5_part_0058 q19x11f5_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0061 : Tree := (.leaf [o19x6971, o19x5796, o19x6771,
   o19x5897, o19x5685, o19x6972])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0062 : Tree := (.leaf [o19x5796,o19x6911,o19x5996])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0063 : Tree := (.leaf
    [o19x5749,o19x6971,o19x5796,o19x6771,o19x6751,o19x5685])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0064 : Tree := (.leaf [o19x6911,o19x6751,o19x6013,o19x5996])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0065 : Tree := (.split [o19x5728, o19x6650, o19x6669,
    o19x5586, o19x5758, o19x5767, o19x5662, o19x5763,
   o19x5870, o19x6746, o19x5984, o19x5842, o19x6978] q19x11f5_part_0061 q19x11f5_part_0062
    q19x11f5_part_0063 q19x11f5_part_0064)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0066 : Tree := (.leaf [o19x6650, o19x5586, o19x5777,
    o19x5984])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0067 : Tree := (.leaf
    [o19x5586,o19x5777,o19x5745,o19x5984,o19x6977])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0068 : Tree := (.leaf [o19x6650,o19x5586,o19x5745,o19x5670])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0069 : Tree := (.leaf [o19x5777,o19x5745,o19x5670])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0070 : Tree := (.split [o19x5728, o19x6669, o19x5758,
    o19x5767, o19x6736, o19x5769, o19x6911, o19x5763,
   o19x6725, o19x5870, o19x6766, o19x6746] q19x11f5_part_0066 q19x11f5_part_0067 q19x11f5_part_0068
    q19x11f5_part_0069)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0071 : Tree := (.split [o19x5731, o19x5724, o19x5811,
    o19x5982, o19x6721, o19x6745, o19x5612, o19x6617,
   o19x6723, o19x5990, o19x5881, o19x5740, o19x6818, o19x6957, o19x5692, o19x6712, o19x6593,
   o19x5783, o19x6964, o19x5874, o19x6740, o19x6917, o19x6912, o19x6973, o19x6764, o19x6974,
   o19x6726, o19x6002, o19x6844, o19x5859, o19x5986, o19x6731, o19x5807, o19x6975, o19x6976]
    q19x11f5_part_0055 q19x11f5_part_0060 q19x11f5_part_0065 q19x11f5_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0072 : Tree := (.leaf [o19x5984])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0073 : Tree := (.leaf [o19x5984])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0074 : Tree := (.leaf [o19x5797,o19x6667])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0075 : Tree := (.leaf [o19x5724,o19x5767,o19x5941,o19x6667])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0076 : Tree := (.split [o19x6568, o19x5582, o19x5612,
    o19x6971, o19x5741, o19x6554] q19x11f5_part_0072 q19x11f5_part_0073 q19x11f5_part_0074
    q19x11f5_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0077 : Tree := (.leaf [o19x5582, o19x6971, o19x5881])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0078 : Tree := (.leaf [o19x6971,o19x5881,o19x6980])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0079 : Tree := (.leaf [o19x6668,o19x6971,o19x6980,o19x6667])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0080 : Tree := (.leaf [o19x6668,o19x6667])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0081 : Tree := (.split [o19x5724, o19x5767, o19x6745,
    o19x6746, o19x5874, o19x6973, o19x5807, o19x5876] q19x11f5_part_0077 q19x11f5_part_0078
    q19x11f5_part_0079 q19x11f5_part_0080)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0082 : Tree := (.leaf [o19x6971])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0083 : Tree := (.leaf [o19x6971])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0084 : Tree := (.leaf [o19x5715])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0085 : Tree := (.leaf [o19x5715])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0086 : Tree := (.split [o19x6568, o19x6668, o19x5724,
    o19x5767, o19x5741, o19x5703, o19x5797, o19x6667] q19x11f5_part_0082 q19x11f5_part_0083
    q19x11f5_part_0084 q19x11f5_part_0085)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0087 : Tree := (.leaf [o19x5703])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0089 : Tree := (.leaf [o19x5715,o19x5703])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0090 : Tree := (.leaf [o19x5715,o19x5703])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0091 : Tree := (.split [o19x6668, o19x5724, o19x5767,
    o19x6745, o19x6766, o19x5670, o19x6746, o19x6667] q19x11f5_part_0087 q19x11f5_part_0088
    q19x11f5_part_0089 q19x11f5_part_0090)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0092 : Tree := (.split [o19x5728, o19x5731, o19x5811,
    o19x6650, o19x5708, o19x6669, o19x5586, o19x5758,
   o19x5662, o19x5749, o19x5796, o19x6700, o19x5744, o19x6771, o19x5663, o19x6712, o19x6654,
   o19x5763, o19x5801, o19x6579, o19x5870, o19x6751, o19x6765, o19x6637, o19x6764, o19x6742,
   o19x6696, o19x5842, o19x6726, o19x6979, o19x5676, o19x6731, o19x6648, o19x6014, o19x6856]
    q19x11f5_part_0076 q19x11f5_part_0081 q19x11f5_part_0086 q19x11f5_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0093 : Tree := (.leaf [o19x5982, o19x5876])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0094 : Tree := (.leaf [o19x5982])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0095 : Tree := (.leaf [o19x6668,o19x5744])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0096 : Tree := (.leaf [o19x5982,o19x5691])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0097 : Tree := (.split [o19x5811, o19x6650,
   o19x5708, o19x5586, o19x5662, o19x5749, o19x5612, o19x6771, o19x5663, o19x6742, o19x6696,
   o19x5842, o19x6014, o19x6667] q19x11f5_part_0093 q19x11f5_part_0094 q19x11f5_part_0095
    q19x11f5_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0098 : Tree := (.leaf [o19x5811, o19x6650, o19x5708,
    o19x5586, o19x5612, o19x5769, o19x5990, o19x5842])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0099 : Tree := (.leaf
    [o19x6688,o19x6692,o19x6736,o19x5777,o19x5612,o19x6617])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0100 : Tree := (.leaf
    [o19x6688,o19x5708,o19x6692,o19x5612,o19x6617,o19x5842])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0101 : Tree := (.leaf [o19x6688,o19x6692,o19x6736])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0102 : Tree := (.split [o19x5982, o19x5662, o19x5881,
    o19x6981, o19x6629, o19x6911, o19x6974, o19x6915] q19x11f5_part_0098 q19x11f5_part_0099
    q19x11f5_part_0100 q19x11f5_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0103 : Tree := (.leaf [o19x5586, o19x5612])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0104 : Tree := (.leaf [o19x6688])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0105 : Tree := (.leaf [o19x6688])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0106 : Tree := (.leaf [o19x6688])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0107 : Tree := (.split [o19x6668, o19x6684, o19x6650,
    o19x5708, o19x5662, o19x5749, o19x5744, o19x6696,
   o19x6014, o19x6667] q19x11f5_part_0103 q19x11f5_part_0104 q19x11f5_part_0105 q19x11f5_part_0106)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0108 : Tree := (.leaf [o19x6014])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0109 : Tree := (.leaf [o19x6736])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0110 : Tree := (.leaf [o19x5661,o19x6653,o19x5744])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0111 : Tree := (.leaf [o19x5661,o19x5717,o19x6653])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0112 : Tree := (.split [o19x6688,o19x6668,o19x6684,o19x5708]
    q19x11f5_part_0108 q19x11f5_part_0109 q19x11f5_part_0110 q19x11f5_part_0111)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0113 : Tree := (.split [o19x5728, o19x5731, o19x5724,
    o19x6669, o19x5758, o19x5767, o19x6721, o19x6745,
   o19x6722, o19x6700, o19x5692, o19x6712, o19x5763, o19x6725, o19x5870, o19x6766, o19x5759,
   o19x5783, o19x5670, o19x6746, o19x6753, o19x6013, o19x6708, o19x6844, o19x6756, o19x5897,
   o19x5677, o19x6731, o19x5807, o19x6648, o19x6975, o19x6687] q19x11f5_part_0097 q19x11f5_part_0102
    q19x11f5_part_0107 q19x11f5_part_0112)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0114 : Tree := (.split [o19x6673, o19x6716, o19x5782,
    o19x5784, o19x5856, o19x6759, o19x5771, o19x6775,
   o19x5872, o19x6913, o19x6914, o19x5803, o19x5751, o19x5786, o19x5983, o19x6769, o19x6737,
   o19x6814, o19x6839, o19x5991, o19x6743, o19x6770, o19x6728, o19x6685, o19x6773, o19x5995,
   o19x6969, o19x6970, o19x6962] q19x11f5_part_0050 q19x11f5_part_0071 q19x11f5_part_0092
    q19x11f5_part_0113)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0115 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0116 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0117 : Tree := (.leaf
    [o19x5728,o19x6669,o19x5740,o19x5803,o19x5984,o19x5995,o19x6962])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0118 : Tree := (.leaf [o19x6987,o19x5995])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0119 : Tree := (.split [o19x6673, o19x5612, o19x5856,
    o19x6617,
   o19x6759, o19x5990, o19x6619, o19x6818, o19x5880, o19x5949, o19x6593, o19x6769, o19x6839,
   o19x6865] q19x11f5_part_0115 q19x11f5_part_0116 q19x11f5_part_0117 q19x11f5_part_0118)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0120 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0121 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0122 : Tree := (.leaf [o19x5654,o19x6759,o19x6619,o19x6818])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0123 : Tree := (.leaf
    [o19x6686,o19x5717,o19x6704,o19x6790,o19x5987,o19x6642])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0124 : Tree := (.split [o19x6987, o19x5610, o19x5620,
    o19x5643, o19x5780, o19x5612, o19x6616, o19x6617,
   o19x6722, o19x5990, o19x5796, o19x6008, o19x5819] q19x11f5_part_0120 q19x11f5_part_0121
    q19x11f5_part_0122 q19x11f5_part_0123)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0125 : Tree := (.leaf [o19x6818, o19x6593, o19x6769])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0126 : Tree := (.leaf [o19x5780,o19x6838])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0127 : Tree := (.leaf [o19x6593,o19x6769,o19x5914])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0128 : Tree := (.leaf [o19x6688,o19x5780])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0129 : Tree := (.split [o19x6673, o19x5728, o19x6669,
    o19x5612, o19x5856, o19x6617, o19x6759, o19x5990,
   o19x6619, o19x5949, o19x5745, o19x6705, o19x5803, o19x6865, o19x5677, o19x5995, o19x6962]
    q19x11f5_part_0125 q19x11f5_part_0126 q19x11f5_part_0127 q19x11f5_part_0128)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0130 : Tree := (.leaf [o19x5612, o19x6617,
   o19x5990, o19x6619, o19x5925, o19x6838])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0131 : Tree := (.leaf
    [o19x6987,o19x5610,o19x5620,o19x6617,o19x5990])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0132 : Tree := (.leaf [o19x6688,o19x6669,o19x6619,o19x5995])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0133 : Tree := (.leaf [o19x6688,o19x5755,o19x5925,o19x6779])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0134 : Tree := (.split [o19x5728, o19x6686, o19x5643,
    o19x6732, o19x6697, o19x5780, o19x5717, o19x6704,
   o19x5949, o19x5745, o19x6705, o19x6678, o19x6781, o19x5819] q19x11f5_part_0130 q19x11f5_part_0131
    q19x11f5_part_0132 q19x11f5_part_0133)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0135 : Tree := (.split [o19x6710, o19x5982, o19x5777,
    o19x5784, o19x5781, o19x6900, o19x5881,
   o19x6015, o19x6981, o19x5801, o19x5759, o19x6740, o19x6734, o19x6974, o19x6001, o19x6728,
   o19x5859, o19x6009, o19x6984, o19x5994, o19x5735, o19x5942, o19x6885, o19x6977, o19x6793,
   o19x6985, o19x6970, o19x6986, o19x6976] q19x11f5_part_0119 q19x11f5_part_0124 q19x11f5_part_0129
    q19x11f5_part_0134)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0136 : Tree := (.leaf [o19x6589, o19x6617, o19x5990,
   o19x6916, o19x5794])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0137 : Tree := (.leaf
    [o19x6686,o19x5755,o19x5657,o19x6589,o19x5791,o19x6642,o19x6916])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0138 : Tree := (.leaf
    [o19x6686,o19x5755,o19x5657,o19x6642,o19x6916,o19x6970])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0139 : Tree := (.leaf
    [o19x6686,o19x5755,o19x5657,o19x5791,o19x6642,o19x6916,o19x5794])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0140 : Tree := (.split [o19x6987, o19x5610, o19x5620,
    o19x5987, o19x6005] q19x11f5_part_0136 q19x11f5_part_0137 q19x11f5_part_0138 q19x11f5_part_0139)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0145 : Tree := (.split [o19x6987, o19x5610, o19x5620,
    o19x5755, o19x5657, o19x6749, o19x6868, o19x5677,
   o19x5791, o19x6642, o19x6916, o19x6005] q19x11f5_part_0141 q19x11f5_part_0142 q19x11f5_part_0143
    q19x11f5_part_0144)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0146 : Tree := (.leaf [o19x6987, o19x5610, o19x5620])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0147 : Tree := (.leaf [o19x6987,o19x5610,o19x5620])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0148 : Tree := (.leaf [o19x5691,o19x6779])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0149 : Tree := (.leaf
    [o19x6684,o19x5691,o19x6903,o19x6838,o19x6779])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0150 : Tree := (.split [o19x6686, o19x5755, o19x5657,
    o19x6697, o19x5745, o19x5830, o19x5666, o19x5759,
   o19x6678, o19x5927, o19x5791, o19x6642, o19x6970] q19x11f5_part_0146 q19x11f5_part_0147
    q19x11f5_part_0148 q19x11f5_part_0149)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0151 : Tree := (.leaf [o19x6987,
   o19x6916])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0152 : Tree := (.leaf
    [o19x6987,o19x6749,o19x6868,o19x6916,o19x6005])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0153 : Tree := (.leaf [o19x6987])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0154 : Tree := (.leaf [o19x6697,o19x6749,o19x6868])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0155 : Tree := (.split [o19x5610, o19x5620, o19x6686,
    o19x5723, o19x5755, o19x5657, o19x6714, o19x5830,
   o19x5666, o19x5759, o19x6903, o19x5927, o19x6988, o19x6779, o19x5791] q19x11f5_part_0151
    q19x11f5_part_0152 q19x11f5_part_0153 q19x11f5_part_0154)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0156 : Tree := (.split [o19x5643, o19x6710, o19x6720,
    o19x5982, o19x6732, o19x5777, o19x5780, o19x5784,
   o19x5781, o19x6616, o19x6900, o19x5717, o19x6722, o19x5881, o19x5725, o19x5949, o19x5925,
   o19x6787, o19x5950, o19x5919, o19x6919, o19x6001, o19x6623, o19x6906, o19x6008, o19x6790,
   o19x5732, o19x6781, o19x5735, o19x5942, o19x6885, o19x5819, o19x5764, o19x5935]
    q19x11f5_part_0140 q19x11f5_part_0145 q19x11f5_part_0150 q19x11f5_part_0155)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0157 : Tree := (.leaf [o19x6673, o19x6741, o19x6617,
   o19x5990, o19x5949, o19x6769, o19x6743])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0158 : Tree := (.leaf [o19x5780,o19x5856,o19x5717,o19x5949])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0159 : Tree := (.leaf
    [o19x6673,o19x5661,o19x6741,o19x5717,o19x6769,o19x6743,o19x6648])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0160 : Tree := (.leaf
    [o19x5661,o19x5780,o19x5717,o19x6653,o19x5949,o19x5763,o19x6779,o19x6648])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0161 : Tree := (.split [o19x5982, o19x5777, o19x6744,
    o19x6900, o19x5881, o19x6015,
   o19x5669, o19x5803, o19x6770, o19x6685, o19x5754] q19x11f5_part_0157 q19x11f5_part_0158
    q19x11f5_part_0159 q19x11f5_part_0160)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0162 : Tree := (.leaf [o19x6770, o19x6685])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0163 : Tree := (.leaf [o19x5755,o19x5725,o19x5791])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0164 : Tree := (.leaf [o19x5661,o19x6685])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0165 : Tree := (.leaf
    [o19x5755,o19x5661,o19x5791,o19x6729,o19x5754])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0166 : Tree := (.split [o19x5982, o19x5777, o19x5780,
    o19x6616, o19x6900, o19x5717, o19x5881, o19x6015,
   o19x5691, o19x5949, o19x5669, o19x6779] q19x11f5_part_0162 q19x11f5_part_0163 q19x11f5_part_0164
    q19x11f5_part_0165)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0167 : Tree := (.leaf [o19x6673, o19x5982, o19x6741,
   o19x6769])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0168 : Tree := (.leaf
    [o19x5982,o19x5777,o19x6900,o19x5881,o19x5949,o19x6779])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0169 : Tree := (.leaf
    [o19x6684,o19x5715,o19x5708,o19x6692,o19x6741])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0170 : Tree := (.leaf [o19x6684,o19x5715,o19x5777,o19x6741])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0171 : Tree := (.split [o19x6627, o19x5661, o19x6744,
    o19x5717, o19x6653, o19x5691, o19x6670, o19x5763,
   o19x5669, o19x6743, o19x5726, o19x6685, o19x6648] q19x11f5_part_0167 q19x11f5_part_0168
    q19x11f5_part_0169 q19x11f5_part_0170)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0172 : Tree := (.leaf [o19x5982, o19x5881, o19x6653,
    o19x6670,
   o19x6648])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0173 : Tree := (.leaf
    [o19x5982,o19x5881,o19x6670,o19x5791,o19x6729,o19x6648])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0174 : Tree := (.leaf [o19x6684,o19x6653,o19x5763,o19x6648])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0175 : Tree := (.leaf
    [o19x6684,o19x5881,o19x6653,o19x5791,o19x6729,o19x6648])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0176 : Tree := (.split [o19x5755, o19x6627, o19x5661,
    o19x5777, o19x6616, o19x6900, o19x5717, o19x5691,
   o19x5669, o19x6779, o19x5726, o19x5754] q19x11f5_part_0172 q19x11f5_part_0173 q19x11f5_part_0174
    q19x11f5_part_0175)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0177 : Tree := (.split [o19x5728, o19x6688, o19x6710,
    o19x6669, o19x5784, o19x5963, o19x6722, o19x6704,
   o19x6712, o19x6654, o19x5745, o19x5759, o19x5670, o19x6740, o19x6734, o19x6708, o19x6728,
   o19x6781, o19x5995] q19x11f5_part_0161 q19x11f5_part_0166 q19x11f5_part_0171 q19x11f5_part_0176)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0178 : Tree := (.leaf [o19x5925, o19x6001])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0179 : Tree := (.leaf [o19x6689,o19x6001])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0180 : Tree := (.leaf [o19x6627])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0181 : Tree := (.leaf [o19x6689,o19x6001])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0182 : Tree := (.split [o19x5982, o19x6732, o19x5784,
    o19x5881, o19x6903] q19x11f5_part_0178 q19x11f5_part_0179 q19x11f5_part_0180 q19x11f5_part_0181)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0183 : Tree := (.leaf [o19x5784])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0184 : Tree := (.leaf [o19x5784])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0185 : Tree := (.leaf [o19x5784])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0187 : Tree := (.split
    [o19x6689,o19x6684,o19x6714,o19x6732,o19x5881,o19x6903,o19x6001] q19x11f5_part_0183
    q19x11f5_part_0184 q19x11f5_part_0185 q19x11f5_part_0186)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0188 : Tree := (.leaf [o19x6732, o19x5784,
   o19x5669])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0189 : Tree := (.leaf [o19x6689,o19x6732,o19x5725,o19x6001])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0190 : Tree := (.leaf [o19x6684,o19x5669,o19x6740])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0191 : Tree := (.leaf
    [o19x6689,o19x6684,o19x6714,o19x6732,o19x6001])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0192 : Tree := (.split [o19x6627, o19x5661, o19x5881,
    o19x6629, o19x5726, o19x5754] q19x11f5_part_0188 q19x11f5_part_0189 q19x11f5_part_0190
    q19x11f5_part_0191)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0193 : Tree := (.leaf [o19x5881])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0195 : Tree := (.leaf [o19x5754])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0196 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0197 : Tree := (.split
    [o19x6689,o19x6684,o19x6714,o19x5661,o19x6732,o19x6001] q19x11f5_part_0193 q19x11f5_part_0194
    q19x11f5_part_0195 q19x11f5_part_0196)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0198 : Tree := (.split [o19x5728, o19x6688, o19x6710,
    o19x5755, o19x5657, o19x6697, o19x5777, o19x5780,
   o19x5781, o19x6616, o19x6900, o19x5717, o19x6722, o19x5691, o19x6694, o19x6654, o19x5745,
   o19x5759, o19x6705, o19x6734, o19x6779, o19x5775, o19x5791, o19x6729, o19x5819, o19x5764]
    q19x11f5_part_0182 q19x11f5_part_0187 q19x11f5_part_0192 q19x11f5_part_0197)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0199 : Tree := (.split [o19x5731, o19x6907, o19x5724,
    o19x6716, o19x5758, o19x5782, o19x5767, o19x6736,
   o19x6721, o19x6703, o19x5769, o19x6723, o19x6700, o19x6774, o19x6911, o19x6717, o19x6725,
   o19x5872, o19x6914, o19x6766, o19x5783, o19x6964, o19x6746, o19x6737, o19x6917, o19x5941,
   o19x6726, o19x6738, o19x6844, o19x6915, o19x6730, o19x5761, o19x6982, o19x6017, o19x6733,
   o19x5997, o19x5752, o19x5827, o19x6923, o19x6731, o19x6909, o19x6983, o19x6960, o19x5960,
   o19x6687] q19x11f5_part_0135 q19x11f5_part_0156 q19x11f5_part_0177 q19x11f5_part_0198)
/-- Generated certificate helper. -/
noncomputable def q19x11f5_part_0200 : Tree := (.split [] q19x11f5_part_0028
    q19x11f5_part_0029 q19x11f5_part_0114 q19x11f5_part_0199)

/-- Generated certificate tree. -/
noncomputable def q19x11f5 : Tree := q19x11f5_part_0200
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
