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


/-- Subdivision tree `q19x11f2` for the tripleq19x11face2 case. -/
noncomputable def q19x11f2Part0000 : Tree := (.leaf [o19x6586])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0001 : Tree := (.leaf [o19x6587])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0002 : Tree := (.leaf [o19x6586,o19x6587])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0003 : Tree := (.leaf [o19x6586,o19x5868])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0004 : Tree := (.split [o19x5605, o19x5562, o19x5607,
    o19x5704, o19x6564] q19x11f2Part0000 q19x11f2Part0001 q19x11f2Part0002 q19x11f2Part0003)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0006 : Tree := (.leaf [o19x6589])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0009 : Tree := (.split
    [o19x5607,o19x5704,o19x6557,o19x6587,o19x5578,o19x6564] q19x11f2Part0005 q19x11f2Part0006
    q19x11f2Part0007 q19x11f2Part0008)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0010 : Tree := (.leaf [o19x6681])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0011 : Tree := (.leaf [o19x5578])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0012 : Tree := (.leaf [o19x6681])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0013 : Tree := (.leaf [o19x6681,o19x6586])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0014 : Tree := (.split [o19x6631,o19x5607,o19x5704]
    q19x11f2Part0010 q19x11f2Part0011 q19x11f2Part0012 q19x11f2Part0013)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0015 : Tree := (.leaf [o19x5562])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0016 : Tree := (.leaf [o19x5562])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0017 : Tree := (.leaf [o19x6631])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0018 : Tree := (.leaf [o19x5828])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0019 : Tree := (.split
    [o19x5605,o19x6651,o19x5584,o19x5704,o19x6586,o19x5868] q19x11f2Part0015 q19x11f2Part0016
    q19x11f2Part0017 q19x11f2Part0018)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0020 : Tree := (.split [o19x5824,
    o19x6547, o19x5561, o19x6569, o19x6570, o19x5659, o19x5563, o19x5585, o19x6573, o19x6550,
    o19x5588, o19x5564, o19x6807, o19x6808, o19x6574, o19x5649, o19x5592, o19x5869, o19x5959,
    o19x6655, o19x5854, o19x6632, o19x6581, o19x5886, o19x6809, o19x6563, o19x5847]
    q19x11f2Part0004 q19x11f2Part0009 q19x11f2Part0014 q19x11f2Part0019)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0021 : Tree := (.leaf [o19x5854])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0022 : Tree := (.leaf [o19x6003,o19x5871])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0025 : Tree := (.split [o19x5824, o19x5561, o19x6589,
    o19x6573, o19x5588, o19x6808, o19x5565,
   o19x6577, o19x5886, o19x6563, o19x5578] q19x11f2Part0021 q19x11f2Part0022 q19x11f2Part0023
    q19x11f2Part0024)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0026 : Tree := (.leaf [o19x5561, o19x5577, o19x6563])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0027 : Tree := (.leaf [o19x6815,o19x5861])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0028 : Tree := (.leaf [o19x6815,o19x6816])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0029 : Tree := (.leaf
    [o19x5824,o19x5561,o19x6816,o19x5577,o19x6563])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0030 : Tree := (.split [o19x6589, o19x5565, o19x6814,
    o19x6620, o19x6612, o19x6003, o19x5871, o19x5578] q19x11f2Part0026 q19x11f2Part0027
    q19x11f2Part0028 q19x11f2Part0029)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0031 : Tree := (.leaf [o19x5561])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0032 : Tree := (.leaf [o19x6815])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0033 : Tree := (.leaf [o19x6815])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0034 : Tree := (.leaf [o19x6818])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0035 : Tree := (.split [o19x5824, o19x6817, o19x6589,
    o19x6776, o19x6816, o19x6814, o19x6743, o19x6559,
   o19x5871] q19x11f2Part0031 q19x11f2Part0032 q19x11f2Part0033 q19x11f2Part0034)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0036 : Tree := (.leaf [o19x6590, o19x6573,
   o19x5588, o19x6808, o19x6563, o19x5578])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0037 : Tree := (.leaf
    [o19x6589,o19x5588,o19x6808,o19x6563,o19x5578])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0038 : Tree := (.leaf
    [o19x6817,o19x6590,o19x6589,o19x6776,o19x6743])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0039 : Tree := (.leaf
    [o19x6590,o19x6573,o19x5588,o19x6808,o19x6563])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0040 : Tree := (.split [o19x5824, o19x5561, o19x5659,
    o19x6819, o19x5886, o19x6612] q19x11f2Part0036 q19x11f2Part0037 q19x11f2Part0038
    q19x11f2Part0039)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0041 : Tree := (.split [o19x5864, o19x6607, o19x6547,
    o19x6548, o19x5563, o19x6550, o19x5564, o19x6810,
   o19x6574, o19x6811, o19x6812, o19x5592, o19x5959, o19x5626, o19x5652, o19x5981, o19x6580,
   o19x6553, o19x6556, o19x5704, o19x6587, o19x5630, o19x6813, o19x5601, o19x6562, o19x5847,
   o19x5868] q19x11f2Part0025 q19x11f2Part0030 q19x11f2Part0035 q19x11f2Part0040)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0042 : Tree := (.leaf [o19x6681, o19x6573, o19x5588,
    o19x6808])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0043 : Tree := (.leaf [o19x6817,o19x6548,o19x6818])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0044 : Tree := (.leaf [o19x6817,o19x5708,o19x6692])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0045 : Tree := (.leaf [o19x6650,o19x6681,o19x6573,o19x6808])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0046 : Tree := (.split [o19x6547, o19x5561,
   o19x5659, o19x6590, o19x5563, o19x6810, o19x6821, o19x5689, o19x5626, o19x5852, o19x6638,
   o19x6639] q19x11f2Part0042 q19x11f2Part0043 q19x11f2Part0044 q19x11f2Part0045)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0047 : Tree := (.leaf [o19x5561, o19x5659, o19x6590,
    o19x6589, o19x6548, o19x6743, o19x6612])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0048 : Tree := (.leaf [o19x6815,o19x6589,o19x6548,o19x5871])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0049 : Tree := (.leaf [o19x5561,o19x6815,o19x6692,o19x6639])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0050 : Tree := (.leaf
    [o19x5659,o19x6590,o19x5708,o19x6692,o19x6638,o19x6639])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0051 : Tree := (.split [o19x6547, o19x6817, o19x6626,
    o19x5563, o19x6741, o19x6811, o19x6818, o19x6822] q19x11f2Part0047 q19x11f2Part0048
    q19x11f2Part0049 q19x11f2Part0050)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0052 : Tree := (.leaf [o19x6547])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0053 : Tree := (.leaf [o19x6547])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0055 : Tree := (.leaf [o19x6547])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0056 : Tree := (.split
    [o19x6673,o19x6651,o19x6626,o19x5708,o19x6692,o19x6823,o19x5822] q19x11f2Part0052
    q19x11f2Part0053 q19x11f2Part0054 q19x11f2Part0055)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0057 : Tree := (.leaf
    [o19x6673,o19x6547,o19x6650,o19x6651,o19x5651])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0058 : Tree := (.split [o19x5864, o19x5824, o19x6607,
    o19x6574, o19x5740, o19x6776, o19x5821, o19x6631,
   o19x6632, o19x6580, o19x6789, o19x5607, o19x5865, o19x6679, o19x5704, o19x5697, o19x5846,
   o19x6819, o19x5897, o19x5630, o19x5886, o19x5847, o19x6820] q19x11f2Part0046 q19x11f2Part0051
    q19x11f2Part0056 q19x11f2Part0057)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0059 : Tree := (.leaf [o19x6807, o19x5649])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0060 : Tree := (.leaf [o19x6807,o19x5649])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0061 : Tree := (.leaf [o19x5815,o19x5849])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0062 : Tree := (.leaf [o19x6826])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0063 : Tree := (.split [o19x5605, o19x5563, o19x5585,
    o19x6586, o19x5863] q19x11f2Part0059 q19x11f2Part0060 q19x11f2Part0061 q19x11f2Part0062)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0064 : Tree := (.leaf [o19x6807,o19x5649,o19x6586])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0065 : Tree := (.leaf [o19x6548,o19x5649])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0066 : Tree := (.leaf [o19x6607,o19x5649,o19x5849])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0067 : Tree := (.leaf [o19x5649,o19x5815,o19x6586])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0068 : Tree := (.split [o19x5563,o19x5585,o19x5863]
    q19x11f2Part0064 q19x11f2Part0065 q19x11f2Part0066 q19x11f2Part0067)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0069 : Tree := (.leaf [o19x5563,o19x5585,o19x6751,o19x5863])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0070 : Tree := (.leaf [o19x6607,o19x6626,o19x6821,o19x5744])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0071 : Tree := (.leaf [o19x6607,o19x5702,o19x6626,o19x6827])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0072 : Tree := (.leaf
    [o19x5702,o19x6626,o19x6748,o19x6557,o19x6827])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0073 : Tree := (.split [o19x5815,o19x6661,o19x6643,o19x5849]
    q19x11f2Part0069 q19x11f2Part0070 q19x11f2Part0071 q19x11f2Part0072)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0078 : Tree := (.split
    [o19x5605,o19x6821,o19x6751,o19x6828,o19x6557,o19x6586,o19x6827] q19x11f2Part0074
    q19x11f2Part0075 q19x11f2Part0076 q19x11f2Part0077)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0079 : Tree := (.split [o19x6591, o19x5824, o19x6547,
    o19x5561, o19x5659, o19x6590, o19x6650, o19x6681,
   o19x6573, o19x6808, o19x6574, o19x5689, o19x6655, o19x5851, o19x5651, o19x6631, o19x6632,
   o19x5852, o19x5704, o19x6824, o19x5697, o19x6639, o19x6819, o19x5886, o19x6825]
    q19x11f2Part0063 q19x11f2Part0068 q19x11f2Part0073 q19x11f2Part0078)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0080 : Tree := (.split [o19x6568, o19x5582, o19x5583,
    o19x6602, o19x5688, o19x6571, o19x6572,
    o19x6549, o19x5835, o19x5587, o19x5836, o19x6804, o19x6575, o19x5837, o19x6682, o19x6683,
    o19x5593, o19x6677, o19x5595, o19x6579, o19x5841, o19x6805, o19x6696, o19x5842, o19x5843,
    o19x6585, o19x6806, o19x5844, o19x5845, o19x5967, o19x5970, o19x6567] q19x11f2Part0020
    q19x11f2Part0041 q19x11f2Part0058 q19x11f2Part0079)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0081 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0082 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0084 : Tree := (.leaf [o19x6683])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0085 : Tree := (.split [o19x6568, o19x6547, o19x5562,
   o19x5564, o19x5877, o19x6553, o19x6556, o19x6835] q19x11f2Part0081 q19x11f2Part0082
    q19x11f2Part0083 q19x11f2Part0084)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0086 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0087 : Tree := (.leaf [o19x6677, o19x6562])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0088 : Tree := (.leaf [o19x5782,o19x6562])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0089 : Tree := (.leaf [o19x5708,o19x5782,o19x6677,o19x6770])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0090 : Tree := (.leaf [o19x6677])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0091 : Tree := (.split [o19x6568, o19x5564, o19x6741,
    o19x6818, o19x6836, o19x5877, o19x6835, o19x5859] q19x11f2Part0087 q19x11f2Part0088
    q19x11f2Part0089 q19x11f2Part0090)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0092 : Tree := (.leaf [o19x6553])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0093 : Tree := (.leaf [o19x6553])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0094 : Tree := (.leaf [o19x5859])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0095 : Tree := (.leaf [o19x6553])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0096 : Tree := (.split
    [o19x6568,o19x6547,o19x5564,o19x6683,o19x5877,o19x5601,o19x6562] q19x11f2Part0092
    q19x11f2Part0093 q19x11f2Part0094 q19x11f2Part0095)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0097 : Tree := (.split [o19x6602, o19x6589, o19x6548,
    o19x5563,
   o19x6572, o19x6549, o19x5835, o19x5587, o19x6605, o19x6551, o19x6811, o19x5837, o19x5592,
   o19x6580, o19x5841, o19x6832, o19x6754, o19x6814, o19x6833, o19x6743, o19x6585, o19x6587,
   o19x6834, o19x5630, o19x6003, o19x6009, o19x6813] q19x11f2Part0085 q19x11f2Part0086
    q19x11f2Part0091 q19x11f2Part0096)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0098 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0099 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0100 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0101 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0102 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0103 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0104 : Tree := (.split [o19x6673,o19x6755]
    q19x11f2Part0100 q19x11f2Part0101 q19x11f2Part0102 q19x11f2Part0103)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0105 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0106 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0107 : Tree := (.leaf [o19x6568,o19x6650,o19x5708,o19x5600])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0108 : Tree := (.leaf [o19x6568,o19x5708])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0109 : Tree := (.split [o19x6548,o19x6818,o19x5801]
    q19x11f2Part0105 q19x11f2Part0106 q19x11f2Part0107 q19x11f2Part0108)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0110 : Tree := (.split [o19x5811, o19x6716, o19x6589,
    o19x6549, o19x6837, o19x5782, o19x5835, o19x5587,
   o19x6741, o19x6811, o19x5837, o19x5796, o19x5592, o19x5839, o19x5861, o19x6836, o19x5877,
   o19x5874, o19x6838, o19x6769, o19x6754, o19x5865, o19x6839, o19x6764, o19x5878, o19x6743,
   o19x5617, o19x6840, o19x5859, o19x6806, o19x6009, o19x6813] q19x11f2Part0098 q19x11f2Part0099
    q19x11f2Part0104 q19x11f2Part0109)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0111 : Tree := (.leaf [o19x5845])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0112 : Tree := (.leaf [o19x6673,o19x6769])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0113 : Tree := (.leaf [o19x6673,o19x6769])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0114 : Tree := (.leaf [o19x6626,o19x6653,o19x5857])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0115 : Tree := (.split [o19x6804, o19x5837, o19x5592,
    o19x5865, o19x6813] q19x11f2Part0111 q19x11f2Part0112 q19x11f2Part0113 q19x11f2Part0114)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0117 : Tree := (.leaf [o19x6766])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0118 : Tree := (.leaf [o19x6696])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0119 : Tree := (.leaf [o19x6696])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0120 : Tree := (.split [o19x6673,o19x5837,o19x6769,o19x5865]
    q19x11f2Part0116 q19x11f2Part0117 q19x11f2Part0118 q19x11f2Part0119)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0121 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0124 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0125 : Tree := (.split
    [o19x6673,o19x6769,o19x5857,o19x6696,o19x6844] q19x11f2Part0121 q19x11f2Part0122
    q19x11f2Part0123 q19x11f2Part0124)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0127 : Tree := (.leaf [o19x6673])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0128 : Tree := (.leaf [o19x6673])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0129 : Tree := (.leaf [o19x6673])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0130 : Tree := (.split
    [o19x5654,o19x6626,o19x5865,o19x5857,o19x6696,o19x6844] q19x11f2Part0126 q19x11f2Part0127
    q19x11f2Part0128 q19x11f2Part0129)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0131 : Tree := (.split [o19x6568, o19x6716, o19x6650,
    o19x5708, o19x6549, o19x6837, o19x5782, o19x5835,
   o19x6841, o19x6741, o19x5796, o19x6774, o19x6670, o19x5801, o19x6836, o19x5877, o19x6554,
   o19x6765, o19x6842, o19x6839, o19x6764, o19x5617, o19x6840, o19x6755, o19x5844, o19x5600,
   o19x6843] q19x11f2Part0115 q19x11f2Part0120 q19x11f2Part0125 q19x11f2Part0130)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0132 : Tree := (.leaf [o19x6547, o19x6548, o19x5563,
    o19x5721, o19x5601])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0133 : Tree := (.leaf [o19x6548,o19x5563,o19x5877])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0134 : Tree := (.leaf
    [o19x6692,o19x5877,o19x5862,o19x6637,o19x5886])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0135 : Tree := (.leaf
    [o19x6547,o19x6692,o19x5862,o19x5721,o19x5607,o19x6637,o19x6639])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0136 : Tree := (.split [o19x6589, o19x6626, o19x6823,
   o19x5837, o19x6683, o19x6836, o19x6632, o19x6833, o19x6585, o19x5630, o19x5600, o19x6813]
    q19x11f2Part0132 q19x11f2Part0133 q19x11f2Part0134 q19x11f2Part0135)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0137 : Tree := (.leaf [o19x6626, o19x5563, o19x6835,
   o19x6834])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0138 : Tree := (.leaf [o19x5782,o19x5801])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0139 : Tree := (.leaf [o19x6650,o19x6626,o19x5782,o19x5857])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0140 : Tree := (.leaf [o19x6626,o19x6692,o19x6683,o19x5857])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0141 : Tree := (.split [o19x6589, o19x5837, o19x6836,
    o19x5877, o19x6637, o19x6839, o19x6833, o19x6764,
   o19x6840, o19x6755, o19x5630, o19x5600, o19x6813] q19x11f2Part0137 q19x11f2Part0138
    q19x11f2Part0139 q19x11f2Part0140)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0142 : Tree := (.leaf [o19x6673, o19x6651, o19x5837,
    o19x5862,
   o19x6839])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0143 : Tree := (.leaf
    [o19x5837,o19x6839,o19x6764,o19x5617,o19x6840,o19x5630])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0144 : Tree := (.leaf
    [o19x6673,o19x5862,o19x6769,o19x6839,o19x6764,o19x5674,o19x6844])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0145 : Tree := (.leaf
    [o19x6673,o19x6651,o19x5837,o19x5862,o19x6764])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0146 : Tree := (.split [o19x6650, o19x6626, o19x6841,
    o19x5801, o19x6836, o19x6765, o19x5857, o19x6637,
   o19x6755, o19x6809, o19x5600, o19x5812] q19x11f2Part0142 q19x11f2Part0143 q19x11f2Part0144
    q19x11f2Part0145)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0147 : Tree := (.leaf [o19x6589, o19x6823])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0148 : Tree := (.leaf [o19x6589])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0149 : Tree := (.leaf [o19x6841])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0150 : Tree := (.leaf [o19x6824])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0151 : Tree := (.split [o19x6673, o19x6651, o19x6692,
    o19x5837, o19x6632, o19x5862, o19x5857, o19x6637,
   o19x6585, o19x6755] q19x11f2Part0147 q19x11f2Part0148 q19x11f2Part0149 q19x11f2Part0150)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0152 : Tree := (.split [o19x6568, o19x6602, o19x5688,
    o19x5708, o19x6549, o19x6837, o19x5835, o19x6741,
   o19x6804, o19x5796, o19x6670, o19x6677, o19x6631, o19x6554, o19x5865, o19x5704, o19x6770,
   o19x5859, o19x5844, o19x5616, o19x5845, o19x6843] q19x11f2Part0136 q19x11f2Part0141
    q19x11f2Part0146 q19x11f2Part0151)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0153 : Tree := (.split [o19x5864, o19x6607, o19x6815,
    o19x6817, o19x6571, o19x5836, o19x6810, o19x6744,
   o19x6576, o19x6015, o19x5740, o19x6776, o19x5741, o19x5869, o19x6610, o19x6816, o19x6611,
   o19x6579, o19x5569, o19x6581, o19x5984, o19x5571, o19x6829, o19x5842, o19x5843, o19x5867,
   o19x5871, o19x6561, o19x6830, o19x6831] q19x11f2Part0097 q19x11f2Part0110 q19x11f2Part0131
    q19x11f2Part0152)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0154 : Tree := (.leaf [o19x5837,
   o19x6763])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0155 : Tree := (.leaf [o19x5784,o19x6844])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0156 : Tree := (.leaf [o19x5784,o19x6852,o19x6763])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0157 : Tree := (.leaf [o19x6852,o19x6763])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0158 : Tree := (.split [o19x5864, o19x6651, o19x6572,
    o19x5984, o19x5865, o19x5704] q19x11f2Part0154 q19x11f2Part0155 q19x11f2Part0156
    q19x11f2Part0157)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0159 : Tree := (.leaf [o19x5728])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0160 : Tree := (.leaf [o19x5728])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0161 : Tree := (.leaf [o19x5728])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0162 : Tree := (.leaf [o19x6763])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0163 : Tree := (.split
    [o19x5864,o19x6651,o19x5784,o19x6610,o19x6611,o19x5984,o19x6844] q19x11f2Part0159
    q19x11f2Part0160 q19x11f2Part0161 q19x11f2Part0162)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0164 : Tree := (.leaf [o19x5864, o19x6610])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0165 : Tree := (.leaf [o19x5864,o19x6610])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0166 : Tree := (.leaf [o19x5872,o19x6737])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0167 : Tree := (.leaf [o19x5864])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0168 : Tree := (.split [o19x5728, o19x6651, o19x5784,
    o19x6853, o19x5869, o19x5593, o19x6762, o19x5664,
   o19x6852, o19x5870, o19x6763, o19x6742, o19x6854] q19x11f2Part0164 q19x11f2Part0165
    q19x11f2Part0166 q19x11f2Part0167)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0169 : Tree := (.leaf [o19x6572])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0170 : Tree := (.leaf [o19x6610])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0171 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0172 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0173 : Tree := (.split
    [o19x5864,o19x5728,o19x6651,o19x6654,o19x6852,o19x6763] q19x11f2Part0169 q19x11f2Part0170
    q19x11f2Part0171 q19x11f2Part0172)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0174 : Tree := (.split [o19x6602,
   o19x6626, o19x5586, o19x5727, o19x5835, o19x5856, o19x5590, o19x6850, o19x6816, o19x6579,
   o19x6851, o19x5862, o19x6554, o19x6581, o19x6606, o19x5671, o19x5674, o19x5576, o19x6772]
    q19x11f2Part0158 q19x11f2Part0163 q19x11f2Part0168 q19x11f2Part0173)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0175 : Tree := (.leaf [o19x5864, o19x5782, o19x5836])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0176 : Tree := (.leaf [o19x5864,o19x5782,o19x5836])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0177 : Tree := (.leaf [o19x5782,o19x5662])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0178 : Tree := (.leaf [o19x5864,o19x5836,o19x5689])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0179 : Tree := (.split [o19x5612, o19x6593, o19x5877,
    o19x6678,
   o19x5878, o19x6854] q19x11f2Part0175 q19x11f2Part0176 q19x11f2Part0177 q19x11f2Part0178)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0180 : Tree := (.leaf [o19x5836])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0184 : Tree := (.split
    [o19x5782,o19x5612,o19x5990,o19x5881,o19x6619,o19x5877,o19x5878] q19x11f2Part0180
    q19x11f2Part0181 q19x11f2Part0182 q19x11f2Part0183)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0186 : Tree := (.leaf [o19x5990,o19x5881])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0189 : Tree := (.split
    [o19x6669,o19x5782,o19x5662,o19x5612,o19x5593,o19x5877,o19x6742,o19x6685] q19x11f2Part0185
    q19x11f2Part0186 q19x11f2Part0187 q19x11f2Part0188)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0190 : Tree := (.leaf [o19x6610,
   o19x5703, o19x6606, o19x6854])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0191 : Tree := (.leaf [o19x5612,o19x6854])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0192 : Tree := (.leaf [o19x5612,o19x5703,o19x6763])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0193 : Tree := (.leaf [o19x6762,o19x6763,o19x6854])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0194 : Tree := (.split [o19x6669, o19x5662, o19x5689,
    o19x5593, o19x6742, o19x6685, o19x6773] q19x11f2Part0190 q19x11f2Part0191 q19x11f2Part0192
    q19x11f2Part0193)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0195 : Tree := (.split [o19x5728, o19x5811, o19x6716,
    o19x6626, o19x5586, o19x5835, o19x5784, o19x6774,
   o19x5869, o19x6850, o19x5872, o19x6579, o19x5870, o19x6851, o19x6554, o19x6581, o19x5984,
   o19x6737, o19x5671, o19x6844, o19x5876] q19x11f2Part0179 q19x11f2Part0184 q19x11f2Part0189
    q19x11f2Part0194)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0196 : Tree := (.leaf [o19x5869, o19x6762, o19x5876])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0197 : Tree := (.leaf [o19x6774,o19x6712])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0198 : Tree := (.leaf [o19x6774,o19x6712,o19x6762,o19x6663])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0199 : Tree := (.leaf [o19x6651,o19x6712,o19x6762,o19x6663])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0200 : Tree := (.split [o19x5703, o19x6763,
   o19x6581, o19x6737, o19x5671, o19x6667] q19x11f2Part0196 q19x11f2Part0197 q19x11f2Part0198
    q19x11f2Part0199)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0201 : Tree := (.leaf [o19x5612,
   o19x5703, o19x6763, o19x5671, o19x6731])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0202 : Tree := (.leaf [o19x5612,o19x5984,o19x5671,o19x6731])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0203 : Tree := (.leaf
    [o19x5612,o19x6763,o19x6731,o19x6856,o19x6667])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0204 : Tree := (.leaf [o19x6763,o19x5671,o19x6731,o19x6667])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0205 : Tree := (.split [o19x5782, o19x6774, o19x6775,
    o19x5869, o19x6712, o19x6737, o19x6773] q19x11f2Part0201 q19x11f2Part0202 q19x11f2Part0203
    q19x11f2Part0204)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0206 : Tree := (.leaf [o19x6762])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0207 : Tree := (.leaf [o19x5782])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0208 : Tree := (.leaf [o19x5724,o19x5782,o19x5767])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0209 : Tree := (.leaf [o19x5767,o19x6762,o19x5941])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0210 : Tree := (.split [o19x6774, o19x6775, o19x6712,
    o19x5703, o19x6763, o19x6737, o19x6663, o19x6731,
   o19x6773, o19x6667] q19x11f2Part0206 q19x11f2Part0207 q19x11f2Part0208 q19x11f2Part0209)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0211 : Tree := (.leaf [o19x6651,
   o19x5671, o19x5799])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0212 : Tree := (.leaf [o19x5786,o19x6737,o19x5671,o19x5799])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0213 : Tree := (.leaf [o19x5786,o19x6737,o19x6731,o19x5799])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0214 : Tree := (.leaf [o19x6651,o19x5795,o19x5671,o19x5686])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0215 : Tree := (.split [o19x6712, o19x6762, o19x6852,
    o19x6763, o19x6663, o19x6772, o19x6667] q19x11f2Part0211 q19x11f2Part0212 q19x11f2Part0213
    q19x11f2Part0214)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0216 : Tree := (.split [o19x5728, o19x5659, o19x5811,
    o19x6716, o19x6669, o19x5662, o19x5749, o19x6721,
   o19x5784, o19x6741, o19x5800, o19x5689, o19x6771, o19x5593, o19x6654, o19x5872, o19x5870,
   o19x6751, o19x6851, o19x6554, o19x5676, o19x6685, o19x6855] q19x11f2Part0200 q19x11f2Part0205
    q19x11f2Part0210 q19x11f2Part0215)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0217 : Tree := (.leaf [o19x5864, o19x5669])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0218 : Tree := (.leaf [o19x5864,o19x5586])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0219 : Tree := (.leaf [o19x5800])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0220 : Tree := (.leaf [o19x5864,o19x5669])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0221 : Tree := (.split [o19x5590, o19x5795,
   o19x6630, o19x6633, o19x6554, o19x6606, o19x5576, o19x5686] q19x11f2Part0217 q19x11f2Part0218
    q19x11f2Part0219 q19x11f2Part0220)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0222 : Tree := (.leaf [o19x5795,o19x6581,o19x5686])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0223 : Tree := (.leaf [o19x6669,o19x5872,o19x6581])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0224 : Tree := (.leaf [o19x6669,o19x5872,o19x5686])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0225 : Tree := (.leaf [o19x5795,o19x6633,o19x5686])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0226 : Tree := (.split
    [o19x5586,o19x5784,o19x5870,o19x6554,o19x6606] q19x11f2Part0222 q19x11f2Part0223
    q19x11f2Part0224 q19x11f2Part0225)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0227 : Tree := (.leaf [o19x6606])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0228 : Tree := (.leaf [o19x6712,o19x5872,o19x6606])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0229 : Tree := (.leaf [o19x6712])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0230 : Tree := (.leaf [o19x6712,o19x6606])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0231 : Tree := (.split [o19x5800, o19x5795, o19x5870,
    o19x6633, o19x5669, o19x6554, o19x6685, o19x5686] q19x11f2Part0227 q19x11f2Part0228
    q19x11f2Part0229 q19x11f2Part0230)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0232 : Tree := (.leaf [o19x6590, o19x6628, o19x5590,
    o19x6554])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0233 : Tree := (.leaf [o19x5800,o19x5590,o19x5870,o19x6554])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0234 : Tree := (.leaf [o19x5661,o19x5870,o19x6685])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0235 : Tree := (.leaf [o19x6590,o19x5661,o19x6628])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0236 : Tree := (.split [o19x5795, o19x5829, o19x6630,
    o19x6633, o19x5669, o19x6858, o19x6606, o19x5686] q19x11f2Part0232 q19x11f2Part0233
    q19x11f2Part0234 q19x11f2Part0235)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0237 : Tree := (.split [o19x5728, o19x5659, o19x5811,
    o19x6651, o19x6626, o19x5715, o19x5662, o19x5856,
   o19x5733, o19x6761, o19x5593, o19x6762, o19x5606, o19x6654, o19x5664, o19x6852, o19x6763,
   o19x6857, o19x5671, o19x6663, o19x6695, o19x6772, o19x6667] q19x11f2Part0221 q19x11f2Part0226
    q19x11f2Part0231 q19x11f2Part0236)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0238 : Tree := (.split [o19x6673, o19x6568, o19x6607,
    o19x5582, o19x5583, o19x6650, o19x5708, o19x6837,
   o19x6759, o19x6576, o19x5796, o19x5741, o19x6670, o19x5663, o19x5742, o19x5763, o19x5801,
   o19x6845, o19x6765, o19x6769, o19x5857, o19x6637, o19x6846, o19x6764, o19x6659, o19x6696,
   o19x5843, o19x6698, o19x5738, o19x6847, o19x6755, o19x6848, o19x6849] q19x11f2Part0174
    q19x11f2Part0195 q19x11f2Part0216 q19x11f2Part0237)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0239 : Tree := (.leaf [o19x5605, o19x5589, o19x6586])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0240 : Tree := (.leaf
    [o19x5702,o19x5605,o19x6804,o19x5589,o19x6586])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0241 : Tree := (.leaf [o19x5702,o19x6804,o19x5739])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0242 : Tree := (.leaf [o19x5605,o19x5660,o19x6586])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0243 : Tree := (.split [o19x6573, o19x6748, o19x5851,
    o19x5651,
   o19x5595, o19x6805, o19x5598, o19x6806] q19x11f2Part0239 q19x11f2Part0240 q19x11f2Part0241
    q19x11f2Part0242)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0244 : Tree := (.leaf [o19x5835, o19x5589, o19x6748])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0245 : Tree := (.leaf [o19x6673,o19x6607])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0246 : Tree := (.leaf [o19x6673,o19x6607])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0247 : Tree := (.leaf [o19x5589,o19x6748])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0248 : Tree := (.split [o19x5856, o19x6652, o19x6804,
    o19x5851, o19x5651, o19x5739, o19x5895, o19x5598,
   o19x6806] q19x11f2Part0244 q19x11f2Part0245 q19x11f2Part0246 q19x11f2Part0247)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0249 : Tree := (.leaf [o19x5651, o19x6806])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0250 : Tree := (.leaf [o19x6673,o19x6607])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0251 : Tree := (.leaf [o19x6673,o19x6607])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0252 : Tree := (.leaf [o19x5661,o19x5663,o19x5651])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0253 : Tree := (.split [o19x5856, o19x6652, o19x6804,
    o19x5589, o19x6748, o19x5664, o19x6637, o19x6659,
   o19x6645] q19x11f2Part0249 q19x11f2Part0250 q19x11f2Part0251 q19x11f2Part0252)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0254 : Tree := (.leaf [o19x6586, o19x5637])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0255 : Tree := (.leaf [o19x5856])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0256 : Tree := (.leaf [o19x5856,o19x5589,o19x6645])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0257 : Tree := (.leaf [o19x5702,o19x6586,o19x5637])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0258 : Tree := (.split [o19x5660, o19x5661, o19x5851,
    o19x5651, o19x5739, o19x5598, o19x6806, o19x5808] q19x11f2Part0254 q19x11f2Part0255
    q19x11f2Part0256 q19x11f2Part0257)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0259 : Tree := (.split [o19x6591, o19x5824,
   o19x6568, o19x6547, o19x5561, o19x5659, o19x5687, o19x5584, o19x6572, o19x5587, o19x5692,
   o19x6863, o19x5815, o19x6864, o19x5889, o19x6829, o19x6557, o19x5968, o19x6824, o19x6661,
   o19x6827, o19x5890, o19x5844, o19x6643] q19x11f2Part0243 q19x11f2Part0248 q19x11f2Part0253
    q19x11f2Part0258)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0260 : Tree := (.leaf [o19x6547, o19x5835])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0261 : Tree := (.leaf
    [o19x5708,o19x5586,o19x5835,o19x6805,o19x6637])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0262 : Tree := (.leaf
    [o19x5708,o19x6654,o19x5815,o19x6637,o19x6795])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0263 : Tree := (.leaf [o19x6547])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0264 : Tree := (.leaf [o19x6547])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0265 : Tree := (.leaf [o19x5708])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0266 : Tree := (.leaf [o19x6547])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0267 : Tree := (.split [o19x6654,o19x5815,o19x6637,o19x6660]
    q19x11f2Part0263 q19x11f2Part0264 q19x11f2Part0265 q19x11f2Part0266)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0268 : Tree := (.split [o19x6673, o19x5864, o19x5824,
    o19x6568, o19x6607, o19x6572, o19x5587, o19x5836,
   o19x6850, o19x5739, o19x6851, o19x5857, o19x5895, o19x5889] q19x11f2Part0260 q19x11f2Part0261
    q19x11f2Part0262 q19x11f2Part0267)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0269 : Tree := (.leaf [o19x5864, o19x5824, o19x5687,
    o19x6635, o19x5697])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0270 : Tree := (.leaf [o19x5824,o19x5737])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0271 : Tree := (.leaf [o19x5824,o19x5836])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0272 : Tree := (.leaf [o19x5737])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0273 : Tree := (.leaf [o19x5824,o19x5737])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0274 : Tree := (.split [o19x5864,o19x6568]
    q19x11f2Part0270 q19x11f2Part0271 q19x11f2Part0272 q19x11f2Part0273)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0275 : Tree := (.leaf [o19x5864,
   o19x6660])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0276 : Tree := (.leaf [o19x5864])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0277 : Tree := (.leaf [o19x6671])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0278 : Tree := (.leaf [o19x6671,o19x6660])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0279 : Tree := (.split [o19x5728, o19x6568, o19x6668,
    o19x5660, o19x5708, o19x5737, o19x5661] q19x11f2Part0275 q19x11f2Part0276 q19x11f2Part0277
    q19x11f2Part0278)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0280 : Tree := (.leaf [o19x5864,o19x5687,o19x5661,o19x6660])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0281 : Tree := (.split [o19x6673, o19x6607, o19x5659,
    o19x5715, o19x5662, o19x5711, o19x6628, o19x5856,
   o19x5796, o19x6653, o19x5744, o19x5741, o19x5663, o19x5742, o19x6654, o19x5829, o19x5664,
   o19x6630, o19x5815, o19x5693, o19x5667, o19x5739, o19x6633, o19x5669, o19x6845, o19x6778,
   o19x6658, o19x6637, o19x6764, o19x6865, o19x5792, o19x6663, o19x6647, o19x6695, o19x6667]
    q19x11f2Part0269 q19x11f2Part0274 q19x11f2Part0279 q19x11f2Part0280)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0282 : Tree := (.leaf [o19x6568, o19x5739, o19x6633,
   o19x5675])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0283 : Tree := (.leaf [o19x6568,o19x5739,o19x6633])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0284 : Tree := (.leaf [o19x5739,o19x6633,o19x5695,o19x5675])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0285 : Tree := (.leaf [o19x6568,o19x6633,o19x5675])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0286 : Tree := (.split [o19x5824, o19x6547, o19x5584,
    o19x5856, o19x5691] q19x11f2Part0282 q19x11f2Part0283 q19x11f2Part0284 q19x11f2Part0285)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0287 : Tree := (.leaf [o19x6673,o19x5824,o19x5856,o19x6633])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0288 : Tree := (.leaf
    [o19x6673,o19x5715,o19x5711,o19x5856,o19x5691])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0289 : Tree := (.leaf [o19x6668])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0290 : Tree := (.leaf [o19x5584])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0291 : Tree := (.leaf [o19x6669])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0292 : Tree := (.leaf [o19x6668])
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0293 : Tree := (.split
    [o19x6547,o19x5715,o19x5856,o19x6633,o19x5695,o19x5675] q19x11f2Part0289 q19x11f2Part0290
    q19x11f2Part0291 q19x11f2Part0292)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0294 : Tree := (.split [o19x5864, o19x5702, o19x5561,
    o19x5659, o19x5687, o19x5660, o19x6572, o19x5661,
   o19x5662, o19x6652, o19x5589, o19x6653, o19x6629, o19x5663, o19x5692, o19x6654, o19x6655,
   o19x5664, o19x6630, o19x5665, o19x5693, o19x6657, o19x5669, o19x6635, o19x5804, o19x6637,
   o19x6866, o19x6659, o19x6660, o19x6824, o19x6661, o19x6663, o19x5706, o19x6645]
    q19x11f2Part0286 q19x11f2Part0287 q19x11f2Part0288 q19x11f2Part0293)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0295 : Tree := (.split [o19x6602, o19x6590, o19x5688,
    o19x6650, o19x6651, o19x6626, o19x5884, o19x5590,
   o19x5821, o19x5593, o19x5822, o19x6631, o19x6632, o19x6763, o19x5862, o19x5865, o19x6846,
   o19x5704, o19x5694, o19x6606, o19x5671, o19x6696, o19x6662, o19x6859, o19x6672, o19x6585,
   o19x6819, o19x5886, o19x6809, o19x6860, o19x5700, o19x6861, o19x5875, o19x6830, o19x5701,
   o19x5888, o19x5849, o19x6665, o19x5686, o19x6666, o19x6862] q19x11f2Part0259 q19x11f2Part0268
    q19x11f2Part0281 q19x11f2Part0294)
/-- Generated certificate helper. -/
noncomputable def q19x11f2Part0296 : Tree := (.split [] q19x11f2Part0080
    q19x11f2Part0153 q19x11f2Part0238 q19x11f2Part0295)

/-- Generated certificate tree. -/
noncomputable def q19x11f2 : Tree := q19x11f2Part0296
theorem okq19x11f2 : (covered 19 dirs19 (5, 3, 3) (0, 1, 0) (1, 0, 1) q19x11f2 |||
  (sunMask% [
      "8z13/8z36/40000004008z35/1d5000000002a044000080810001z305/105z23/2z60/18808000",
      "2008z50/1000200001z85/14300100001z41/2000016000806z24/88000000001z290/100004z1",
      "7/a00000004z88/9z28/2008z68/6z85/102420202z45/808z86/20080000001z27/4z204/206z",
      "20/4000000004z94/4z68/cz25/4z76/28z10/400008z49/48z15/6300000420020000000008z4",
      "3/80004z131/2z49/13000000008z38/5000080000002z270/2a4000000000404z97/704100000",
      "608a208a0114z16/az75/5148z11/2000az408/558z15/ac005803z763/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
