/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x6 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x6f4` for the tripleq23x6face4 case. -/
noncomputable def q23x6f4Part0000 : Tree := (.leaf [o23x4083, o23x4676])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0002 : Tree := (.leaf [o23x5710,o23x4815,o23x5824])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0003 : Tree := (.leaf [o23x4815,o23x5824])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0004 : Tree := (.split [o23x4681,
    o23x5566, o23x5583, o23x4107] q23x6f4Part0000 q23x6f4Part0001 q23x6f4Part0002
    q23x6f4Part0003)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0005 : Tree := (.leaf [o23x5585,o23x5566,o23x5583])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0006 : Tree := (.leaf [o23x5585,o23x5566,o23x4071])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0007 : Tree := (.leaf
    [o23x4681,o23x4815,o23x5566,o23x5583,o23x5824])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0008 : Tree := (.leaf [o23x5585,o23x5583])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0009 : Tree := (.split [o23x4107] q23x6f4Part0005
    q23x6f4Part0006 q23x6f4Part0007 q23x6f4Part0008)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0010 : Tree := (.leaf [o23x4711,o23x5566])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0011 : Tree := (.leaf [o23x4711,o23x5566])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0012 : Tree := (.leaf [o23x5831,o23x4711])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0013 : Tree := (.leaf [o23x4711,o23x5715])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0014 : Tree := (.split [o23x5710,o23x4815,o23x5824]
    q23x6f4Part0010 q23x6f4Part0011 q23x6f4Part0012 q23x6f4Part0013)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0016 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0017 : Tree := (.leaf [o23x4711,o23x5715])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0018 : Tree := (.leaf [o23x5715])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0019 : Tree := (.split [o23x5710,o23x4815,o23x5824]
    q23x6f4Part0015 q23x6f4Part0016 q23x6f4Part0017 q23x6f4Part0018)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0020 : Tree := (.split [o23x5578, o23x4016, o23x5580,
    o23x3955, o23x4017, o23x5552, o23x5588, o23x4020, o23x5555,
    o23x4023, o23x5556, o23x3965, o23x5595, o23x4894, o23x3970, o23x5582, o23x5537, o23x5564,
    o23x4038, o23x3984, o23x4716, o23x5599, o23x5732, o23x5820, o23x3991, o23x5814, o23x4048,
    o23x4049, o23x5990, o23x5830, o23x4005, o23x4007, o23x4215, o23x4009] q23x6f4Part0004
    q23x6f4Part0009 q23x6f4Part0014 q23x6f4Part0019)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0021 : Tree := (.leaf [o23x4289, o23x5582, o23x4716,
    o23x4071])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0022 : Tree := (.leaf [o23x5624,o23x4289,o23x4845,o23x4071])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0023 : Tree := (.leaf [o23x5582,o23x4716,o23x5814,o23x4071])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0024 : Tree := (.leaf [o23x5624,o23x5761,o23x4845,o23x4071])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0025 : Tree := (.split [o23x5578, o23x5551, o23x5649,
    o23x5585, o23x4038, o23x4793,
   o23x3991] q23x6f4Part0021 q23x6f4Part0022 q23x6f4Part0023 q23x6f4Part0024)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0026 : Tree := (.leaf [o23x5551])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0027 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0028 : Tree := (.leaf [o23x5578])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0029 : Tree := (.leaf [o23x5578])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0030 : Tree := (.split
    [o23x5620,o23x5740,o23x5624,o23x4378,o23x4815,o23x5585,o23x4845] q23x6f4Part0026
    q23x6f4Part0027 q23x6f4Part0028 q23x6f4Part0029)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0031 : Tree := (.leaf [o23x5585])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0032 : Tree := (.leaf [o23x5585])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0033 : Tree := (.leaf [o23x5715,o23x5814])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0034 : Tree := (.leaf [o23x5585])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0035 : Tree := (.split [o23x5578, o23x5710, o23x4017,
    o23x5649, o23x5595, o23x4815, o23x4038, o23x5991,
   o23x5824] q23x6f4Part0031 q23x6f4Part0032 q23x6f4Part0033 q23x6f4Part0034)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0036 : Tree := (.leaf [o23x5624, o23x4378])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0037 : Tree := (.leaf [o23x4409,o23x5624])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0038 : Tree := (.leaf [o23x4409,o23x5710])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0039 : Tree := (.leaf [o23x4409,o23x5624])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0040 : Tree := (.split [o23x5578, o23x5620, o23x4664,
    o23x4815, o23x5585, o23x4716, o23x5761, o23x4845] q23x6f4Part0036 q23x6f4Part0037
    q23x6f4Part0038 q23x6f4Part0039)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0041 : Tree := (.split [o23x4016, o23x4218, o23x5580,
    o23x3955, o23x5552, o23x5588, o23x4020, o23x3958,
   o23x4058, o23x4086, o23x5726, o23x5555, o23x4203, o23x4023, o23x5556, o23x5557, o23x5729,
   o23x3970, o23x5537, o23x4193, o23x5909, o23x5645, o23x5682, o23x4311, o23x3983, o23x5599,
   o23x5732, o23x5590, o23x5545, o23x4107, o23x5548, o23x4005, o23x4007, o23x5576, o23x4198,
   o23x4009, o23x5705] q23x6f4Part0025 q23x6f4Part0030 q23x6f4Part0035 q23x6f4Part0040)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0042 : Tree := (.leaf [o23x5580, o23x4007])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0043 : Tree := (.leaf [o23x5580,o23x4007])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0045 : Tree := (.leaf [o23x5580,o23x4651])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0046 : Tree := (.split [o23x3955, o23x4772, o23x5599,
    o23x3991,
   o23x4048] q23x6f4Part0042 q23x6f4Part0043 q23x6f4Part0044 q23x6f4Part0045)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0047 : Tree := (.leaf [o23x5729,o23x4007])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0048 : Tree := (.leaf [o23x5729,o23x4651,o23x4107])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0049 : Tree := (.leaf [o23x4651,o23x4048])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0050 : Tree := (.leaf [o23x3965,o23x4651,o23x4107])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0051 : Tree := (.split [o23x5580,o23x3955,o23x5599,o23x5990]
    q23x6f4Part0047 q23x6f4Part0048 q23x6f4Part0049 q23x6f4Part0050)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0052 : Tree := (.leaf [o23x5689, o23x4777, o23x5846])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0053 : Tree := (.leaf [o23x5580,o23x3955])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0054 : Tree := (.leaf [o23x4724,o23x4777,o23x4782])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0055 : Tree := (.leaf
    [o23x5580,o23x5585,o23x5860,o23x5689,o23x5993])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0056 : Tree := (.split [o23x5831, o23x5882, o23x5555,
    o23x4772, o23x4651, o23x3991, o23x4789, o23x4048] q23x6f4Part0052 q23x6f4Part0053
    q23x6f4Part0054 q23x6f4Part0055)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0057 : Tree := (.leaf [o23x3955])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0058 : Tree := (.leaf [o23x4409,o23x3955])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0059 : Tree := (.leaf [o23x4409])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0060 : Tree := (.leaf [o23x4409,o23x4912])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0061 : Tree := (.split [o23x5580, o23x5831, o23x5882,
    o23x5585, o23x5860, o23x4651, o23x4789, o23x4048,
   o23x5689, o23x4001, o23x4072, o23x5859] q23x6f4Part0057 q23x6f4Part0058 q23x6f4Part0059
    q23x6f4Part0060)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0062 : Tree := (.split [o23x5578, o23x4016, o23x5710,
    o23x4017, o23x5552, o23x4711, o23x5726, o23x4022,
   o23x4688, o23x5715, o23x5649, o23x3970, o23x5582, o23x5822, o23x4815, o23x5537, o23x4094,
   o23x4214, o23x4038, o23x4793, o23x4716, o23x5820, o23x5992, o23x5761, o23x5583, o23x4721,
   o23x5814, o23x3992, o23x4348, o23x4064, o23x5824, o23x4049, o23x4325, o23x5548, o23x4005,
   o23x4215, o23x4009, o23x4814, o23x4014] q23x6f4Part0046 q23x6f4Part0051 q23x6f4Part0056
    q23x6f4Part0061)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0063 : Tree := (.leaf [o23x5582])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0064 : Tree := (.leaf [o23x4409,o23x4664])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0065 : Tree := (.leaf [o23x4409,o23x5582,o23x4651])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0066 : Tree := (.leaf [o23x4409,o23x5936,o23x4664])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0067 : Tree := (.split [o23x4016, o23x3955, o23x4017,
    o23x4023, o23x5715, o23x5729, o23x4193,
   o23x4716, o23x5599, o23x4107, o23x4005, o23x4009] q23x6f4Part0063 q23x6f4Part0064
    q23x6f4Part0065 q23x6f4Part0066)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0068 : Tree := (.leaf [o23x4409, o23x4016, o23x3955,
    o23x4023, o23x5936, o23x5729, o23x4664, o23x4716,
   o23x5599, o23x4005, o23x4007])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0069 : Tree := (.leaf [o23x4016, o23x5582])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0070 : Tree := (.leaf [o23x4016,o23x4664])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0071 : Tree := (.leaf [o23x4016,o23x5831])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0072 : Tree := (.leaf [o23x4016,o23x5831])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0073 : Tree := (.split [o23x4409, o23x3955, o23x4619,
    o23x4651, o23x4716, o23x5752, o23x4048, o23x4348,
   o23x4005, o23x4009, o23x5887, o23x5888] q23x6f4Part0069 q23x6f4Part0070 q23x6f4Part0071
    q23x6f4Part0072)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0074 : Tree := (.leaf [o23x4016, o23x3955, o23x4005])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0075 : Tree := (.leaf [o23x3992,o23x4610])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0076 : Tree := (.leaf [o23x3955,o23x4619,o23x5995,o23x4610])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0077 : Tree := (.leaf
    [o23x4619,o23x5996,o23x4533,o23x4508,o23x5995])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0078 : Tree := (.split [o23x4409, o23x5555, o23x4203,
    o23x5936, o23x4664, o23x5860, o23x4716, o23x5814,
   o23x4348, o23x5888] q23x6f4Part0074 q23x6f4Part0075 q23x6f4Part0076 q23x6f4Part0077)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0079 : Tree := (.split [o23x5578, o23x5580, o23x5710,
    o23x5588, o23x4020, o23x5726, o23x4688, o23x5556,
   o23x5649, o23x4815, o23x5585, o23x4214, o23x4038, o23x4793, o23x5732, o23x5820, o23x5824,
   o23x4001, o23x4049, o23x5548, o23x4070, o23x4215, o23x4198, o23x5743, o23x4912, o23x5994,
   o23x5736] q23x6f4Part0067 q23x6f4Part0068 q23x6f4Part0073 q23x6f4Part0078)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0080 : Tree := (.split [o23x4066, o23x4876, o23x4126,
    o23x5647, o23x4128, o23x5554, o23x4149,
    o23x4211, o23x5810, o23x5642, o23x4025, o23x5581, o23x3966, o23x4060, o23x5738, o23x5559,
    o23x4028, o23x3969, o23x4091, o23x5644, o23x4381, o23x5938, o23x5742, o23x3975, o23x4067,
    o23x5565, o23x4626, o23x5570, o23x5648, o23x5987, o23x5988, o23x5817, o23x4879, o23x4208,
    o23x5889, o23x4115, o23x5733, o23x5989, o23x4047, o23x4062, o23x4880, o23x5600, o23x5574,
    o23x4197, o23x4065, o23x4052, o23x4881, o23x4634, o23x5881, o23x5550, o23x4884]
    q23x6f4Part0020 q23x6f4Part0041 q23x6f4Part0062 q23x6f4Part0079)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0082 : Tree := (.leaf [o23x4265])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0083 : Tree := (.leaf [o23x4409])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0084 : Tree := (.leaf [o23x4409])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0085 : Tree := (.split [o23x4016, o23x4066, o23x3955,
    o23x5552, o23x5559, o23x4028, o23x5648] q23x6f4Part0081 q23x6f4Part0082 q23x6f4Part0083
    q23x6f4Part0084)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0086 : Tree := (.leaf [o23x3955,
   o23x5651, o23x5539, o23x5648])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0087 : Tree := (.leaf [o23x5651,o23x4648,o23x5539,o23x5762])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0088 : Tree := (.leaf [o23x3955,o23x5539,o23x5648,o23x4634])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0089 : Tree := (.leaf [o23x4648,o23x5539,o23x4413,o23x5762])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0090 : Tree := (.split [o23x4409, o23x4265, o23x4520,
    o23x4028, o23x5741, o23x5592, o23x4376] q23x6f4Part0086 q23x6f4Part0087 q23x6f4Part0088
    q23x6f4Part0089)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0091 : Tree := (.leaf [o23x5578, o23x3955])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0092 : Tree := (.leaf [o23x4295,o23x5552])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0093 : Tree := (.leaf [o23x5578,o23x4295])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0094 : Tree := (.leaf [o23x5578,o23x4295])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0095 : Tree := (.split [o23x4409, o23x4016, o23x5810,
    o23x5559, o23x4028, o23x4667, o23x4634, o23x5762] q23x6f4Part0091 q23x6f4Part0092
    q23x6f4Part0093 q23x6f4Part0094)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0096 : Tree := (.leaf [o23x4028])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0097 : Tree := (.leaf [o23x4028])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0098 : Tree := (.leaf [o23x4028])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0099 : Tree := (.leaf [o23x4304,o23x4413])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0100 : Tree := (.split [o23x4409, o23x4295, o23x5900,
    o23x4520, o23x5559, o23x4804, o23x5741, o23x4667,
   o23x6002] q23x6f4Part0096 q23x6f4Part0097 q23x6f4Part0098 q23x6f4Part0099)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0101 : Tree := (.split [o23x5620,
   o23x4218, o23x5624, o23x5580, o23x4126, o23x5647, o23x4378, o23x4128, o23x4086, o23x4023,
   o23x5642, o23x5556, o23x5532, o23x5581, o23x5729, o23x3966, o23x4060, o23x4132, o23x5643,
   o23x5538, o23x4363, o23x4367, o23x5730, o23x5599, o23x4115, o23x5732, o23x5590, o23x4230,
   o23x5650, o23x3996, o23x5600, o23x4001, o23x6001, o23x4007, o23x4198, o23x4009, o23x5728]
    q23x6f4Part0085 q23x6f4Part0090 q23x6f4Part0095 q23x6f4Part0100)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0102 : Tree := (.leaf [o23x4028, o23x4404, o23x5539])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0103 : Tree := (.leaf [o23x4028,o23x4404,o23x4662])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0104 : Tree := (.leaf [o23x4028,o23x4662])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0105 : Tree := (.leaf
    [o23x5559,o23x5768,o23x4404,o23x4667,o23x4662])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0106 : Tree := (.split [o23x5730] q23x6f4Part0102
    q23x6f4Part0103 q23x6f4Part0104 q23x6f4Part0105)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0108 : Tree := (.leaf [o23x5613,o23x5769])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0109 : Tree := (.leaf [o23x5559,o23x4667])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0110 : Tree := (.leaf [o23x4295,o23x5559,o23x4667])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0111 : Tree := (.split [o23x5768,o23x4404,o23x5730,o23x4662]
    q23x6f4Part0107 q23x6f4Part0108 q23x6f4Part0109 q23x6f4Part0110)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0114 : Tree := (.leaf [o23x4304])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0115 : Tree := (.leaf [o23x5913,o23x4304])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0116 : Tree := (.split [o23x4295,o23x5559,o23x4667]
    q23x6f4Part0112 q23x6f4Part0113 q23x6f4Part0114 q23x6f4Part0115)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0117 : Tree := (.leaf [o23x5913,o23x4404])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0118 : Tree := (.leaf [o23x5913,o23x4404])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0119 : Tree := (.leaf [o23x5913,o23x4304])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0120 : Tree := (.leaf [o23x5913,o23x4617])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0121 : Tree := (.split [o23x4295,o23x5559,o23x4667]
    q23x6f4Part0117 q23x6f4Part0118 q23x6f4Part0119 q23x6f4Part0120)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0122 : Tree := (.split [o23x4409, o23x5620, o23x4218,
    o23x5624, o23x4126, o23x5647, o23x4378, o23x5900,
   o23x4086, o23x5654, o23x5729, o23x4060, o23x4132, o23x5643, o23x4648, o23x5763, o23x4804,
   o23x5741, o23x4840, o23x5812, o23x6003, o23x4601, o23x4367, o23x5599, o23x5842, o23x5590,
   o23x4659, o23x5650, o23x4630, o23x4413, o23x4198, o23x4009, o23x5592, o23x5762] q23x6f4Part0106
    q23x6f4Part0111 q23x6f4Part0116 q23x6f4Part0121)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0123 : Tree := (.leaf [o23x5578, o23x5620, o23x5624,
    o23x5810, o23x4688, o23x4023,
   o23x5729, o23x5599, o23x5590, o23x5650, o23x4007])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0124 : Tree := (.leaf [o23x5578, o23x5810])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0125 : Tree := (.leaf [o23x4648])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0126 : Tree := (.leaf [o23x5578,o23x5810,o23x4688])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0127 : Tree := (.leaf [o23x5578,o23x4648,o23x5840])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0128 : Tree := (.split [o23x5620, o23x5624, o23x5900,
    o23x4304, o23x4023, o23x5729, o23x5538, o23x5730,
   o23x5599, o23x5650, o23x4009, o23x5762] q23x6f4Part0124 q23x6f4Part0125 q23x6f4Part0126
    q23x6f4Part0127)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0129 : Tree := (.leaf [o23x5664, o23x5888])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0130 : Tree := (.leaf [o23x5620,o23x5624,o23x5650])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0131 : Tree := (.leaf
    [o23x4619,o23x5996,o23x5860,o23x4508,o23x5995])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0132 : Tree := (.leaf [o23x5624,o23x5996,o23x4508,o23x5888])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0133 : Tree := (.split [o23x5578, o23x5810, o23x4688,
    o23x5581, o23x4060, o23x4533, o23x4610, o23x4413,
   o23x5762, o23x5937] q23x6f4Part0129 q23x6f4Part0130 q23x6f4Part0131 q23x6f4Part0132)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0134 : Tree := (.leaf [o23x5620, o23x5810])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0135 : Tree := (.leaf [o23x5620,o23x4648])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0136 : Tree := (.leaf [o23x5620,o23x4617])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0137 : Tree := (.leaf [o23x5620,o23x4617])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0138 : Tree := (.split [o23x5578, o23x5624, o23x5996,
    o23x5840, o23x5599, o23x5650, o23x4610, o23x5977,
   o23x5762, o23x5937, o23x5760, o23x4109] q23x6f4Part0134 q23x6f4Part0135 q23x6f4Part0136
    q23x6f4Part0137)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0139 : Tree := (.split [o23x4409, o23x4218, o23x4295,
    o23x4126, o23x5647, o23x4520, o23x5554, o23x4086,
   o23x5936, o23x3966, o23x5559, o23x4028, o23x5741, o23x5938, o23x5909, o23x5812, o23x4667,
   o23x6004, o23x4367, o23x4793, o23x4208, o23x6005, o23x5842, o23x5732, o23x4047, o23x5845,
   o23x4198, o23x5994] q23x6f4Part0123 q23x6f4Part0128 q23x6f4Part0133 q23x6f4Part0138)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0140 : Tree := (.leaf [o23x4023, o23x5840, o23x5730])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0141 : Tree := (.leaf [o23x4023,o23x5590])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0142 : Tree := (.leaf [o23x5654,o23x5840,o23x5730])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0143 : Tree := (.leaf [o23x5840,o23x5760])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0144 : Tree := (.split [o23x4218, o23x5624, o23x6003,
   o23x4009] q23x6f4Part0140 q23x6f4Part0141 q23x6f4Part0142 q23x6f4Part0143)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0145 : Tree := (.leaf [o23x4218,o23x5590])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0146 : Tree := (.leaf [o23x4218,o23x5590])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0147 : Tree := (.leaf [o23x4218,o23x5840])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0149 : Tree := (.split
    [o23x5624,o23x5765,o23x5940,o23x5592,o23x5760] q23x6f4Part0145 q23x6f4Part0146
    q23x6f4Part0147 q23x6f4Part0148)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0150 : Tree := (.leaf [o23x5578, o23x5624])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0151 : Tree := (.leaf [o23x5624])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0152 : Tree := (.leaf [o23x5578,o23x6005])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0153 : Tree := (.leaf [o23x5578])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0154 : Tree := (.split [o23x4218, o23x4617, o23x4474,
    o23x4533, o23x4028, o23x5840, o23x5909, o23x4096,
   o23x5955, o23x5958, o23x5941, o23x5760] q23x6f4Part0150 q23x6f4Part0151 q23x6f4Part0152
    q23x6f4Part0153)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0155 : Tree := (.leaf [o23x4218, o23x5624])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0156 : Tree := (.leaf [o23x4096,o23x5914,o23x5940])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0157 : Tree := (.leaf
    [o23x4218,o23x4533,o23x4028,o23x4096,o23x4522])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0158 : Tree := (.leaf [o23x5690,o23x5914,o23x5939])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0159 : Tree := (.split [o23x4617, o23x4474, o23x4060,
    o23x5765, o23x5840, o23x5941, o23x5592, o23x5760] q23x6f4Part0155 q23x6f4Part0156
    q23x6f4Part0157 q23x6f4Part0158)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0160 : Tree := (.split [o23x4409, o23x5620, o23x4295,
    o23x5913, o23x4378, o23x5900, o23x4520, o23x4304,
   o23x5554, o23x5655, o23x5936, o23x3966, o23x5558, o23x4132, o23x5559, o23x5643, o23x4648,
   o23x4624, o23x5741, o23x5938, o23x5812, o23x4667, o23x5764, o23x5912, o23x4367, o23x5599,
   o23x5573, o23x5842, o23x5650, o23x5659, o23x4413, o23x5664, o23x5845, o23x6006, o23x5979,
   o23x4634, o23x4662, o23x5762, o23x5994, o23x5937] q23x6f4Part0144 q23x6f4Part0149
    q23x6f4Part0154 q23x6f4Part0159)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0161 : Tree := (.split [o23x5740, o23x5899, o23x5588,
    o23x4020, o23x5737, o23x4058, o23x4211, o23x5726,
   o23x5555, o23x4203, o23x5997, o23x4680, o23x5557, o23x4664, o23x5738, o23x4639, o23x5619,
   o23x5561, o23x4815, o23x5585, o23x4381, o23x5604, o23x5742, o23x4067, o23x4214, o23x5565,
   o23x5645, o23x5739, o23x5998, o23x5999, o23x5767, o23x5974, o23x5761, o23x5696, o23x4076,
   o23x4206, o23x4578, o23x4195, o23x4196, o23x4845, o23x4891, o23x5818, o23x5636, o23x5576,
   o23x4260, o23x4172, o23x5743, o23x5735, o23x5759, o23x5736, o23x6000] q23x6f4Part0101
    q23x6f4Part0122 q23x6f4Part0139 q23x6f4Part0160)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0162 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0163 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0166 : Tree := (.split [o23x4016, o23x4022, o23x4038,
    o23x3992, o23x4348, o23x4014] q23x6f4Part0162 q23x6f4Part0163 q23x6f4Part0164
    q23x6f4Part0165)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0167 : Tree := (.leaf [o23x4016,o23x4022])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0168 : Tree := (.leaf [o23x4016,o23x4022,o23x4912])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0169 : Tree := (.leaf [o23x4022])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0170 : Tree := (.leaf [o23x5996,o23x4912])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0171 : Tree := (.split
    [o23x4017,o23x5891,o23x4038,o23x3992,o23x4348,o23x5736] q23x6f4Part0167 q23x6f4Part0168
    q23x6f4Part0169 q23x6f4Part0170)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0172 : Tree := (.leaf [o23x4022, o23x4038,
   o23x4800])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0173 : Tree := (.leaf [o23x4699,o23x4038,o23x4464])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0174 : Tree := (.leaf [o23x4699,o23x4038,o23x6010,o23x4464])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0175 : Tree := (.leaf [o23x4699,o23x6010,o23x4464])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0176 : Tree := (.split [o23x5551, o23x5891, o23x5890,
    o23x3992, o23x4348, o23x5736] q23x6f4Part0172 q23x6f4Part0173 q23x6f4Part0174
    q23x6f4Part0175)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0177 : Tree := (.leaf [o23x4038, o23x6011, o23x3992,
   o23x4348])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0178 : Tree := (.leaf [o23x6011,o23x3992,o23x4348,o23x4912])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0179 : Tree := (.leaf [o23x6011,o23x6010])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0180 : Tree := (.leaf [o23x4533,o23x6011,o23x6010,o23x4912])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0181 : Tree := (.split [o23x5891, o23x5996, o23x4699,
    o23x5783, o23x5736] q23x6f4Part0177 q23x6f4Part0178 q23x6f4Part0179 q23x6f4Part0180)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0182 : Tree := (.split [o23x5578, o23x5710, o23x5552,
    o23x5831, o23x4711,
   o23x5726, o23x5882, o23x4475, o23x3969, o23x4119, o23x5585, o23x4158, o23x5757, o23x5563,
   o23x4067, o23x4716, o23x5889, o23x4072, o23x6009, o23x5827, o23x4009, o23x4791] q23x6f4Part0166
    q23x6f4Part0171 q23x6f4Part0176 q23x6f4Part0181)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0183 : Tree := (.leaf [o23x4884])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0184 : Tree := (.leaf [o23x5936,o23x5996,o23x5760,o23x4884])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0185 : Tree := (.leaf [o23x5996])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0186 : Tree := (.leaf [o23x5936,o23x5996,o23x4533,o23x5760])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0187 : Tree := (.split [o23x5552, o23x5831, o23x5738,
    o23x4158, o23x4038,
   o23x4716, o23x3992, o23x4348, o23x4009] q23x6f4Part0183 q23x6f4Part0184 q23x6f4Part0185
    q23x6f4Part0186)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0188 : Tree := (.leaf [o23x5588, o23x4038, o23x4716,
    o23x3992])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0189 : Tree := (.leaf [o23x5588,o23x4038,o23x4413])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0190 : Tree := (.leaf [o23x4716,o23x4348,o23x4413])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0191 : Tree := (.leaf [o23x5588,o23x4413])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0192 : Tree := (.split [o23x5555, o23x5936, o23x5996,
    o23x5738, o23x4533, o23x4640, o23x4508, o23x4806,
   o23x4610, o23x5881] q23x6f4Part0188 q23x6f4Part0189 q23x6f4Part0190 q23x6f4Part0191)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0193 : Tree := (.leaf [o23x3992, o23x4348])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0195 : Tree := (.leaf [o23x6011,o23x4072])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0196 : Tree := (.leaf [o23x4413])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0197 : Tree := (.split [o23x5831, o23x5996, o23x4475,
    o23x4533, o23x4649, o23x4699, o23x4716, o23x6010] q23x6f4Part0193 q23x6f4Part0194
    q23x6f4Part0195 q23x6f4Part0196)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0198 : Tree := (.leaf [o23x4649, o23x4716])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0199 : Tree := (.leaf [o23x5588])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0200 : Tree := (.leaf [o23x5588,o23x4649,o23x6011,o23x5833])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0201 : Tree := (.leaf [o23x5588,o23x5833])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0202 : Tree := (.split [o23x5831, o23x5936, o23x5996,
    o23x4533, o23x4508, o23x4610, o23x4413, o23x4594] q23x6f4Part0198 q23x6f4Part0199
    q23x6f4Part0200 q23x6f4Part0201)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0203 : Tree := (.split [o23x5578, o23x5710, o23x4711,
    o23x5897, o23x5726, o23x4619, o23x3966, o23x4028,
   o23x3969, o23x5585, o23x5757, o23x4067, o23x4793, o23x5889, o23x4909, o23x4047, o23x5783,
   o23x4912, o23x5994, o23x5736] q23x6f4Part0187 q23x6f4Part0192 q23x6f4Part0197
    q23x6f4Part0202)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0204 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0205 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0206 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0207 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0208 : Tree := (.split [o23x5578,
   o23x3969, o23x5757, o23x4716, o23x5889, o23x4072, o23x6009, o23x5827] q23x6f4Part0204
    q23x6f4Part0205 q23x6f4Part0206 q23x6f4Part0207)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0209 : Tree := (.leaf [o23x5726,
   o23x4072])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0210 : Tree := (.leaf [o23x5726,o23x4533,o23x4072,o23x4912])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0211 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0212 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0213 : Tree := (.split [o23x5578, o23x4028, o23x3969,
    o23x5757, o23x4716, o23x5889, o23x6009] q23x6f4Part0209 q23x6f4Part0210 q23x6f4Part0211
    q23x6f4Part0212)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0214 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0215 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0216 : Tree := (.split [o23x5710, o23x5551, o23x5552,
    o23x5831, o23x4711, o23x5897, o23x5529, o23x4619,
   o23x4475, o23x5883, o23x4649, o23x4624, o23x4699, o23x4158, o23x5563, o23x4067, o23x6012,
   o23x4869, o23x5987, o23x4788, o23x5999, o23x5767, o23x6013, o23x5841, o23x6011, o23x6010,
   o23x5826, o23x5576, o23x4782, o23x4791, o23x5736, o23x4464, o23x6014] q23x6f4Part0208
    q23x6f4Part0213 q23x6f4Part0214 q23x6f4Part0215)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0217 : Tree := (.leaf [o23x5936,
   o23x4716, o23x5782, o23x6009])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0218 : Tree := (.leaf [o23x5936,o23x5763,o23x4716,o23x4413])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0219 : Tree := (.leaf [o23x3969,o23x6016,o23x5782,o23x4413])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0220 : Tree := (.leaf
    [o23x5588,o23x5936,o23x5763,o23x6016,o23x4413])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0221 : Tree := (.split [o23x5710, o23x4711,
   o23x5726, o23x4649, o23x4699, o23x4067, o23x6011, o23x5889, o23x5994] q23x6f4Part0217
    q23x6f4Part0218 q23x6f4Part0219 q23x6f4Part0220)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0222 : Tree := (.leaf [o23x4711, o23x3966, o23x4649,
    o23x4699, o23x4067, o23x6011])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0223 : Tree := (.leaf [o23x4711,o23x3966,o23x4610])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0224 : Tree := (.leaf
    [o23x4711,o23x4649,o23x4699,o23x6011,o23x6016])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0225 : Tree := (.leaf [o23x6016,o23x4610,o23x4513])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0226 : Tree := (.split [o23x5710, o23x5588, o23x5726,
    o23x5936, o23x5763, o23x5889, o23x4413, o23x5994] q23x6f4Part0222 q23x6f4Part0223
    q23x6f4Part0224 q23x6f4Part0225)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0227 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0228 : Tree := (.leaf [o23x5710, o23x4711, o23x4699,
    o23x6011])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0229 : Tree := (.leaf [o23x4617,o23x4470])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0230 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0231 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0232 : Tree := (.split [o23x5588, o23x5936, o23x6017,
    o23x5763, o23x6016, o23x4413, o23x4513, o23x4198] q23x6f4Part0228 q23x6f4Part0229
    q23x6f4Part0230 q23x6f4Part0231)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0233 : Tree := (.split [o23x5578, o23x5831, o23x5897,
    o23x4619, o23x5996, o23x4533, o23x4028, o23x4708,
   o23x5585, o23x5757, o23x4508, o23x4693, o23x5780, o23x4909, o23x4047, o23x5783, o23x5826,
   o23x4912, o23x6015, o23x5736, o23x4594, o23x5833, o23x6014] q23x6f4Part0221 q23x6f4Part0226
    q23x6f4Part0227 q23x6f4Part0232)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0234 : Tree := (.split [o23x4409, o23x5740, o23x5899,
    o23x4126, o23x4519, o23x4203, o23x4688, o23x5581,
   o23x5756, o23x4894, o23x5711, o23x5884, o23x5822, o23x5644, o23x4094, o23x5860, o23x4381,
   o23x5811, o23x4543, o23x5885, o23x4651, o23x4214, o23x4077, o23x4895, o23x4792, o23x5998,
   o23x4896, o23x4522, o23x5745, o23x6007, o23x6008, o23x5731, o23x4115, o23x5732, o23x5761,
   o23x4721, o23x5814, o23x4789, o23x4048, o23x4491, o23x5941, o23x5577, o23x4713, o23x4591,
   o23x5887, o23x5888, o23x5646] q23x6f4Part0182 q23x6f4Part0203 q23x6f4Part0216
    q23x6f4Part0233)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0235 : Tree := (.leaf [o23x4126, o23x5741, o23x5814])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0236 : Tree := (.leaf [o23x4126,o23x5741,o23x5664,o23x5762])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0237 : Tree := (.leaf [o23x4126,o23x5814])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0238 : Tree := (.leaf [o23x5814,o23x5762,o23x5937])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0239 : Tree := (.split [o23x4211, o23x4619,
   o23x4688, o23x4060, o23x5711, o23x5860, o23x5811, o23x5995, o23x4206, o23x5888] q23x6f4Part0235
    q23x6f4Part0236 q23x6f4Part0237 q23x6f4Part0238)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0240 : Tree := (.leaf [o23x4619, o23x4688, o23x5696,
    o23x4048])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0241 : Tree := (.leaf [o23x5696])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0242 : Tree := (.leaf [o23x4619,o23x4688,o23x5860,o23x4048])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0243 : Tree := (.leaf [o23x4619])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0244 : Tree := (.split [o23x4617, o23x4378, o23x4211,
    o23x5741, o23x5901, o23x5599, o23x5664, o23x5762,
   o23x5937] q23x6f4Part0240 q23x6f4Part0241 q23x6f4Part0242 q23x6f4Part0243)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0245 : Tree := (.leaf [o23x4126])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0246 : Tree := (.leaf [o23x5971,o23x5762])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0247 : Tree := (.leaf [o23x4126,o23x4577])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0248 : Tree := (.leaf [o23x4126,o23x5971,o23x4577,o23x6023])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0249 : Tree := (.split [o23x4617, o23x4619, o23x4688,
    o23x5860, o23x5995, o23x5814, o23x5783, o23x5888] q23x6f4Part0245 q23x6f4Part0246
    q23x6f4Part0247 q23x6f4Part0248)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0250 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0251 : Tree := (.leaf [o23x5664,o23x5937])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0252 : Tree := (.leaf [o23x5814])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0253 : Tree := (.leaf [o23x5958,o23x6023])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0254 : Tree := (.split
    [o23x4617,o23x5970,o23x4619,o23x5971,o23x5860,o23x5921,o23x5762,o23x6024] q23x6f4Part0250
    q23x6f4Part0251 q23x6f4Part0252 q23x6f4Part0253)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0255 : Tree := (.split [o23x4409, o23x4295, o23x4519,
    o23x5913, o23x5726,
   o23x5996, o23x3966, o23x4028, o23x5619, o23x5585, o23x5742, o23x4035, o23x4793, o23x6005,
   o23x5732, o23x4047, o23x5994, o23x5736, o23x4594, o23x5646] q23x6f4Part0239 q23x6f4Part0244
    q23x6f4Part0249 q23x6f4Part0254)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0256 : Tree := (.leaf [o23x5620, o23x5655, o23x6005])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0257 : Tree := (.leaf [o23x5620,o23x5655])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0258 : Tree := (.leaf [o23x4619,o23x6005])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0259 : Tree := (.leaf [o23x5655])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0260 : Tree := (.split [o23x5900, o23x4473, o23x5741,
   o23x4047, o23x5664, o23x5937] q23x6f4Part0256 q23x6f4Part0257 q23x6f4Part0258
    q23x6f4Part0259)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0261 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0262 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0263 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0264 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0265 : Tree := (.split
    [o23x5620,o23x5655,o23x5741,o23x5659,o23x5664,o23x5937] q23x6f4Part0261 q23x6f4Part0262
    q23x6f4Part0263 q23x6f4Part0264)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0266 : Tree := (.leaf [o23x6005, o23x5664, o23x6023,
   o23x5937])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0267 : Tree := (.leaf [o23x5741,o23x5664,o23x6023,o23x5937])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0268 : Tree := (.leaf [o23x5860,o23x6005,o23x6023,o23x6024])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0269 : Tree := (.leaf [o23x6023,o23x6024])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0270 : Tree := (.split [o23x4619, o23x4473, o23x5921,
    o23x4561, o23x4047] q23x6f4Part0266 q23x6f4Part0267 q23x6f4Part0268 q23x6f4Part0269)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0271 : Tree := (.leaf [o23x5741, o23x5921,
   o23x6025])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0272 : Tree := (.leaf [o23x5655,o23x5741,o23x6026])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0273 : Tree := (.leaf [o23x5921,o23x6025,o23x6024])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0274 : Tree := (.leaf [o23x5741,o23x5921,o23x6025,o23x6024])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0275 : Tree := (.split [o23x4265, o23x4473, o23x4641,
    o23x4047, o23x5664, o23x5937] q23x6f4Part0271 q23x6f4Part0272 q23x6f4Part0273
    q23x6f4Part0274)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0276 : Tree := (.split [o23x4409, o23x4295, o23x5913,
    o23x4617, o23x4378, o23x5970, o23x4474, o23x3966,
   o23x5943, o23x4028, o23x5619, o23x5742, o23x4521, o23x4035, o23x5901, o23x5599, o23x4871,
   o23x5975, o23x5958, o23x5976, o23x4260, o23x5762] q23x6f4Part0260 q23x6f4Part0265
    q23x6f4Part0270 q23x6f4Part0275)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0277 : Tree := (.leaf [o23x5913, o23x5726,
   o23x5888])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0278 : Tree := (.leaf
    [o23x5913,o23x5726,o23x5971,o23x5742,o23x5921,o23x6023])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0279 : Tree := (.leaf [o23x6016,o23x4513,o23x5888])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0280 : Tree := (.leaf
    [o23x5913,o23x5971,o23x5921,o23x4513,o23x6023])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0281 : Tree := (.split [o23x4295, o23x4126,
   o23x4688, o23x3966, o23x4894, o23x4793, o23x5732, o23x4631] q23x6f4Part0277 q23x6f4Part0278
    q23x6f4Part0279 q23x6f4Part0280)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0282 : Tree := (.leaf [o23x4688, o23x4894, o23x5814])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0283 : Tree := (.leaf [o23x4688,o23x5975,o23x5976,o23x5762])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0284 : Tree := (.leaf
    [o23x4126,o23x4688,o23x4894,o23x4631,o23x4513])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0285 : Tree := (.leaf [o23x5619,o23x5814,o23x5976,o23x4513])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0286 : Tree := (.split [o23x4295, o23x5913, o23x3966,
    o23x5971, o23x5742, o23x5921, o23x4793, o23x4260,
   o23x6023] q23x6f4Part0282 q23x6f4Part0283 q23x6f4Part0284 q23x6f4Part0285)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0287 : Tree := (.leaf [o23x5831, o23x6017])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0288 : Tree := (.leaf [o23x4295,o23x5913,o23x5921,o23x6023])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0289 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0290 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0291 : Tree := (.split [o23x4126, o23x4688, o23x4470,
    o23x4894, o23x5732, o23x6016, o23x4631, o23x4513] q23x6f4Part0287 q23x6f4Part0288
    q23x6f4Part0289 q23x6f4Part0290)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0292 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0293 : Tree := (.split [o23x4409, o23x4519, o23x4617,
    o23x4619, o23x5996, o23x4028, o23x5957, o23x5585,
   o23x5860, o23x5927, o23x4035, o23x5995, o23x6005, o23x4630, o23x4609, o23x4577, o23x4047,
   o23x5783, o23x4068, o23x4591, o23x4636, o23x4594, o23x5646] q23x6f4Part0281 q23x6f4Part0286
    q23x6f4Part0291 q23x6f4Part0292)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0294 : Tree := (.leaf [o23x3966, o23x5860,
   o23x6005, o23x5958])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0295 : Tree := (.leaf [o23x3966,o23x5958])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0296 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0297 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0298 : Tree := (.split [o23x4409,
   o23x5619, o23x5585, o23x4035, o23x5975, o23x4260, o23x5762] q23x6f4Part0294 q23x6f4Part0295
    q23x6f4Part0296 q23x6f4Part0297)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0299 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0300 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0301 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0302 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0303 : Tree := (.split [o23x4409, o23x5619, o23x4035,
    o23x4871, o23x5975, o23x5958, o23x4260, o23x5762] q23x6f4Part0299 q23x6f4Part0300
    q23x6f4Part0301 q23x6f4Part0302)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0304 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0305 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0306 : Tree := (.split [o23x4295, o23x4519, o23x5913,
    o23x4617, o23x4378, o23x4265, o23x5970, o23x4140,
   o23x5996, o23x5971, o23x5822, o23x4597, o23x5742, o23x4521, o23x5901, o23x5921, o23x5939,
   o23x4115, o23x4630, o23x4609, o23x6025, o23x4047, o23x5976, o23x5823, o23x6027, o23x4891,
   o23x4875, o23x4065, o23x4051, o23x4052, o23x6023, o23x4264, o23x6024] q23x6f4Part0298
    q23x6f4Part0303 q23x6f4Part0304 q23x6f4Part0305)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0307 : Tree := (.split [o23x5578, o23x4066, o23x4876,
    o23x5588, o23x5897, o23x4203, o23x5581, o23x5936,
   o23x5558, o23x4533, o23x4639, o23x4821, o23x5763, o23x4640, o23x4624, o23x4032, o23x5627,
   o23x5938, o23x5840, o23x4892, o23x5972, o23x4806, o23x5565, o23x5731, o23x5780, o23x6018,
   o23x4789, o23x4909, o23x4610, o23x5977, o23x6019, o23x6020, o23x4197, o23x6021, o23x4801,
   o23x4053, o23x5993, o23x4413, o23x5941, o23x5576, o23x4198, o23x5577, o23x5979, o23x4634,
   o23x4913, o23x6022, o23x5760] q23x6f4Part0255 q23x6f4Part0276 q23x6f4Part0293
    q23x6f4Part0306)
/-- Generated certificate helper. -/
noncomputable def q23x6f4Part0308 : Tree := (.split [] q23x6f4Part0080 q23x6f4Part0161
    q23x6f4Part0234 q23x6f4Part0307)

/-- Generated certificate tree. -/
noncomputable def q23x6f4 : Tree := q23x6f4Part0308
theorem okq23x6f4 : (covered 23 dirs23 (3, 0, 1) (0, 0, 1) (1, 1, 0) q23x6f4 |||
  (sunMask% [
      "104z24/81z15/2z147/8z316/8008z1545/10082z40/1z13/18001z16/8z133/1cz28/18004z12",
      "5/2z1038/1z31/605z26/1z27/80002z181/1z290/188001101z83/18040000000402040000000",
      "0100830081z18/20000020000100000032z18/48000400004z38/3b4z17/6000168z10/440c400",
      "0004080100811600019z17/400040000600014000450100000008000000002000001z33/400010",
      "00008z12/4004008z12/800000008041z26/82z24/4z11/100518z18/180230001z24/600801z1",
      "7/c000400000000100030003z29/1z30/100230003z27/c01z42/4z10/4480000001200008z36/",
      "40000008048000024z15/8z26/414000a00000000040000000001z42/4000043z12/1z22/9z31/",
      "2822000040040000008000018z10/819z518/2800000000020800001z116/8z19/1z345/2z84/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
