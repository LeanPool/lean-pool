/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x8 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x8f3` for the tripleq17x8face3 case. -/
noncomputable def q17x8f3Part0000 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0001 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0002 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0003 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0004 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0005 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0006 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0007 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0008 : Tree := (.leaf
    [o17x4785,o17x4884,o17x5346,o17x4986,o17x5281])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0009 : Tree := (.split [o17x4737, o17x4758, o17x4727,
    o17x5197, o17x5347, o17x5070, o17x5154, o17x5085,
   o17x4750, o17x5237, o17x5273, o17x4725] q17x8f3Part0005 q17x8f3Part0006 q17x8f3Part0007
    q17x8f3Part0008)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0010 : Tree := (.split [o17x4818, o17x5246, o17x4869,
    o17x4832, o17x5282, o17x4937, o17x4920, o17x4921,
   o17x5010, o17x4882, o17x5413, o17x4865, o17x4927, o17x4723, o17x5003, o17x5414, o17x5415,
   o17x5416, o17x5417, o17x5188, o17x5019, o17x5418, o17x5052] q17x8f3Part0002 q17x8f3Part0003
    q17x8f3Part0004 q17x8f3Part0009)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0011 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0012 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0014 : Tree := (.leaf [o17x5131])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0015 : Tree := (.split [o17x4729, o17x5085, o17x4708,
    o17x4922, o17x5186, o17x4669, o17x5146, o17x5112,
   o17x4672, o17x5187, o17x5031, o17x4924, o17x5188, o17x4696] q17x8f3Part0011 q17x8f3Part0012
    q17x8f3Part0013 q17x8f3Part0014)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0016 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0017 : Tree := (.leaf [o17x4729, o17x4672, o17x5187,
    o17x5423])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0018 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0019 : Tree := (.leaf [o17x4785,o17x4884,o17x5346])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0020 : Tree := (.leaf [o17x4785,o17x5346,o17x4672,o17x5187])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0021 : Tree := (.split [o17x5347, o17x4882, o17x5085,
    o17x5240, o17x5237, o17x5273, o17x5017, o17x5414,
   o17x5188] q17x8f3Part0017 q17x8f3Part0018 q17x8f3Part0019 q17x8f3Part0020)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0022 : Tree := (.leaf [o17x5355, o17x5131, o17x5188,
    o17x5423])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0023 : Tree := (.leaf
    [o17x4882,o17x5085,o17x4669,o17x5188,o17x5423])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0024 : Tree := (.leaf [o17x5355])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0025 : Tree := (.leaf [o17x5355,o17x5131,o17x5423])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0026 : Tree := (.split [o17x5347, o17x5240, o17x5237,
    o17x5273, o17x5186, o17x5146, o17x4672, o17x5187,
   o17x4924] q17x8f3Part0022 q17x8f3Part0023 q17x8f3Part0024 q17x8f3Part0025)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0027 : Tree := (.split [o17x4737, o17x4818, o17x5246,
    o17x4758, o17x4727, o17x5197, o17x4937, o17x5070,
   o17x4920, o17x5154, o17x4921, o17x5010, o17x4750, o17x4927, o17x5419, o17x5009, o17x4994,
   o17x5420, o17x4986, o17x5421, o17x5036, o17x5176, o17x5013, o17x5052, o17x4725, o17x5422]
    q17x8f3Part0015 q17x8f3Part0016 q17x8f3Part0021 q17x8f3Part0026)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0028 : Tree := (.split [o17x5236, o17x5165, o17x5351,
    o17x4759, o17x4699, o17x5211, o17x5195,
    o17x4990, o17x4766, o17x5160, o17x5206, o17x4783, o17x4923, o17x4739, o17x5170, o17x4769,
    o17x5045, o17x4770, o17x4932, o17x4784, o17x5208, o17x4928, o17x5409, o17x5212, o17x5410,
    o17x5179, o17x4683, o17x5041, o17x5411, o17x5164, o17x5412] q17x8f3Part0000 q17x8f3Part0001
    q17x8f3Part0010 q17x8f3Part0027)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0029 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0030 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0031 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0032 : Tree := (.leaf [o17x5201])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0033 : Tree := (.leaf [o17x5214,o17x5347,o17x5216])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0034 : Tree := (.split [o17x5236, o17x4737, o17x5351,
    o17x4881, o17x5204, o17x5431,
   o17x4921, o17x4739] q17x8f3Part0030 q17x8f3Part0031 q17x8f3Part0032 q17x8f3Part0033)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0035 : Tree := (.leaf
    [o17x5201,o17x4764,o17x4846,o17x4881,o17x5204,o17x5431])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0036 : Tree := (.leaf [o17x4764, o17x4737])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0037 : Tree := (.leaf [o17x5201,o17x4764])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0038 : Tree := (.leaf
    [o17x5264,o17x4848,o17x4872,o17x5008,o17x5242])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0039 : Tree := (.leaf [o17x4764,o17x4737])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0040 : Tree := (.split [o17x4821, o17x5248, o17x4846,
    o17x5216, o17x4881, o17x5204, o17x5431, o17x4841,
   o17x4997, o17x5432, o17x5329, o17x5433] q17x8f3Part0036 q17x8f3Part0037 q17x8f3Part0038
    q17x8f3Part0039)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0041 : Tree := (.leaf [o17x5236, o17x4821, o17x4737,
    o17x4846, o17x5214, o17x5347, o17x5216, o17x4881,
   o17x5434, o17x4739])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0042 : Tree := (.split [o17x4785, o17x5246,
   o17x4869, o17x4884, o17x5282, o17x4765, o17x4937, o17x5318, o17x5010, o17x5413, o17x5160,
   o17x5427, o17x5003, o17x4940, o17x4763, o17x5416, o17x5174, o17x5343, o17x5281, o17x5428,
   o17x5429, o17x5430] q17x8f3Part0034 q17x8f3Part0035 q17x8f3Part0040 q17x8f3Part0041)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0043 : Tree := (.leaf [o17x4764])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0044 : Tree := (.leaf [o17x4764])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0045 : Tree := (.leaf [o17x5153,o17x5248,o17x4846])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0046 : Tree := (.leaf [o17x4764])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0047 : Tree := (.split [o17x5201, o17x5246, o17x5352,
   o17x5204, o17x4928] q17x8f3Part0043 q17x8f3Part0044 q17x8f3Part0045 q17x8f3Part0046)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0048 : Tree := (.leaf [o17x5201,o17x5142,o17x5153,o17x5389])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0049 : Tree := (.leaf
    [o17x5153,o17x4717,o17x5440,o17x5295,o17x5248,o17x5441,o17x5442])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0050 : Tree := (.leaf [o17x5201, o17x5204])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0051 : Tree := (.leaf [o17x5201,o17x5153])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0052 : Tree := (.leaf [o17x5249,o17x4869,o17x5015,o17x5442])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0053 : Tree := (.leaf [o17x4869])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0054 : Tree := (.split [o17x4785, o17x5248, o17x4846,
    o17x5246, o17x5216, o17x4791, o17x4872, o17x4763,
   o17x5329] q17x8f3Part0050 q17x8f3Part0051 q17x8f3Part0052 q17x8f3Part0053)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0055 : Tree := (.split [o17x4821, o17x4884, o17x4778,
    o17x4881, o17x4937, o17x4972, o17x5431, o17x5318,
   o17x5301, o17x5294, o17x4841, o17x5435, o17x5413, o17x5008, o17x5242, o17x5160, o17x4997,
   o17x4767, o17x4903, o17x5436, o17x5437, o17x4940, o17x5438, o17x5439, o17x5391, o17x5014,
   o17x5174, o17x5339, o17x4969, o17x4746, o17x5433] q17x8f3Part0047 q17x8f3Part0048
    q17x8f3Part0049 q17x8f3Part0054)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0056 : Tree := (.leaf [o17x5246, o17x4789, o17x5339])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0057 : Tree := (.leaf [o17x5295,o17x4789,o17x5015])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0058 : Tree := (.leaf [o17x5295,o17x4789,o17x5015])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0059 : Tree := (.leaf [o17x5316,o17x4789,o17x5278])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0060 : Tree := (.split [o17x4848, o17x5413,
   o17x4940, o17x4763, o17x5184] q17x8f3Part0056 q17x8f3Part0057 q17x8f3Part0058
    q17x8f3Part0059)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0061 : Tree := (.leaf [o17x5295,o17x5249,o17x4789,o17x5015])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0062 : Tree := (.leaf [o17x5295,o17x5249,o17x4789,o17x5015])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0063 : Tree := (.leaf [o17x5214,o17x5316,o17x5413])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0064 : Tree := (.leaf [o17x5295,o17x5015,o17x5441])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0065 : Tree := (.leaf [o17x5295,o17x5249,o17x5015])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0066 : Tree := (.leaf [o17x5249,o17x5214,o17x5316])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0067 : Tree := (.split
    [o17x4789,o17x4848,o17x4979,o17x5278,o17x5184] q17x8f3Part0063 q17x8f3Part0064
    q17x8f3Part0065 q17x8f3Part0066)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0068 : Tree := (.split [o17x5264, o17x4821, o17x4785,
    o17x4846, o17x4884, o17x4790, o17x5216, o17x4881,
   o17x4791, o17x5318, o17x5301, o17x5294, o17x4841, o17x5435, o17x5270, o17x5271, o17x4872,
   o17x5242, o17x5266, o17x4903, o17x5009, o17x4836, o17x5016] q17x8f3Part0060 q17x8f3Part0061
    q17x8f3Part0062 q17x8f3Part0067)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0069 : Tree := (.leaf [o17x5236, o17x4921])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0070 : Tree := (.leaf [o17x4764,o17x5434])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0071 : Tree := (.leaf
    [o17x5271,o17x4763,o17x4853,o17x4979,o17x5245])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0072 : Tree := (.leaf [o17x5236,o17x4921])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0073 : Tree := (.split [o17x5246, o17x5347, o17x5318,
   o17x4761, o17x5443] q17x8f3Part0069 q17x8f3Part0070 q17x8f3Part0071 q17x8f3Part0072)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0074 : Tree := (.leaf [o17x5246,
   o17x5347, o17x5434, o17x4979])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0075 : Tree := (.leaf [o17x5246,o17x4791,o17x5242])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0076 : Tree := (.leaf [o17x4789,o17x5242,o17x4979])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0077 : Tree := (.leaf [o17x5246,o17x4789,o17x4979])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0078 : Tree := (.split [o17x5318, o17x5413, o17x5271,
    o17x4872, o17x4903, o17x4763, o17x4853] q17x8f3Part0074 q17x8f3Part0075 q17x8f3Part0076
    q17x8f3Part0077)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0079 : Tree := (.leaf [o17x5290])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0080 : Tree := (.leaf [o17x5301,o17x5290])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0081 : Tree := (.leaf [o17x5249])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0082 : Tree := (.leaf [o17x5249])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0083 : Tree := (.split
    [o17x4789,o17x5318,o17x5271,o17x4872,o17x4853,o17x4979] q17x8f3Part0079 q17x8f3Part0080
    q17x8f3Part0081 q17x8f3Part0082)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0084 : Tree := (.leaf [o17x5236, o17x5249, o17x4937])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0085 : Tree := (.leaf [o17x5246,o17x5318])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0086 : Tree := (.leaf [o17x5249,o17x5318])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0087 : Tree := (.leaf [o17x5249,o17x5246,o17x4937])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0088 : Tree := (.split [o17x4804, o17x5347, o17x4999,
    o17x5271, o17x5317, o17x4853, o17x4979, o17x5245] q17x8f3Part0084 q17x8f3Part0085
    q17x8f3Part0086 q17x8f3Part0087)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0089 : Tree := (.split [o17x5264, o17x4821, o17x4785,
    o17x4846, o17x4869, o17x5214, o17x4884, o17x5316,
   o17x5216, o17x4881, o17x5294, o17x4841, o17x4848, o17x5266, o17x5009, o17x5253, o17x5314,
   o17x5278, o17x5016, o17x5184, o17x5281, o17x4861] q17x8f3Part0073 q17x8f3Part0078
    q17x8f3Part0083 q17x8f3Part0088)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0090 : Tree := (.split [o17x4748, o17x4757, o17x5203,
    o17x4847, o17x4832, o17x5234, o17x4913, o17x5298,
   o17x5001, o17x5306, o17x5300, o17x4920, o17x4901, o17x4882, o17x4902, o17x4990, o17x4766,
   o17x4783, o17x5419, o17x5424, o17x5251, o17x5425, o17x4874, o17x5303, o17x5039, o17x5426,
   o17x5417, o17x5304, o17x4933, o17x5012, o17x5013, o17x4912] q17x8f3Part0042 q17x8f3Part0055
    q17x8f3Part0068 q17x8f3Part0089)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0091 : Tree := (.leaf [o17x5131, o17x4809, o17x4672])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0092 : Tree := (.leaf [o17x4785,o17x5070])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0093 : Tree := (.leaf [o17x4785,o17x4884,o17x5046])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0094 : Tree := (.leaf [o17x5131,o17x4884,o17x4809])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0095 : Tree := (.split [o17x5355, o17x5165, o17x4758,
    o17x4929,
   o17x4986, o17x5345, o17x5037, o17x5223] q17x8f3Part0091 q17x8f3Part0092 q17x8f3Part0093
    q17x8f3Part0094)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0096 : Tree := (.leaf [o17x4758,
   o17x5070, o17x4699])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0097 : Tree := (.leaf [o17x4758,o17x5070,o17x4699])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0098 : Tree := (.leaf [o17x5234,o17x4908,o17x5257,o17x4905])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0099 : Tree := (.leaf [o17x4758,o17x5257,o17x4905])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0100 : Tree := (.split [o17x4785, o17x5165, o17x4884,
    o17x5003, o17x5009, o17x4986, o17x5022] q17x8f3Part0096 q17x8f3Part0097 q17x8f3Part0098
    q17x8f3Part0099)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0101 : Tree := (.leaf [o17x5165, o17x4720])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0102 : Tree := (.leaf [o17x5165,o17x5022])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0103 : Tree := (.leaf [o17x4913,o17x5303,o17x5288])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0104 : Tree := (.leaf [o17x4913,o17x5022])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0105 : Tree := (.split [o17x4785, o17x5250, o17x5234,
    o17x4908, o17x5257, o17x4905, o17x4841, o17x5425,
   o17x5281] q17x8f3Part0101 q17x8f3Part0102 q17x8f3Part0103 q17x8f3Part0104)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0106 : Tree := (.leaf [o17x5165, o17x4809])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0107 : Tree := (.leaf [o17x5165])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0108 : Tree := (.leaf [o17x4908])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0110 : Tree := (.split [o17x5355, o17x4884, o17x5234,
    o17x5257, o17x4720, o17x4841, o17x5425, o17x5288] q17x8f3Part0106 q17x8f3Part0107
    q17x8f3Part0108 q17x8f3Part0109)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0111 : Tree := (.split [o17x4737, o17x4818, o17x5346,
    o17x5197, o17x5347,
   o17x5306, o17x4937, o17x5211, o17x5010, o17x4938, o17x4750, o17x4751, o17x4939, o17x5237,
   o17x5434, o17x5155, o17x4726, o17x4741, o17x5045, o17x5187, o17x5202, o17x4932, o17x5350,
   o17x5176, o17x5189, o17x5163, o17x5164] q17x8f3Part0095 q17x8f3Part0100 q17x8f3Part0105
    q17x8f3Part0110)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0112 : Tree := (.leaf [o17x4758, o17x4986, o17x5045,
    o17x5176])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0113 : Tree := (.leaf [o17x5284,o17x5425,o17x5022,o17x5447])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0114 : Tree := (.leaf [o17x5234,o17x5425,o17x5163])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0115 : Tree := (.leaf
    [o17x5234,o17x5425,o17x5022,o17x5176,o17x5163])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0116 : Tree := (.split [o17x5165, o17x5346, o17x5197,
    o17x5347,
   o17x4699, o17x5195, o17x4726, o17x4771] q17x8f3Part0112 q17x8f3Part0113 q17x8f3Part0114
    q17x8f3Part0115)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0117 : Tree := (.leaf [o17x5346, o17x5197, o17x5318,
    o17x5195, o17x4726])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0118 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0119 : Tree := (.leaf [o17x5216,o17x4841,o17x4912])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0120 : Tree := (.leaf [o17x5346,o17x5197,o17x4726,o17x5189])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0121 : Tree := (.split [o17x5165, o17x4847, o17x5234,
    o17x5298, o17x5347, o17x4902, o17x5425, o17x5174,
   o17x5447] q17x8f3Part0117 q17x8f3Part0118 q17x8f3Part0119 q17x8f3Part0120)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0122 : Tree := (.leaf [o17x5346, o17x4726, o17x5189,
    o17x4722])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0123 : Tree := (.leaf [o17x5203,o17x4912])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0124 : Tree := (.leaf [o17x4821,o17x4912])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0125 : Tree := (.leaf [o17x4821,o17x5189])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0126 : Tree := (.split [o17x4847, o17x5234, o17x4913,
    o17x5347, o17x5216, o17x4881, o17x4841, o17x4902,
   o17x5425, o17x5174] q17x8f3Part0122 q17x8f3Part0123 q17x8f3Part0124 q17x8f3Part0125)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0127 : Tree := (.leaf [o17x5176, o17x5163])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0128 : Tree := (.leaf [o17x5216,o17x4881,o17x4902])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0129 : Tree := (.leaf [o17x5216,o17x4881,o17x4902])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0130 : Tree := (.leaf [o17x5216,o17x4881,o17x4902])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0131 : Tree := (.split [o17x5234, o17x5346, o17x4913,
    o17x5197, o17x5347, o17x5257, o17x4751, o17x4939,
   o17x4726, o17x5425, o17x5202, o17x5189] q17x8f3Part0127 q17x8f3Part0128 q17x8f3Part0129
    q17x8f3Part0130)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0132 : Tree := (.split [o17x4737, o17x4785, o17x4818,
    o17x4884, o17x4908, o17x4759, o17x4937, o17x5300,
   o17x4905, o17x5010, o17x5237, o17x5155, o17x5003, o17x5009, o17x4739, o17x4741, o17x5303,
   o17x5416, o17x4932, o17x5281, o17x5164] q17x8f3Part0116 q17x8f3Part0121 q17x8f3Part0126
    q17x8f3Part0131)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0133 : Tree := (.leaf [o17x5300])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0134 : Tree := (.leaf [o17x5300,o17x5003])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0135 : Tree := (.leaf [o17x5300])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0136 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0137 : Tree := (.split [o17x4737, o17x4818, o17x5346,
    o17x5010, o17x5155,
   o17x4726, o17x5303, o17x5202, o17x4771, o17x5350, o17x5189] q17x8f3Part0133 q17x8f3Part0134
    q17x8f3Part0135 q17x8f3Part0136)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0138 : Tree := (.leaf [o17x5189])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0139 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0140 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0141 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0142 : Tree := (.split
    [o17x4821,o17x4737,o17x5300,o17x5010,o17x5155,o17x5009,o17x5303] q17x8f3Part0138
    q17x8f3Part0139 q17x8f3Part0140 q17x8f3Part0141)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0143 : Tree := (.leaf
    [o17x5264,o17x4821,o17x4737,o17x5231,o17x4846,o17x5249,o17x5009])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0145 : Tree := (.leaf [o17x5264,o17x5300])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0146 : Tree := (.leaf [o17x5264,o17x5300])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0147 : Tree := (.leaf [o17x5264,o17x5271])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0148 : Tree := (.split [o17x4737, o17x5231, o17x5166,
    o17x4804, o17x5346, o17x5195, o17x5155, o17x5202,
   o17x4771, o17x5350] q17x8f3Part0144 q17x8f3Part0145 q17x8f3Part0146 q17x8f3Part0147)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0149 : Tree := (.split [o17x4785, o17x4847, o17x5250,
    o17x4832, o17x5234, o17x4913, o17x5197, o17x5347,
   o17x5216, o17x4881, o17x4759, o17x4937, o17x4841, o17x4902, o17x5285, o17x5251, o17x4739,
   o17x5425, o17x5281, o17x4861] q17x8f3Part0137 q17x8f3Part0142 q17x8f3Part0143
    q17x8f3Part0148)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0150 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0151 : Tree := (.leaf [o17x4908])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0152 : Tree := (.leaf [o17x5231,o17x4908])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0153 : Tree := (.leaf [o17x5231,o17x4908])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0154 : Tree := (.split [o17x5355, o17x4720, o17x4751,
    o17x4935] q17x8f3Part0150 q17x8f3Part0151 q17x8f3Part0152 q17x8f3Part0153)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0155 : Tree := (.leaf [o17x4751,o17x5164])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0156 : Tree := (.leaf [o17x4881,o17x4751,o17x5303])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0157 : Tree := (.leaf [o17x5231,o17x4881,o17x4902])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0158 : Tree := (.leaf [o17x5231,o17x4881,o17x4751])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0159 : Tree := (.split [o17x4908,o17x5216,o17x5176,o17x5163]
    q17x8f3Part0155 q17x8f3Part0156 q17x8f3Part0157 q17x8f3Part0158)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0160 : Tree := (.leaf [o17x5176,o17x5163])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0161 : Tree := (.leaf [o17x4902,o17x5176])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0162 : Tree := (.leaf [o17x4902,o17x5271,o17x4935])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0163 : Tree := (.leaf [o17x4902,o17x5244,o17x5163])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0164 : Tree := (.split [o17x5231,o17x4881] q17x8f3Part0160
    q17x8f3Part0161 q17x8f3Part0162 q17x8f3Part0163)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0165 : Tree := (.leaf [o17x4908,o17x4751,o17x5244])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0166 : Tree := (.leaf [o17x4908])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0167 : Tree := (.leaf [o17x4908,o17x5244])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0168 : Tree := (.leaf [o17x4881,o17x5244])
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0169 : Tree := (.split [o17x5355,o17x5231,o17x4935]
    q17x8f3Part0165 q17x8f3Part0166 q17x8f3Part0167 q17x8f3Part0168)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0170 : Tree := (.split [o17x4737, o17x4785, o17x5166,
    o17x5250, o17x5234, o17x5346, o17x4913, o17x5197,
   o17x5347, o17x4759, o17x4937, o17x5257, o17x4905, o17x4841, o17x5010, o17x5195, o17x4750,
   o17x4939, o17x5237, o17x5155, o17x4726, o17x5251, o17x5425, o17x5045, o17x5187, o17x5202,
   o17x5288, o17x5350, o17x5281] q17x8f3Part0154 q17x8f3Part0159 q17x8f3Part0164
    q17x8f3Part0169)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0171 : Tree := (.split [o17x5236, o17x5246, o17x4869,
    o17x5351, o17x4727, o17x5282, o17x4920, o17x5051,
   o17x4921, o17x5240, o17x5272, o17x5266, o17x5273, o17x4760, o17x4870, o17x5017, o17x5414,
   o17x4923, o17x5018, o17x5444, o17x5314, o17x5000, o17x5196, o17x5445, o17x5446, o17x5036,
   o17x5409, o17x5019, o17x5052] q17x8f3Part0111 q17x8f3Part0132 q17x8f3Part0149
    q17x8f3Part0170)
/-- Generated certificate helper. -/
noncomputable def q17x8f3Part0172 : Tree := (.split [] q17x8f3Part0028 q17x8f3Part0029
    q17x8f3Part0090 q17x8f3Part0171)

/-- Generated certificate tree. -/
noncomputable def q17x8f3 : Tree := q17x8f3Part0172
theorem okq17x8f3 : (covered 17 dirs17 (4, 0, 4) (0, -1, 0) (1, 0, 1) q17x8f3 |||
  (sunMask% [
      "1z76/4z240/308z24/842z345/1z33/2z60/2z26/8z10/12z17/2z208/204000008z46/2z66/88",
      "00000002z27/4z123/1z38/8z27/2z162/41z131/1z296/92z25/1z288/2604000000600000040",
      "81z363/8z104/22000c010000000800004z132/20002001z79/2z43/8z21/20108021z107/2z14",
      "8/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
