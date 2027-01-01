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


/-- Subdivision tree `q17x8f1` for the tripleq17x8face1 case. -/
noncomputable def q17x8f1_part_0000 : Tree := (.leaf [o17x4670, o17x5233])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0001 : Tree := (.leaf [o17x4914,o17x4670])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0002 : Tree := (.leaf [o17x4914,o17x4670])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0003 : Tree := (.leaf [o17x4914,o17x4670])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0004 : Tree := (.split [o17x5231, o17x5082, o17x4818,
    o17x5232, o17x5145] q17x8f1_part_0000 q17x8f1_part_0001 q17x8f1_part_0002 q17x8f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0005 : Tree := (.leaf [o17x4821,o17x5231,o17x4914])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0006 : Tree := (.leaf
    [o17x4819,o17x5082,o17x5234,o17x5232,o17x4914,o17x5145,o17x5235])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0007 : Tree := (.leaf [o17x5236,o17x5082,o17x5232])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0008 : Tree := (.leaf [o17x5236,o17x4922])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0009 : Tree := (.leaf [o17x5082,o17x5232,o17x5145])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0010 : Tree := (.leaf [o17x5236,o17x5237])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0011 : Tree := (.split [o17x5105,o17x5234,o17x4914,o17x5235]
    q17x8f1_part_0007 q17x8f1_part_0008 q17x8f1_part_0009 q17x8f1_part_0010)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0012 : Tree := (.split [o17x4803, o17x4756, o17x4804,
    o17x4805, o17x4806, o17x5224, o17x4807, o17x5225, o17x5226, o17x4809, o17x4810, o17x4811,
    o17x4689, o17x5108, o17x4929, o17x5227, o17x5186, o17x4824, o17x4812, o17x4813, o17x4826,
    o17x4816, o17x5228, o17x5229, o17x5230, o17x5027] q17x8f1_part_0004 q17x8f1_part_0005
    q17x8f1_part_0006 q17x8f1_part_0011)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0013 : Tree := (.leaf [o17x4803,
   o17x5246, o17x5105, o17x5247, o17x5225, o17x4809, o17x5229])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0014 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0015 : Tree := (.leaf [o17x4849])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0016 : Tree := (.leaf [o17x5252])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0017 : Tree := (.leaf [o17x5253])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0018 : Tree := (.split
    [o17x5248,o17x5249,o17x5246,o17x5250,o17x4835,o17x5251,o17x4840] q17x8f1_part_0014
    q17x8f1_part_0015 q17x8f1_part_0016 q17x8f1_part_0017)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0019 : Tree := (.leaf [o17x5254, o17x5255,
   o17x5256])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0020 : Tree := (.leaf
    [o17x5248,o17x5246,o17x5250,o17x5252,o17x5256])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0021 : Tree := (.leaf [o17x5248,o17x5254,o17x5250,o17x5256])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0022 : Tree := (.leaf [o17x5248,o17x5246,o17x5250])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0023 : Tree := (.split [o17x5249, o17x5232, o17x4831,
    o17x4840, o17x4855, o17x4967] q17x8f1_part_0019 q17x8f1_part_0020 q17x8f1_part_0021
    q17x8f1_part_0022)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0024 : Tree := (.leaf
    [o17x5246,o17x4758,o17x5105,o17x5250,o17x4808,o17x4922,o17x5251,o17x4840])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0025 : Tree := (.split [o17x4821, o17x4819, o17x5231,
    o17x4686, o17x4804, o17x4805, o17x5234, o17x5238,
   o17x4810, o17x5239, o17x5240, o17x4914, o17x5135, o17x4823, o17x5241, o17x5242, o17x5243,
   o17x4813, o17x5228, o17x4828, o17x5119, o17x5244, o17x5230, o17x5245] q17x8f1_part_0013
    q17x8f1_part_0018 q17x8f1_part_0023 q17x8f1_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0026 : Tree := (.leaf [o17x5228])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0027 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0028 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0029 : Tree := (.leaf [o17x4813])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0030 : Tree := (.split [o17x4803, o17x4806, o17x5225,
    o17x4809, o17x5262,
   o17x4812, o17x5027] q17x8f1_part_0026 q17x8f1_part_0027 q17x8f1_part_0028 q17x8f1_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0031 : Tree := (.leaf [o17x4803, o17x5225, o17x5262,
   o17x4813, o17x5255])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0032 : Tree := (.leaf [o17x5248,o17x5262,o17x4813])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0033 : Tree := (.leaf [o17x5248,o17x5262])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0034 : Tree := (.leaf [o17x4813,o17x4840,o17x5228,o17x5255])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0035 : Tree := (.split [o17x5263, o17x5234, o17x5252,
    o17x5244, o17x5256] q17x8f1_part_0031 q17x8f1_part_0032 q17x8f1_part_0033 q17x8f1_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0036 : Tree := (.leaf [o17x4803, o17x4895,
   o17x4806])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0037 : Tree := (.leaf [o17x5264,o17x5234])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0038 : Tree := (.leaf [o17x4803,o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0039 : Tree := (.leaf [o17x4803,o17x4806,o17x5225])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0040 : Tree := (.split [o17x5263, o17x4809, o17x5262,
    o17x5252, o17x4852, o17x5256] q17x8f1_part_0036 q17x8f1_part_0037 q17x8f1_part_0038
    q17x8f1_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0041 : Tree := (.leaf [o17x4803, o17x5234, o17x5247,
    o17x5225, o17x4809, o17x4812, o17x4813, o17x5265,
   o17x5228, o17x5255])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0042 : Tree := (.split [o17x4821, o17x4819, o17x5231,
    o17x4686, o17x5254, o17x4804, o17x4805, o17x5232,
   o17x5224, o17x4807, o17x5226, o17x4810, o17x4811, o17x5257, o17x5239, o17x4831, o17x4914,
   o17x5135, o17x5241, o17x5258, o17x4824, o17x5259, o17x4828, o17x5140, o17x5229, o17x4967,
   o17x5260, o17x5261, o17x4898] q17x8f1_part_0030 q17x8f1_part_0035 q17x8f1_part_0040
    q17x8f1_part_0041)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0044 : Tree := (.leaf [o17x4821])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0045 : Tree := (.leaf [o17x4810])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0046 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0047 : Tree := (.split [o17x5236, o17x4806, o17x5108,
    o17x4923] q17x8f1_part_0043 q17x8f1_part_0044 q17x8f1_part_0045 q17x8f1_part_0046)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0048 : Tree := (.leaf [o17x4821])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0049 : Tree := (.leaf [o17x4840])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0050 : Tree := (.leaf [o17x4821])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0052 : Tree := (.split [o17x5236,o17x5247,o17x4823,o17x4923]
    q17x8f1_part_0048 q17x8f1_part_0049 q17x8f1_part_0050 q17x8f1_part_0051)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0053 : Tree := (.leaf [o17x4821,o17x4806,o17x4810,o17x5229])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0058 : Tree := (.split [o17x5236,o17x4806,o17x5108,o17x4923]
    q17x8f1_part_0054 q17x8f1_part_0055 q17x8f1_part_0056 q17x8f1_part_0057)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0059 : Tree := (.split [o17x4803, o17x4756, o17x5231,
    o17x5246, o17x5105, o17x5234, o17x5238, o17x4807,
   o17x5225, o17x4878, o17x4809, o17x4811, o17x4888, o17x4929, o17x4922, o17x5241, o17x5266,
   o17x5267, o17x5235, o17x4813, o17x4816, o17x5228, o17x4828, o17x5230, o17x5027] q17x8f1_part_0047
    q17x8f1_part_0052 q17x8f1_part_0053 q17x8f1_part_0058)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0060 : Tree := (.split [o17x4785, o17x4786, o17x5213,
    o17x5214, o17x4787, o17x4788, o17x4789,
    o17x4790, o17x5215, o17x5216, o17x4707, o17x5217, o17x4792, o17x4793, o17x4794, o17x4795,
    o17x4796, o17x4797, o17x4798, o17x4799, o17x4978, o17x4800, o17x5218, o17x4935, o17x5219,
    o17x5220, o17x5221, o17x5222, o17x4801, o17x5223] q17x8f1_part_0012 q17x8f1_part_0025
    q17x8f1_part_0042 q17x8f1_part_0059)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0061 : Tree := (.leaf [o17x5293])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0062 : Tree := (.leaf [o17x5293,o17x4873,o17x5256])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0063 : Tree := (.leaf [o17x5293,o17x4873,o17x5256])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0064 : Tree := (.leaf [o17x5293,o17x4873,o17x5256])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0065 : Tree := (.split [o17x4821, o17x5246, o17x4786,
    o17x4832, o17x5258, o17x5292] q17x8f1_part_0061 q17x8f1_part_0062 q17x8f1_part_0063
    q17x8f1_part_0064)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0066 : Tree := (.leaf [o17x4869])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0067 : Tree := (.leaf [o17x4869])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0068 : Tree := (.leaf [o17x4869])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0069 : Tree := (.leaf [o17x4869])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0070 : Tree := (.split [o17x4821, o17x4832, o17x4913,
    o17x5293, o17x5294, o17x5258, o17x4873, o17x5016,
   o17x5256] q17x8f1_part_0066 q17x8f1_part_0067 q17x8f1_part_0068 q17x8f1_part_0069)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0071 : Tree := (.leaf [o17x5246,
   o17x4786, o17x4909])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0072 : Tree := (.leaf [o17x5292])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0073 : Tree := (.leaf [o17x5292,o17x5297])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0074 : Tree := (.leaf [o17x5246,o17x4913,o17x5292])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0075 : Tree := (.split [o17x4821, o17x5295, o17x5293,
    o17x5258, o17x5296, o17x4873, o17x5256] q17x8f1_part_0071 q17x8f1_part_0072 q17x8f1_part_0073
    q17x8f1_part_0074)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0077 : Tree := (.leaf [o17x4821,o17x4869,o17x5194])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0078 : Tree := (.leaf [o17x4821,o17x5258])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0079 : Tree := (.leaf [o17x4869,o17x5194])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0080 : Tree := (.split
    [o17x5193,o17x5246,o17x4832,o17x4913,o17x5293,o17x4873,o17x5292,o17x5256] q17x8f1_part_0076
    q17x8f1_part_0077 q17x8f1_part_0078 q17x8f1_part_0079)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0081 : Tree := (.split [o17x4785, o17x4819, o17x5231,
    o17x4804, o17x4805, o17x5214, o17x5250,
   o17x5282, o17x5283, o17x5284, o17x4822, o17x5242, o17x5285, o17x4813, o17x5233, o17x4867,
   o17x4828, o17x5286, o17x5287, o17x5244, o17x5288, o17x4919, o17x5289, o17x5290, o17x5291,
   o17x5052] q17x8f1_part_0065 q17x8f1_part_0070 q17x8f1_part_0075 q17x8f1_part_0080)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0086 : Tree := (.split [o17x4819, o17x5295, o17x5306,
    o17x5258, o17x4814, o17x5233] q17x8f1_part_0082 q17x8f1_part_0083 q17x8f1_part_0084
    q17x8f1_part_0085)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0087 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0088 : Tree := (.leaf [o17x4748])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0089 : Tree := (.leaf [o17x5307])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0090 : Tree := (.leaf [o17x4748])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0091 : Tree := (.split
    [o17x4819,o17x5295,o17x5306,o17x4920,o17x5258,o17x5015] q17x8f1_part_0087 q17x8f1_part_0088
    q17x8f1_part_0089 q17x8f1_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0093 : Tree := (.leaf [o17x5307])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0094 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0096 : Tree := (.split
    [o17x4819,o17x5295,o17x5258,o17x4814,o17x5233,o17x4966] q17x8f1_part_0092 q17x8f1_part_0093
    q17x8f1_part_0094 q17x8f1_part_0095)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0098 : Tree := (.leaf [o17x5015])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0099 : Tree := (.leaf [o17x5015])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0101 : Tree := (.split
    [o17x4748,o17x4869,o17x5214,o17x5306,o17x4920] q17x8f1_part_0097 q17x8f1_part_0098
    q17x8f1_part_0099 q17x8f1_part_0100)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0102 : Tree := (.split [o17x4821, o17x4785, o17x4832,
    o17x5234, o17x5282, o17x4913, o17x5298, o17x4789,
   o17x5293, o17x4790, o17x5299, o17x5216, o17x4881, o17x5300, o17x5301, o17x5294, o17x4841,
   o17x4882, o17x4902, o17x4872, o17x5241, o17x5242, o17x4903, o17x5302, o17x4873, o17x5063,
   o17x5303, o17x5039, o17x5244, o17x4876, o17x5304, o17x5016, o17x5290, o17x5256, o17x5305]
    q17x8f1_part_0086 q17x8f1_part_0091 q17x8f1_part_0096 q17x8f1_part_0101)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0103 : Tree := (.leaf [o17x5296])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0104 : Tree := (.leaf [o17x5296])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0106 : Tree := (.leaf [o17x5296])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0107 : Tree := (.split [o17x4785, o17x5292] q17x8f1_part_0103
    q17x8f1_part_0104 q17x8f1_part_0105 q17x8f1_part_0106)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0108 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0109 : Tree := (.leaf [o17x4785,o17x4913])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0110 : Tree := (.leaf [o17x5311])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0111 : Tree := (.leaf [o17x4785,o17x4913])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0112 : Tree := (.split [o17x5296,o17x5251,o17x5292,o17x4876]
    q17x8f1_part_0108 q17x8f1_part_0109 q17x8f1_part_0110 q17x8f1_part_0111)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0114 : Tree := (.leaf [o17x5312])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0115 : Tree := (.leaf [o17x5312])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0116 : Tree := (.leaf [o17x5312])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0117 : Tree := (.split [o17x5311,o17x5292] q17x8f1_part_0113
    q17x8f1_part_0114 q17x8f1_part_0115 q17x8f1_part_0116)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0118 : Tree := (.leaf [o17x5016])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0119 : Tree := (.leaf [o17x5016])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0120 : Tree := (.leaf [o17x5292])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0121 : Tree := (.leaf [o17x5016])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0122 : Tree := (.split [o17x4785,o17x5296,o17x4876]
    q17x8f1_part_0118 q17x8f1_part_0119 q17x8f1_part_0120 q17x8f1_part_0121)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0123 : Tree := (.split [o17x4821, o17x4819, o17x5295,
    o17x5263, o17x4805, o17x5250, o17x5293, o17x5299,
   o17x4900, o17x5301, o17x4841, o17x4902, o17x4914, o17x4950, o17x5217, o17x5258, o17x4866,
   o17x4903, o17x4814, o17x4825, o17x5302, o17x5308, o17x5309, o17x4873, o17x4817, o17x5068,
   o17x4829, o17x5288, o17x5310, o17x5256] q17x8f1_part_0107 q17x8f1_part_0112 q17x8f1_part_0117
    q17x8f1_part_0122)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0124 : Tree := (.leaf [o17x4819, o17x5246])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0125 : Tree := (.leaf [o17x5304])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0126 : Tree := (.leaf [o17x5246,o17x4805])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0127 : Tree := (.leaf [o17x5246])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0128 : Tree := (.split [o17x5316, o17x4887, o17x5194,
    o17x5242, o17x4813, o17x4923, o17x5317,
   o17x5244] q17x8f1_part_0124 q17x8f1_part_0125 q17x8f1_part_0126 q17x8f1_part_0127)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0129 : Tree := (.leaf [o17x5293])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0131 : Tree := (.leaf [o17x5293])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0133 : Tree := (.split [o17x4748,o17x5316,o17x5305]
    q17x8f1_part_0129 q17x8f1_part_0130 q17x8f1_part_0131 q17x8f1_part_0132)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0134 : Tree := (.leaf [o17x5194])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0135 : Tree := (.leaf [o17x5194])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0136 : Tree := (.leaf [o17x5194])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0137 : Tree := (.leaf [o17x5194])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0138 : Tree := (.split [o17x4819, o17x4805, o17x5298,
    o17x5242, o17x4813, o17x5233, o17x5286, o17x5244] q17x8f1_part_0134 q17x8f1_part_0135
    q17x8f1_part_0136 q17x8f1_part_0137)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0139 : Tree := (.leaf [o17x5246,o17x4787,o17x5244])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0140 : Tree := (.leaf [o17x4748,o17x5318])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0141 : Tree := (.leaf [o17x4748,o17x5231])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0142 : Tree := (.leaf [o17x4748,o17x5231,o17x5246])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0143 : Tree := (.split
    [o17x5316,o17x5194,o17x4923,o17x5317,o17x5304] q17x8f1_part_0139 q17x8f1_part_0140
    q17x8f1_part_0141 q17x8f1_part_0142)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0144 : Tree := (.split [o17x4821, o17x4785, o17x4869,
    o17x5214, o17x5250, o17x4832, o17x5234, o17x5282,
   o17x4913, o17x4878, o17x5216, o17x4881, o17x5306, o17x5294, o17x4841, o17x4902, o17x5266,
   o17x5313, o17x5314, o17x4867, o17x4873, o17x5303, o17x5039, o17x5016, o17x5245, o17x5315,
   o17x5256] q17x8f1_part_0128 q17x8f1_part_0133 q17x8f1_part_0138 q17x8f1_part_0143)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0145 : Tree := (.split [o17x5264, o17x4845, o17x4846,
    o17x5249, o17x4847, o17x5238, o17x5268, o17x5269,
   o17x4848, o17x5270, o17x5240, o17x5271, o17x4823, o17x5272, o17x5273, o17x5235, o17x4849,
   o17x5009, o17x4850, o17x5253, o17x4851, o17x5274, o17x4853, o17x5275, o17x5276, o17x4918,
   o17x4854, o17x4855, o17x5277, o17x5278, o17x5279, o17x4857, o17x4858, o17x5280, o17x4860,
   o17x5281] q17x8f1_part_0081 q17x8f1_part_0102 q17x8f1_part_0123 q17x8f1_part_0144)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0146 : Tree := (.leaf [o17x4785, o17x5102, o17x4786])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0147 : Tree := (.leaf [o17x4785,o17x5102])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0148 : Tree := (.leaf [o17x5102,o17x4956])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0149 : Tree := (.leaf [o17x4786,o17x5234,o17x4813])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0150 : Tree := (.split [o17x4976, o17x4831, o17x5136,
    o17x4951, o17x5230, o17x4898] q17x8f1_part_0146 q17x8f1_part_0147 q17x8f1_part_0148
    q17x8f1_part_0149)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0151 : Tree := (.leaf [o17x4831])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0152 : Tree := (.leaf [o17x4848])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0153 : Tree := (.leaf [o17x4831])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0154 : Tree := (.leaf [o17x4831])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0155 : Tree := (.split [o17x5249, o17x5250, o17x4906,
    o17x4823, o17x4813, o17x5244, o17x5329, o17x5330] q17x8f1_part_0151 q17x8f1_part_0152
    q17x8f1_part_0153 q17x8f1_part_0154)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0156 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0157 : Tree := (.leaf [o17x4900])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0159 : Tree := (.leaf [o17x4900])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0160 : Tree := (.split [o17x5102,o17x4976,o17x5331]
    q17x8f1_part_0156 q17x8f1_part_0157 q17x8f1_part_0158 q17x8f1_part_0159)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0161 : Tree := (.leaf [o17x4786])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0162 : Tree := (.leaf [o17x4786,o17x5250])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0163 : Tree := (.leaf [o17x4951])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0164 : Tree := (.leaf [o17x5249,o17x4786])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0165 : Tree := (.split [o17x4976, o17x4831, o17x4823,
    o17x5273, o17x4813, o17x5244, o17x5230, o17x4898] q17x8f1_part_0161 q17x8f1_part_0162
    q17x8f1_part_0163 q17x8f1_part_0164)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0166 : Tree := (.split [o17x5264, o17x5231, o17x5254,
    o17x5213, o17x4804, o17x4805, o17x4787,
   o17x5232, o17x4788, o17x4705, o17x5215, o17x4810, o17x5325, o17x4843, o17x5262, o17x5217,
   o17x4892, o17x5326, o17x4893, o17x5327, o17x5328, o17x4873, o17x4796, o17x4799, o17x4975,
   o17x5218, o17x5256] q17x8f1_part_0150 q17x8f1_part_0155 q17x8f1_part_0160 q17x8f1_part_0165)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0167 : Tree := (.leaf [o17x5326])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0168 : Tree := (.leaf [o17x4825])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0169 : Tree := (.leaf [o17x5326])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0170 : Tree := (.leaf [o17x5326])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0171 : Tree := (.split [o17x5231, o17x5333, o17x5058]
    q17x8f1_part_0167 q17x8f1_part_0168 q17x8f1_part_0169 q17x8f1_part_0170)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0172 : Tree := (.leaf [o17x5058])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0173 : Tree := (.leaf [o17x5058])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0174 : Tree := (.leaf [o17x5058])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0176 : Tree := (.split [o17x4825,o17x5068] q17x8f1_part_0172
    q17x8f1_part_0173 q17x8f1_part_0174 q17x8f1_part_0175)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0177 : Tree := (.leaf [o17x5231,o17x5215])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0178 : Tree := (.leaf [o17x5068])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0179 : Tree := (.leaf [o17x5231,o17x5215])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0180 : Tree := (.leaf [o17x5231])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0181 : Tree := (.split [o17x5333,o17x4825,o17x5058,o17x4798]
    q17x8f1_part_0177 q17x8f1_part_0178 q17x8f1_part_0179 q17x8f1_part_0180)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0182 : Tree := (.leaf [o17x5297])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0184 : Tree := (.leaf [o17x5297])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0185 : Tree := (.leaf [o17x5297])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0186 : Tree := (.split [o17x5231,o17x4825] q17x8f1_part_0182
    q17x8f1_part_0183 q17x8f1_part_0184 q17x8f1_part_0185)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0187 : Tree := (.split [o17x5264, o17x4846, o17x5249,
    o17x4847, o17x4805, o17x5250, o17x4868, o17x4900,
   o17x4901, o17x4841, o17x4848, o17x4902, o17x5271, o17x5272, o17x5217, o17x4903, o17x4850,
   o17x5311, o17x5308, o17x5309, o17x4873, o17x4817, o17x4829, o17x5332, o17x5292, o17x4919,
   o17x5279, o17x5310, o17x5256] q17x8f1_part_0171 q17x8f1_part_0176 q17x8f1_part_0181
    q17x8f1_part_0186)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0189 : Tree := (.leaf [o17x5338])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0190 : Tree := (.leaf [o17x5338])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0192 : Tree := (.split [o17x5102, o17x5254, o17x4804,
    o17x4705, o17x5226] q17x8f1_part_0188 q17x8f1_part_0189 q17x8f1_part_0190 q17x8f1_part_0191)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0193 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0195 : Tree := (.leaf [o17x4721])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0196 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0197 : Tree := (.split
    [o17x4846,o17x5249,o17x4848,o17x5332,o17x5329,o17x5339] q17x8f1_part_0193 q17x8f1_part_0194
    q17x8f1_part_0195 q17x8f1_part_0196)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0198 : Tree := (.leaf [o17x5102])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0199 : Tree := (.leaf [o17x4721])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0200 : Tree := (.leaf [o17x5102])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0202 : Tree := (.split
    [o17x4846,o17x5249,o17x4705,o17x5226,o17x4848,o17x5338] q17x8f1_part_0198 q17x8f1_part_0199
    q17x8f1_part_0200 q17x8f1_part_0201)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0205 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0207 : Tree := (.split
    [o17x4846,o17x5249,o17x4705,o17x4848,o17x5328,o17x5329] q17x8f1_part_0203 q17x8f1_part_0204
    q17x8f1_part_0205 q17x8f1_part_0206)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0208 : Tree := (.split [o17x5264, o17x5231, o17x5213,
    o17x4787, o17x5232, o17x4788, o17x4896, o17x4868,
   o17x5215, o17x4810, o17x4906, o17x5268, o17x4900, o17x5269, o17x4901, o17x4902, o17x4823,
   o17x4907, o17x5334, o17x5217, o17x4892, o17x5335, o17x5333, o17x4951, o17x5326, o17x4813,
   o17x4893, o17x5327, o17x5331, o17x4873, o17x5336, o17x4919, o17x5310, o17x5256, o17x5337]
    q17x8f1_part_0192 q17x8f1_part_0197 q17x8f1_part_0202 q17x8f1_part_0207)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0209 : Tree := (.leaf [o17x5254, o17x4831])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0210 : Tree := (.leaf [o17x5264,o17x4848])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0211 : Tree := (.leaf [o17x5264,o17x5254,o17x4831])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0212 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0213 : Tree := (.split [o17x4686, o17x4786, o17x5213,
    o17x5215, o17x4900, o17x5326, o17x4873, o17x5256] q17x8f1_part_0209 q17x8f1_part_0210
    q17x8f1_part_0211 q17x8f1_part_0212)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0214 : Tree := (.leaf [o17x4786,
   o17x5215, o17x5326])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0215 : Tree := (.leaf [o17x5296,o17x4825])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0216 : Tree := (.leaf [o17x4825])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0217 : Tree := (.leaf [o17x5246,o17x4786,o17x5284])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0218 : Tree := (.split [o17x5264, o17x4846, o17x4900,
    o17x4848, o17x4873, o17x5297, o17x5256] q17x8f1_part_0214 q17x8f1_part_0215 q17x8f1_part_0216
    q17x8f1_part_0217)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0219 : Tree := (.leaf [o17x5254])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0220 : Tree := (.leaf [o17x5254])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0221 : Tree := (.leaf [o17x5254])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0222 : Tree := (.leaf [o17x5254])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0223 : Tree := (.split [o17x5264, o17x5213, o17x5215,
    o17x4900, o17x4848, o17x4892, o17x5326, o17x4873,
   o17x5256] q17x8f1_part_0219 q17x8f1_part_0220 q17x8f1_part_0221 q17x8f1_part_0222)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0224 : Tree := (.leaf [o17x4900, o17x4873,
   o17x5256])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0225 : Tree := (.leaf [o17x4900,o17x4873,o17x5256])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0226 : Tree := (.leaf [o17x4900,o17x4873,o17x5256])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0227 : Tree := (.leaf [o17x4900])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0228 : Tree := (.split [o17x5264, o17x5246, o17x4786,
    o17x5213, o17x4848, o17x4825] q17x8f1_part_0224 q17x8f1_part_0225 q17x8f1_part_0226
    q17x8f1_part_0227)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0229 : Tree := (.split [o17x4785, o17x5231, o17x5249,
    o17x4804, o17x4805, o17x5214, o17x5250, o17x4908,
   o17x4909, o17x4810, o17x5240, o17x4823, o17x4824, o17x4813, o17x4850, o17x5302, o17x5000,
   o17x4796, o17x5340, o17x5229, o17x5244, o17x5329, o17x5218, o17x5219, o17x5330, o17x5222]
    q17x8f1_part_0213 q17x8f1_part_0218 q17x8f1_part_0223 q17x8f1_part_0228)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0230 : Tree := (.split [o17x4821, o17x4819, o17x5295,
    o17x5248, o17x5263, o17x4789, o17x4790, o17x4791,
   o17x4887, o17x4822, o17x4888, o17x4914, o17x5242, o17x4950, o17x5258, o17x4844, o17x5243,
   o17x4866, o17x5259, o17x5252, o17x5319, o17x4826, o17x4852, o17x5320, o17x4840, o17x4827,
   o17x5321, o17x5288, o17x4967, o17x4979, o17x5322, o17x5323, o17x5260, o17x5324, o17x4889,
   o17x4890] q17x8f1_part_0166 q17x8f1_part_0187 q17x8f1_part_0208 q17x8f1_part_0229)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0231 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0232 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0233 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0235 : Tree := (.split [o17x4803, o17x5351, o17x4750,
    o17x5230] q17x8f1_part_0231 q17x8f1_part_0232 q17x8f1_part_0233 q17x8f1_part_0234)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0236 : Tree := (.leaf
    [o17x5264,o17x5351,o17x5250,o17x5282,o17x5052])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0237 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0238 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0239 : Tree := (.leaf [o17x4840])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0240 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0241 : Tree := (.split [o17x4803,o17x5352,o17x5242,o17x5230]
    q17x8f1_part_0237 q17x8f1_part_0238 q17x8f1_part_0239 q17x8f1_part_0240)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0242 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0243 : Tree := (.leaf [o17x5282])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0244 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0246 : Tree := (.split [o17x4803,o17x5351,o17x4750,o17x5230]
    q17x8f1_part_0242 q17x8f1_part_0243 q17x8f1_part_0244 q17x8f1_part_0245)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0247 : Tree := (.split [o17x5236, o17x4785, o17x5166,
    o17x4786,
   o17x4758, o17x4787, o17x5346, o17x5347, o17x4791, o17x5257, o17x5325, o17x5348, o17x4843,
   o17x5270, o17x5135, o17x5237, o17x4907, o17x4844, o17x5349, o17x4923, o17x5187, o17x5244,
   o17x5350, o17x4935, o17x5219] q17x8f1_part_0235 q17x8f1_part_0236 q17x8f1_part_0241
    q17x8f1_part_0246)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0248 : Tree := (.leaf [o17x5236, o17x4787, o17x5346,
    o17x5352, o17x4921,
   o17x5187, o17x5244, o17x5202, o17x4935, o17x5354])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0249 : Tree := (.leaf [o17x5236,o17x5351,o17x4921])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0250 : Tree := (.leaf [o17x5236,o17x4821])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0251 : Tree := (.leaf [o17x4821,o17x4787])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0252 : Tree := (.leaf [o17x5236,o17x5203,o17x5351])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0253 : Tree := (.split
    [o17x4847,o17x5346,o17x4902,o17x4873,o17x4854] q17x8f1_part_0249 q17x8f1_part_0250
    q17x8f1_part_0251 q17x8f1_part_0252)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0254 : Tree := (.leaf [o17x5244, o17x5280, o17x4935,
   o17x5354])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0255 : Tree := (.leaf [o17x4845,o17x4902])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0256 : Tree := (.leaf [o17x4845,o17x4902,o17x5244])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0257 : Tree := (.leaf
    [o17x5236,o17x4921,o17x4902,o17x5244,o17x5354])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0258 : Tree := (.split [o17x4847, o17x4787, o17x4813,
    o17x4873, o17x4854] q17x8f1_part_0254 q17x8f1_part_0255 q17x8f1_part_0256 q17x8f1_part_0257)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0259 : Tree := (.leaf [o17x5244])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0260 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0261 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0262 : Tree := (.leaf [o17x4935])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0263 : Tree := (.split
    [o17x5236,o17x5351,o17x5346,o17x4921,o17x4902,o17x5187,o17x5202] q17x8f1_part_0259
    q17x8f1_part_0260 q17x8f1_part_0261 q17x8f1_part_0262)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0264 : Tree := (.split [o17x5264, o17x4785, o17x5193,
    o17x5249, o17x4869, o17x5214, o17x5250, o17x5282,
   o17x5347, o17x4807, o17x4881, o17x4937, o17x5257, o17x4920, o17x4848, o17x4835, o17x5194,
   o17x5271, o17x4922, o17x4907, o17x5285, o17x5009, o17x4923, o17x5253, o17x5353, o17x5317,
   o17x4858, o17x5219, o17x4839] q17x8f1_part_0248 q17x8f1_part_0253 q17x8f1_part_0258
    q17x8f1_part_0263)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0265 : Tree := (.leaf [o17x4786,
   o17x4758, o17x5105, o17x4805, o17x5348, o17x5135, o17x4798, o17x5280])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0266 : Tree := (.leaf [o17x4845, o17x4786,
   o17x4805])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0267 : Tree := (.leaf [o17x4845,o17x4869,o17x4805,o17x4873])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0268 : Tree := (.leaf
    [o17x4845,o17x4786,o17x4805,o17x4873,o17x4854])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0269 : Tree := (.leaf [o17x4869,o17x4873,o17x5354])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0270 : Tree := (.split [o17x4819, o17x4881, o17x5194,
    o17x5319, o17x5253, o17x5280] q17x8f1_part_0266 q17x8f1_part_0267 q17x8f1_part_0268
    q17x8f1_part_0269)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0271 : Tree := (.leaf [o17x4967])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0272 : Tree := (.leaf [o17x4854])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0273 : Tree := (.leaf [o17x4967])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0274 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0275 : Tree := (.split
    [o17x4845,o17x4819,o17x4786,o17x4805,o17x5239,o17x4798,o17x5280] q17x8f1_part_0271
    q17x8f1_part_0272 q17x8f1_part_0273 q17x8f1_part_0274)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0276 : Tree := (.leaf
    [o17x5236,o17x4786,o17x4758,o17x5346,o17x5352,o17x4921,o17x5052])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0277 : Tree := (.split [o17x5264, o17x4785, o17x5193,
    o17x5249, o17x5214, o17x5250, o17x4787, o17x5282,
   o17x4791, o17x4835, o17x4822, o17x5271, o17x4922, o17x4823, o17x4907, o17x5242, o17x4813,
   o17x4923, o17x4796, o17x5244, o17x4857, o17x4934, o17x4935, o17x5219] q17x8f1_part_0265
    q17x8f1_part_0270 q17x8f1_part_0275 q17x8f1_part_0276)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0278 : Tree := (.leaf [o17x4803, o17x4929])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0279 : Tree := (.leaf [o17x4737,o17x4881,o17x4760])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0280 : Tree := (.leaf [o17x4803,o17x5135])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0281 : Tree := (.leaf [o17x4803,o17x4737,o17x4881])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0282 : Tree := (.split [o17x4758, o17x4787, o17x5271,
    o17x4844] q17x8f1_part_0278 q17x8f1_part_0279 q17x8f1_part_0280 q17x8f1_part_0281)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0283 : Tree := (.leaf
    [o17x4737,o17x4785,o17x4787,o17x4881,o17x5271,o17x4760,o17x4844])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0284 : Tree := (.leaf [o17x5264,o17x4785,o17x5271])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0285 : Tree := (.leaf [o17x5271,o17x5155])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0286 : Tree := (.leaf [o17x5271,o17x5155])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0287 : Tree := (.leaf [o17x5271,o17x5155])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0288 : Tree := (.leaf [o17x5155,o17x5329])
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0289 : Tree := (.split
    [o17x5355,o17x4737,o17x4785,o17x4881,o17x4760] q17x8f1_part_0285 q17x8f1_part_0286
    q17x8f1_part_0287 q17x8f1_part_0288)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0290 : Tree := (.split [o17x5236, o17x5166, o17x5351,
    o17x5214, o17x5250, o17x5346, o17x5282, o17x5347,
   o17x4937, o17x5257, o17x4920, o17x5348, o17x5195, o17x4750, o17x4939, o17x5237, o17x4726,
   o17x5285, o17x4923, o17x5187, o17x5244, o17x5202, o17x5278, o17x5350, o17x4935, o17x5052]
    q17x8f1_part_0282 q17x8f1_part_0283 q17x8f1_part_0284 q17x8f1_part_0289)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0291 : Tree := (.split [o17x5231, o17x5246, o17x4804,
    o17x4832, o17x5234, o17x4913, o17x4788, o17x5197,
   o17x5216, o17x5268, o17x5269, o17x4841, o17x5211, o17x5341, o17x5313, o17x5251, o17x5265,
   o17x4915, o17x4867, o17x5228, o17x4828, o17x4916, o17x4797, o17x5287, o17x5342, o17x5343,
   o17x5344, o17x5245, o17x5345, o17x5223] q17x8f1_part_0247 q17x8f1_part_0264 q17x8f1_part_0277
    q17x8f1_part_0290)
/-- Generated certificate helper. -/
noncomputable def q17x8f1_part_0292 : Tree := (.split [] q17x8f1_part_0060 q17x8f1_part_0145
    q17x8f1_part_0230 q17x8f1_part_0291)

/-- Generated certificate tree. -/
noncomputable def q17x8f1 : Tree := q17x8f1_part_0292
theorem okq17x8f1 : (covered 17 dirs17 (4, 0, 4) (-1, 0, 0) (0, 1, 1) q17x8f1 |||
  (sunMask% [
      "40440044z22/4z470/2z10/2z337/50000002z22/a80a000800004000000208z21/400000002z3",
      "03/1z267/1z179/1100101000000a8z10/82z91/202z231/1000004z215/4008z650/101100000",
      "088z18/8z233/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
