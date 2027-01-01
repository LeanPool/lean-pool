/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x4 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x4f3` for the tripleq29x4face3 case. -/
noncomputable def q29x4f3Part0000 : Tree := (.leaf [o29x5479, o29x5005, o29x5100])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0001 : Tree := (.leaf [o29x5479,o29x5295])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0002 : Tree := (.leaf [o29x5479,o29x5295])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0003 : Tree := (.leaf [o29x5479,o29x5005,o29x5464])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0004 : Tree := (.split [o29x5294, o29x4940, o29x5411,
    o29x5452,
    o29x5186, o29x5617, o29x4945, o29x5076, o29x4951, o29x5101, o29x5149, o29x5179, o29x5102,
    o29x4952, o29x5187, o29x5021, o29x4954, o29x5054, o29x5439, o29x5428, o29x5172, o29x5027,
    o29x5028, o29x5993, o29x5951, o29x5461, o29x5154, o29x5440, o29x5432, o29x5174, o29x5057,
    o29x5059, o29x5994, o29x5228, o29x5229, o29x5463, o29x5169, o29x5224, o29x5444, o29x5132,
    o29x5478] q29x4f3Part0000 q29x4f3Part0001 q29x4f3Part0002 q29x4f3Part0003)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0005 : Tree := (.leaf [o29x5153])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0006 : Tree := (.leaf [o29x5487,o29x5153])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0007 : Tree := (.leaf [o29x5487,o29x5153,o29x5995])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0008 : Tree := (.leaf [o29x5487])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0009 : Tree := (.split [o29x5464, o29x5034, o29x5059]
    q29x4f3Part0005 q29x4f3Part0006 q29x4f3Part0007 q29x4f3Part0008)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0010 : Tree := (.leaf [o29x5059])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0011 : Tree := (.leaf [o29x5059])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0012 : Tree := (.leaf [o29x5335])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0013 : Tree := (.leaf [o29x5335])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0014 : Tree := (.split [o29x5007, o29x5333, o29x5147,
    o29x5636, o29x5110, o29x4967, o29x5153, o29x5034,
   o29x5256, o29x5995] q29x4f3Part0010 q29x4f3Part0011 q29x4f3Part0012 q29x4f3Part0013)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0015 : Tree := (.leaf [o29x5059])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0016 : Tree := (.leaf [o29x5547])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0017 : Tree := (.leaf [o29x5547])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0018 : Tree := (.leaf [o29x5547])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0019 : Tree := (.split
    [o29x5464,o29x5333,o29x5335,o29x5034,o29x5995] q29x4f3Part0015 q29x4f3Part0016
    q29x4f3Part0017 q29x4f3Part0018)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0020 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0021 : Tree := (.leaf [o29x5335])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0022 : Tree := (.leaf [o29x5335])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0023 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0024 : Tree := (.split
    [o29x5464,o29x5487,o29x5993,o29x5729,o29x5059] q29x4f3Part0020 q29x4f3Part0021
    q29x4f3Part0022 q29x4f3Part0023)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0025 : Tree := (.split [o29x5294, o29x5295, o29x5296,
    o29x4940, o29x5186, o29x5101, o29x5149, o29x5618,
   o29x5439, o29x5440, o29x5248, o29x5057, o29x5994, o29x5228, o29x4974, o29x5167, o29x5459,
   o29x5168] q29x4f3Part0009 q29x4f3Part0014 q29x4f3Part0019 q29x4f3Part0024)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0026 : Tree := (.leaf [o29x4940, o29x5149, o29x5463,
    o29x5169])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0027 : Tree := (.leaf [o29x4940,o29x5149,o29x4974,o29x5168])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0028 : Tree := (.leaf [o29x4940,o29x5463])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0029 : Tree := (.leaf [o29x4940,o29x5168])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0030 : Tree := (.leaf [o29x5168])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0031 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0032 : Tree := (.split
    [o29x5759,o29x5634,o29x5998,o29x5999,o29x5328,o29x5169] q29x4f3Part0028 q29x4f3Part0029
    q29x4f3Part0030 q29x4f3Part0031)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0033 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0034 : Tree := (.split [o29x5294, o29x5295, o29x5632,
    o29x5296, o29x5297, o29x5487, o29x5186, o29x5101,
   o29x5636, o29x5652, o29x5028, o29x5558, o29x5993, o29x5729, o29x5323, o29x5335, o29x5996,
   o29x5994, o29x5997] q29x4f3Part0026 q29x4f3Part0027 q29x4f3Part0032 q29x4f3Part0033)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0035 : Tree := (.leaf [o29x5005])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0036 : Tree := (.leaf [o29x5628])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0037 : Tree := (.leaf [o29x5295])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0038 : Tree := (.leaf [o29x5295])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0039 : Tree := (.leaf [o29x5628])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0040 : Tree := (.split [o29x6000] q29x4f3Part0036
    q29x4f3Part0037 q29x4f3Part0038 q29x4f3Part0039)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0041 : Tree := (.leaf [o29x5628,o29x5549])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0042 : Tree := (.leaf [o29x5628,o29x6001])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0043 : Tree := (.split [o29x5479, o29x5632, o29x4940,
    o29x5686, o29x5316, o29x5329, o29x5606, o29x5487,
   o29x5629, o29x5690, o29x5288, o29x5172, o29x5323, o29x5994, o29x5478] q29x4f3Part0035
    q29x4f3Part0040 q29x4f3Part0041 q29x4f3Part0042)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0044 : Tree := (.split [o29x5235, o29x5302, o29x4943,
    o29x5445, o29x5136, o29x5161, o29x5170,
    o29x5688, o29x5616, o29x5276, o29x5974, o29x5148, o29x5975, o29x5976, o29x5977, o29x5978,
    o29x5242, o29x5026, o29x5979, o29x5980, o29x5728, o29x5475, o29x5981, o29x5982, o29x5246,
    o29x5089, o29x5289, o29x5454, o29x5455, o29x5480, o29x4968, o29x5338, o29x5441, o29x5983,
    o29x4972, o29x5984, o29x5457, o29x5985, o29x5986, o29x5042, o29x5373, o29x5230, o29x5987,
    o29x5125, o29x5988, o29x5989, o29x5990, o29x5991, o29x5458, o29x5627, o29x5274, o29x5668,
    o29x5477, o29x5221, o29x5719, o29x5992] q29x4f3Part0004 q29x4f3Part0025 q29x4f3Part0034
    q29x4f3Part0043)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0045 : Tree := (.leaf [o29x5334, o29x5077, o29x5175])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0046 : Tree := (.leaf [o29x5334,o29x5077,o29x5175])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0047 : Tree := (.leaf [o29x5632,o29x5334,o29x5077])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0048 : Tree := (.leaf [o29x5632,o29x5334,o29x5995])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0049 : Tree := (.split [o29x5235, o29x5236, o29x4943,
    o29x5445, o29x5011, o29x5147, o29x5101, o29x5320, o29x5238,
   o29x5149, o29x5110, o29x5453, o29x4967, o29x5335, o29x6006, o29x5174, o29x5441, o29x5248,
   o29x5182, o29x6007, o29x5462, o29x5168] q29x4f3Part0045 q29x4f3Part0046 q29x4f3Part0047
    q29x4f3Part0048)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0050 : Tree := (.leaf [o29x5236, o29x5011, o29x5310])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0051 : Tree := (.leaf [o29x5632,o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0052 : Tree := (.leaf [o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0053 : Tree := (.leaf [o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0056 : Tree := (.split [o29x5632] q29x4f3Part0052
    q29x4f3Part0053 q29x4f3Part0054 q29x4f3Part0055)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0057 : Tree := (.leaf [o29x5632,o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0058 : Tree := (.split [o29x5235, o29x5317, o29x5330,
    o29x5147, o29x5101, o29x5238, o29x5240, o29x5303,
   o29x5245, o29x5151, o29x5028, o29x4967, o29x5998, o29x5335, o29x5077, o29x5324, o29x6006,
   o29x5174, o29x5248, o29x5326, o29x5182, o29x5039, o29x4974, o29x5512, o29x5331, o29x5462,
   o29x5524, o29x5525, o29x5328] q29x4f3Part0050 q29x4f3Part0051 q29x4f3Part0056
    q29x4f3Part0057)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0059 : Tree := (.leaf [o29x5236, o29x5326])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0060 : Tree := (.leaf [o29x5178,o29x5245])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0061 : Tree := (.leaf [o29x5178,o29x5151])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0062 : Tree := (.leaf [o29x5579])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0063 : Tree := (.split [o29x5235, o29x5101] q29x4f3Part0059
    q29x4f3Part0060 q29x4f3Part0061 q29x4f3Part0062)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0064 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0065 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0067 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0068 : Tree := (.split [o29x5147, o29x5101, o29x5178,
    o29x5151, o29x6013, o29x5915, o29x5326, o29x6014] q29x4f3Part0064 q29x4f3Part0065
    q29x4f3Part0066 q29x4f3Part0067)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0069 : Tree := (.leaf [o29x6015,o29x5915,o29x5326,o29x5420])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0070 : Tree := (.leaf
    [o29x5147,o29x5404,o29x5915,o29x5326,o29x5420])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0071 : Tree := (.leaf [o29x5147,o29x5404,o29x5915,o29x6016])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0072 : Tree := (.leaf [o29x6015,o29x5404,o29x6016])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0073 : Tree := (.split [o29x5178,o29x5151,o29x6013,o29x6014]
    q29x4f3Part0069 q29x4f3Part0070 q29x4f3Part0071 q29x4f3Part0072)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0074 : Tree := (.leaf [o29x5101,o29x6013])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0075 : Tree := (.leaf [o29x5101,o29x5178,o29x5151,o29x6013])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0076 : Tree := (.leaf [o29x5178,o29x5151,o29x6013,o29x6016])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0078 : Tree := (.split [o29x6015,o29x6017,o29x5420]
    q29x4f3Part0074 q29x4f3Part0075 q29x4f3Part0076 q29x4f3Part0077)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0079 : Tree := (.split [o29x5632, o29x5317, o29x5445,
    o29x5330, o29x5647, o29x5634, o29x5238, o29x6008,
   o29x5638, o29x5375, o29x5998, o29x5332, o29x5077, o29x5324, o29x5564, o29x6009, o29x5182,
   o29x6010, o29x5641, o29x4974, o29x5328, o29x6011, o29x5709, o29x5128, o29x6012] q29x4f3Part0063
    q29x4f3Part0068 q29x4f3Part0073 q29x4f3Part0078)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0080 : Tree := (.leaf [o29x5235, o29x4943, o29x5089,
    o29x5375, o29x4974,
   o29x5579])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0081 : Tree := (.leaf [o29x4943])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0082 : Tree := (.leaf [o29x4943])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0084 : Tree := (.leaf [o29x4943])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0085 : Tree := (.split
    [o29x5235,o29x5089,o29x4967,o29x4974,o29x5579] q29x4f3Part0081 q29x4f3Part0082
    q29x4f3Part0083 q29x4f3Part0084)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0086 : Tree := (.leaf [o29x5235, o29x5579])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0087 : Tree := (.leaf [o29x5235,o29x5579])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0088 : Tree := (.leaf [o29x5641])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0089 : Tree := (.leaf [o29x5588,o29x5579])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0090 : Tree := (.split [o29x5330, o29x5238, o29x6008,
    o29x5089, o29x5375, o29x4974, o29x5128, o29x4996] q29x4f3Part0086 q29x4f3Part0087
    q29x4f3Part0088 q29x4f3Part0089)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0091 : Tree := (.leaf [o29x5235, o29x5993,
   o29x4974])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0092 : Tree := (.leaf [o29x5235,o29x5375,o29x4974])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0093 : Tree := (.leaf
    [o29x6020,o29x5375,o29x4974,o29x5128,o29x4996])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0094 : Tree := (.leaf [o29x5235,o29x5993])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0095 : Tree := (.split [o29x4943, o29x5136, o29x5330,
    o29x6008, o29x5089, o29x5775] q29x4f3Part0091 q29x4f3Part0092 q29x4f3Part0093
    q29x4f3Part0094)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0096 : Tree := (.split [o29x5632, o29x5445, o29x5161,
    o29x5412, o29x5101, o29x5634, o29x5028, o29x5110,
   o29x5729, o29x6018, o29x6017, o29x5638, o29x5998, o29x5335, o29x5480, o29x5182, o29x6019,
   o29x5457, o29x5328, o29x5709] q29x4f3Part0080 q29x4f3Part0085 q29x4f3Part0090
    q29x4f3Part0095)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0097 : Tree := (.split [o29x5294, o29x5295, o29x5296,
    o29x5297, o29x5237, o29x5284, o29x5333, o29x5298,
   o29x5170, o29x5186, o29x5747, o29x5547, o29x5636, o29x5652, o29x5322, o29x5980, o29x5558,
   o29x5299, o29x5429, o29x6002, o29x5415, o29x5289, o29x5323, o29x5325, o29x5996, o29x5999,
   o29x6003, o29x6004, o29x5400, o29x5258, o29x5458, o29x6005, o29x5166, o29x5169] q29x4f3Part0049
    q29x4f3Part0058 q29x4f3Part0079 q29x4f3Part0096)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0098 : Tree := (.leaf [o29x5101, o29x5993, o29x5775])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0099 : Tree := (.leaf [o29x5101,o29x5375,o29x6005])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0100 : Tree := (.leaf [o29x5993,o29x5560,o29x6005])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0101 : Tree := (.leaf [o29x5993,o29x5560,o29x5775])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0102 : Tree := (.split [o29x5295, o29x5136, o29x5170,
    o29x5588, o29x5089, o29x6020,
   o29x5289, o29x5258] q29x4f3Part0098 q29x4f3Part0099 q29x4f3Part0100 q29x4f3Part0101)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0103 : Tree := (.leaf [o29x5295, o29x5170, o29x5588,
   o29x5101, o29x5089, o29x6020, o29x5182, o29x5579])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0104 : Tree := (.leaf
    [o29x5295,o29x5170,o29x5238,o29x5182,o29x6016,o29x5420,o29x5641])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0105 : Tree := (.leaf
    [o29x5588,o29x5238,o29x6020,o29x6044,o29x5641])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0106 : Tree := (.leaf
    [o29x5295,o29x5588,o29x5619,o29x5089,o29x6020])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0107 : Tree := (.split [o29x6040, o29x6041, o29x5306,
    o29x6042, o29x5307, o29x5152, o29x5375, o29x5289,
   o29x5258, o29x6005, o29x5169, o29x5221, o29x6043] q29x4f3Part0103 q29x4f3Part0104
    q29x4f3Part0105 q29x4f3Part0106)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0108 : Tree := (.leaf [o29x5485, o29x6042, o29x5619,
    o29x5089, o29x5560, o29x6005])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0109 : Tree := (.leaf [o29x5601,o29x6042,o29x5641,o29x6005])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0110 : Tree := (.leaf
    [o29x5485,o29x6042,o29x5641,o29x6005,o29x5764])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0111 : Tree := (.leaf [o29x5485,o29x5619,o29x5560,o29x5764])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0112 : Tree := (.split [o29x5588, o29x6040, o29x6041,
    o29x5306, o29x5152, o29x6020, o29x6045, o29x5644,
   o29x5535, o29x5536] q29x4f3Part0108 q29x4f3Part0109 q29x4f3Part0110 q29x4f3Part0111)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0113 : Tree := (.leaf [o29x5686, o29x5136, o29x6041,
    o29x6042, o29x5775,
   o29x5289, o29x6046])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0114 : Tree := (.leaf
    [o29x5136,o29x6041,o29x6042,o29x5993,o29x5289,o29x5221])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0115 : Tree := (.leaf [o29x6041,o29x5563,o29x5764,o29x5535])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0116 : Tree := (.leaf
    [o29x5686,o29x5136,o29x5775,o29x5563,o29x6046,o29x5221])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0117 : Tree := (.split [o29x5485, o29x5588, o29x5447,
    o29x5306, o29x5619, o29x5692, o29x5089, o29x6020,
   o29x5560, o29x6045, o29x5536] q29x4f3Part0113 q29x4f3Part0114 q29x4f3Part0115
    q29x4f3Part0116)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0118 : Tree := (.split [o29x5632, o29x5297, o29x5237,
    o29x5298, o29x5161, o29x5617,
   o29x5688, o29x5976, o29x5636, o29x5343, o29x5226, o29x5243, o29x5652, o29x5557, o29x5728,
   o29x5558, o29x5246, o29x6018, o29x5638, o29x6035, o29x5418, o29x6036, o29x6037, o29x6038,
   o29x6039, o29x5720] q29x4f3Part0102 q29x4f3Part0107 q29x4f3Part0112 q29x4f3Part0117)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0119 : Tree := (.leaf [o29x5295, o29x5170])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0120 : Tree := (.leaf [o29x5295,o29x5151,o29x5391])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0121 : Tree := (.leaf [o29x5295,o29x5151,o29x5391])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0122 : Tree := (.leaf [o29x5161,o29x5617])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0123 : Tree := (.split [o29x5297, o29x5237, o29x5186,
    o29x6042, o29x5728, o29x5311, o29x5324,
   o29x5597, o29x6036, o29x5258, o29x5460, o29x6043, o29x5720] q29x4f3Part0119 q29x4f3Part0120
    q29x4f3Part0121 q29x4f3Part0122)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0124 : Tree := (.leaf [o29x6013,
   o29x5258])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0125 : Tree := (.leaf [o29x6013,o29x5258])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0126 : Tree := (.leaf [o29x5929,o29x6013,o29x6048])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0127 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0128 : Tree := (.split [o29x5295, o29x5186, o29x5151,
    o29x5311, o29x5404, o29x5324, o29x5391] q29x4f3Part0124 q29x4f3Part0125 q29x4f3Part0126
    q29x4f3Part0127)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0129 : Tree := (.leaf [o29x5151])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0130 : Tree := (.leaf [o29x5203,o29x5391,o29x6049])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0131 : Tree := (.leaf [o29x6049])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0133 : Tree := (.split
    [o29x5295,o29x5186,o29x5311,o29x5404,o29x5324,o29x6048] q29x4f3Part0129 q29x4f3Part0130
    q29x4f3Part0131 q29x4f3Part0132)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0134 : Tree := (.leaf [o29x5728, o29x6020, o29x5324])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0135 : Tree := (.leaf [o29x5295,o29x5324])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0136 : Tree := (.leaf [o29x5295,o29x5486,o29x5324,o29x6048])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0137 : Tree := (.leaf
    [o29x5485,o29x5486,o29x5588,o29x5324,o29x5764])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0138 : Tree := (.split [o29x5297, o29x5237, o29x5161,
    o29x5617, o29x5601, o29x6050, o29x6042, o29x5557,
   o29x5311, o29x5246, o29x5404, o29x5597, o29x5720] q29x4f3Part0134 q29x4f3Part0135
    q29x4f3Part0136 q29x4f3Part0137)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0139 : Tree := (.split [o29x5632, o29x5446, o29x5285,
    o29x6015, o29x5346, o29x5238, o29x5636, o29x6040,
   o29x6041, o29x5288, o29x5306, o29x5226, o29x5558, o29x5982, o29x5152, o29x6002, o29x5638,
   o29x5375, o29x6016, o29x5641, o29x5990, o29x6005, o29x6047, o29x5644, o29x6039, o29x5535,
   o29x5536] q29x4f3Part0123 q29x4f3Part0128 q29x4f3Part0133 q29x4f3Part0138)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0140 : Tree := (.leaf [o29x5588, o29x6041])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0141 : Tree := (.leaf [o29x5238,o29x5311,o29x5324,o29x6048])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0142 : Tree := (.leaf
    [o29x5482,o29x5238,o29x5311,o29x5500,o29x6048])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0143 : Tree := (.leaf [o29x5482,o29x5588,o29x5500])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0144 : Tree := (.split [o29x5486,
   o29x5237, o29x5976, o29x5226, o29x5246, o29x5990, o29x5764] q29x4f3Part0140 q29x4f3Part0141
    q29x4f3Part0142 q29x4f3Part0143)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0145 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0146 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0147 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0148 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0149 : Tree := (.split
    [o29x5295,o29x5446,o29x5238,o29x5311,o29x5324,o29x6048] q29x4f3Part0145 q29x4f3Part0146
    q29x4f3Part0147 q29x4f3Part0148)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0150 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0151 : Tree := (.leaf [o29x5688])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0152 : Tree := (.leaf [o29x5595])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0153 : Tree := (.leaf [o29x5595])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0154 : Tree := (.leaf [o29x5619])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0155 : Tree := (.split
    [o29x5482,o29x5483,o29x5486,o29x5606,o29x5500] q29x4f3Part0151 q29x4f3Part0152
    q29x4f3Part0153 q29x4f3Part0154)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0156 : Tree := (.split [o29x5632, o29x5485, o29x5617,
    o29x5346, o29x5601, o29x5636, o29x5549, o29x5288,
   o29x6050, o29x5306, o29x5496, o29x5557, o29x5982, o29x5498, o29x5638, o29x5404, o29x5597,
   o29x5641, o29x6051, o29x5706, o29x5528, o29x5529, o29x5644, o29x6052] q29x4f3Part0144
    q29x4f3Part0149 q29x4f3Part0150 q29x4f3Part0155)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0157 : Tree := (.leaf [o29x5447,
   o29x5089, o29x5775])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0158 : Tree := (.leaf [o29x6045,o29x6054])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0159 : Tree := (.leaf [o29x5486,o29x5500])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0160 : Tree := (.leaf [o29x5447,o29x6054])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0161 : Tree := (.split [o29x5632, o29x5686, o29x5563]
    q29x4f3Part0157 q29x4f3Part0158 q29x4f3Part0159 q29x4f3Part0160)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0162 : Tree := (.leaf [o29x5483,o29x5563])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0163 : Tree := (.leaf [o29x6041,o29x5597])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0164 : Tree := (.leaf [o29x5483,o29x5500,o29x5563,o29x5597])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0165 : Tree := (.leaf [o29x5483,o29x5500,o29x5563])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0166 : Tree := (.split [o29x5632,o29x6045,o29x5644]
    q29x4f3Part0162 q29x4f3Part0163 q29x4f3Part0164 q29x4f3Part0165)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0167 : Tree := (.leaf [o29x5632])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0168 : Tree := (.leaf [o29x5597])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0169 : Tree := (.leaf [o29x5597])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0171 : Tree := (.split [o29x5482, o29x5483, o29x5486,
    o29x5246, o29x5500, o29x5563, o29x5621, o29x5644,
   o29x5668] q29x4f3Part0167 q29x4f3Part0168 q29x4f3Part0169 q29x4f3Part0170)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0172 : Tree := (.leaf [o29x6054])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0174 : Tree := (.leaf [o29x5482])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0175 : Tree := (.leaf [o29x5482])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0176 : Tree := (.split
    [o29x5632,o29x5686,o29x5486,o29x5500,o29x5563] q29x4f3Part0172 q29x4f3Part0173
    q29x4f3Part0174 q29x4f3Part0175)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0177 : Tree := (.split [o29x5464, o29x5485, o29x5606,
    o29x5298, o29x5617, o29x5588, o29x5688, o29x5490,
   o29x5321, o29x5649, o29x5549, o29x6050, o29x5306, o29x5226, o29x5619, o29x5557, o29x5692,
   o29x6020, o29x6018, o29x5638, o29x5654, o29x6053, o29x5930, o29x5707, o29x5529, o29x5659,
   o29x5764, o29x5535, o29x5536] q29x4f3Part0161 q29x4f3Part0166 q29x4f3Part0171
    q29x4f3Part0176)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0178 : Tree := (.split [o29x5294, o29x5296, o29x5646,
    o29x5266, o29x5445, o29x5284, o29x5333, o29x5330,
   o29x5607, o29x5647, o29x5616, o29x5287, o29x5634, o29x5635, o29x5760, o29x5637, o29x5303,
   o29x5618, o29x5977, o29x6021, o29x6022, o29x5751, o29x6008, o29x6023, o29x5998, o29x5332,
   o29x5455, o29x6024, o29x5639, o29x5999, o29x5735, o29x6010, o29x5612, o29x5988, o29x6025,
   o29x5292, o29x5614, o29x5328, o29x6011, o29x6026, o29x5709, o29x5667, o29x5997, o29x6027,
   o29x5627, o29x6028, o29x6029, o29x6030, o29x5442, o29x5477, o29x6031, o29x6032, o29x6033,
   o29x6034, o29x5472] q29x4f3Part0118 q29x4f3Part0139 q29x4f3Part0156 q29x4f3Part0177)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0179 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0180 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0181 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0182 : Tree := (.leaf [o29x5005,o29x5298,o29x5869,o29x5689])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0183 : Tree := (.split [o29x5622, o29x5170, o29x5978]
    q29x4f3Part0179 q29x4f3Part0180 q29x4f3Part0181 q29x4f3Part0182)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0184 : Tree := (.leaf [o29x5191,o29x5170,o29x5477,o29x5221])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0186 : Tree := (.leaf [o29x5296])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0189 : Tree := (.split
    [o29x5294,o29x5622,o29x5297,o29x5447,o29x5978] q29x4f3Part0185 q29x4f3Part0186
    q29x4f3Part0187 q29x4f3Part0188)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0190 : Tree := (.leaf [o29x5005,o29x5755])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0191 : Tree := (.leaf [o29x5294,o29x5170,o29x5978])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0192 : Tree := (.leaf [o29x5294,o29x5297,o29x5978])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0193 : Tree := (.leaf [o29x5602,o29x5694,o29x5755])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0194 : Tree := (.split
    [o29x5622,o29x5298,o29x5869,o29x5689,o29x5692] q29x4f3Part0190 q29x4f3Part0191
    q29x4f3Part0192 q29x4f3Part0193)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0195 : Tree := (.split [o29x5479, o29x5686, o29x5316,
    o29x5302, o29x5809, o29x5628, o29x5487, o29x5161,
   o29x5412, o29x5589, o29x5974, o29x5690, o29x5637, o29x6066, o29x5242, o29x5243, o29x5164,
   o29x5952, o29x5246, o29x6023, o29x6067, o29x5228, o29x5800, o29x5224, o29x5478] q29x4f3Part0183
    q29x4f3Part0184 q29x4f3Part0189 q29x4f3Part0194)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0196 : Tree := (.leaf [o29x5479, o29x5295])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0197 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0198 : Tree := (.leaf [o29x5186,o29x5101,o29x6037])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0199 : Tree := (.leaf [o29x5686,o29x5186])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0200 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0201 : Tree := (.split
    [o29x5295,o29x5284,o29x5330,o29x5289,o29x5458,o29x5709] q29x4f3Part0197 q29x4f3Part0198
    q29x4f3Part0199 q29x4f3Part0200)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0202 : Tree := (.leaf [o29x6072, o29x5463, o29x5380])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0203 : Tree := (.leaf [o29x5266,o29x6041,o29x6073,o29x5289])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0204 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0205 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0206 : Tree := (.split [o29x5686, o29x5646, o29x5284,
    o29x5330, o29x5448, o29x5556, o29x5692, o29x5502,
   o29x6071, o29x5709, o29x5536, o29x5478] q29x4f3Part0202 q29x4f3Part0203 q29x4f3Part0204
    q29x4f3Part0205)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0207 : Tree := (.leaf
    [o29x5622,o29x5686,o29x6072,o29x5804,o29x5164,o29x5692,o29x5718])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0208 : Tree := (.split [o29x5294, o29x5296, o29x5136,
    o29x5297, o29x5487, o29x5298, o29x5161, o29x5412,
   o29x5759, o29x5607, o29x5447, o29x5547, o29x5450, o29x5634, o29x5690, o29x6066, o29x6068,
   o29x5242, o29x5243, o29x5870, o29x6069, o29x5557, o29x5728, o29x5558, o29x5993, o29x6008,
   o29x5246, o29x5089, o29x5335, o29x5639, o29x5999, o29x6035, o29x5228, o29x5627, o29x6070,
   o29x5221, o29x5965, o29x5719] q29x4f3Part0196 q29x4f3Part0201 q29x4f3Part0206
    q29x4f3Part0207)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0209 : Tree := (.leaf [o29x5080, o29x5622])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0210 : Tree := (.leaf [o29x5080,o29x5622])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0211 : Tree := (.leaf [o29x5080,o29x5500])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0212 : Tree := (.leaf [o29x5080,o29x5622])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0213 : Tree := (.split [o29x5294, o29x5296, o29x5686,
    o29x5628, o29x5600, o29x5297, o29x5333, o29x5298,
   o29x5759, o29x5330, o29x5607, o29x5647, o29x5688, o29x5547, o29x5634, o29x6074, o29x5490,
   o29x5321, o29x6075, o29x5690, o29x5637, o29x5226, o29x5556, o29x5557, o29x5558, o29x5692,
   o29x5560, o29x5561, o29x5653, o29x5502, o29x5332, o29x5999, o29x5707, o29x6054, o29x5679,
   o29x5627, o29x5718, o29x5665, o29x5478] q29x4f3Part0209 q29x4f3Part0210 q29x4f3Part0211
    q29x4f3Part0212)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0214 : Tree := (.leaf [o29x5243])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0215 : Tree := (.leaf [o29x5243])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0217 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0218 : Tree := (.split [o29x5242] q29x4f3Part0214
    q29x4f3Part0215 q29x4f3Part0216 q29x4f3Part0217)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0219 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0220 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0221 : Tree := (.leaf [o29x5330])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0223 : Tree := (.split [o29x5242,o29x5243] q29x4f3Part0219
    q29x4f3Part0220 q29x4f3Part0221 q29x4f3Part0222)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0224 : Tree := (.leaf [o29x5500,o29x5696])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0225 : Tree := (.leaf [o29x5500,o29x5696])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0226 : Tree := (.leaf [o29x5500,o29x5696])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0227 : Tree := (.leaf [o29x5500,o29x5696])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0228 : Tree := (.split [o29x5330,o29x5242] q29x4f3Part0224
    q29x4f3Part0225 q29x4f3Part0226 q29x4f3Part0227)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0229 : Tree := (.leaf [o29x5696])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0230 : Tree := (.leaf [o29x5696])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0231 : Tree := (.leaf [o29x5592,o29x5500,o29x5696])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0232 : Tree := (.leaf [o29x5592,o29x5696])
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0233 : Tree := (.split [o29x5730] q29x4f3Part0229
    q29x4f3Part0230 q29x4f3Part0231 q29x4f3Part0232)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0234 : Tree := (.split [o29x5294, o29x5080, o29x5622,
    o29x5686, o29x5628, o29x5623, o29x5412, o29x5759,
   o29x5690, o29x5602, o29x5694, o29x5224] q29x4f3Part0218 q29x4f3Part0223 q29x4f3Part0228
    q29x4f3Part0233)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0235 : Tree := (.split [o29x5632, o29x5329, o29x5485,
    o29x5606, o29x5629, o29x5617, o29x5588, o29x6055,
   o29x5285, o29x5616, o29x5648, o29x5287, o29x5492, o29x5760, o29x5549, o29x5652, o29x5619,
   o29x6056, o29x5299, o29x6057, o29x6020, o29x5559, o29x5775, o29x6058, o29x5638, o29x5323,
   o29x5698, o29x6059, o29x5509, o29x5666, o29x5762, o29x5229, o29x6060, o29x6061, o29x6062,
   o29x5327, o29x6063, o29x6064, o29x6065, o29x6046, o29x5631, o29x5997, o29x5763, o29x5716]
    q29x4f3Part0195 q29x4f3Part0208 q29x4f3Part0213 q29x4f3Part0234)
/-- Generated certificate helper. -/
noncomputable def q29x4f3Part0236 : Tree := (.split [] q29x4f3Part0044 q29x4f3Part0097
    q29x4f3Part0178 q29x4f3Part0235)

/-- Generated certificate tree. -/
noncomputable def q29x4f3 : Tree := q29x4f3Part0236
theorem okq29x4f3 : (covered 29 dirs29 (2, 1, 4) (0, -1, 0) (1, 0, 1) q29x4f3 |||
  (sunMask% [
      "10002000100cz29/4z37/2z22/410044001004z36/88z36/44004z18/c21000002z110/1z28/20",
      "380200e008z31/6009004004z24/1000028000000000102z18/400005z38/104008z12/8043000",
      "0101z36/100002z875/20001000c2z34/8408z202/1z3581/2z526/8z382/5z92/104z209/4800",
      "002z42/8z458/4z152/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
