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
noncomputable def q29x4f3_part_0000 : Tree := (.leaf [o29x5479, o29x5005, o29x5100])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0001 : Tree := (.leaf [o29x5479,o29x5295])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0002 : Tree := (.leaf [o29x5479,o29x5295])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0003 : Tree := (.leaf [o29x5479,o29x5005,o29x5464])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0004 : Tree := (.split [o29x5294, o29x4940, o29x5411,
    o29x5452,
    o29x5186, o29x5617, o29x4945, o29x5076, o29x4951, o29x5101, o29x5149, o29x5179, o29x5102,
    o29x4952, o29x5187, o29x5021, o29x4954, o29x5054, o29x5439, o29x5428, o29x5172, o29x5027,
    o29x5028, o29x5993, o29x5951, o29x5461, o29x5154, o29x5440, o29x5432, o29x5174, o29x5057,
    o29x5059, o29x5994, o29x5228, o29x5229, o29x5463, o29x5169, o29x5224, o29x5444, o29x5132,
    o29x5478] q29x4f3_part_0000 q29x4f3_part_0001 q29x4f3_part_0002 q29x4f3_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0005 : Tree := (.leaf [o29x5153])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0006 : Tree := (.leaf [o29x5487,o29x5153])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0007 : Tree := (.leaf [o29x5487,o29x5153,o29x5995])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0008 : Tree := (.leaf [o29x5487])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0009 : Tree := (.split [o29x5464, o29x5034, o29x5059]
    q29x4f3_part_0005 q29x4f3_part_0006 q29x4f3_part_0007 q29x4f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0010 : Tree := (.leaf [o29x5059])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0011 : Tree := (.leaf [o29x5059])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0012 : Tree := (.leaf [o29x5335])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0013 : Tree := (.leaf [o29x5335])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0014 : Tree := (.split [o29x5007, o29x5333, o29x5147,
    o29x5636, o29x5110, o29x4967, o29x5153, o29x5034,
   o29x5256, o29x5995] q29x4f3_part_0010 q29x4f3_part_0011 q29x4f3_part_0012 q29x4f3_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0015 : Tree := (.leaf [o29x5059])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0016 : Tree := (.leaf [o29x5547])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0017 : Tree := (.leaf [o29x5547])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0018 : Tree := (.leaf [o29x5547])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0019 : Tree := (.split
    [o29x5464,o29x5333,o29x5335,o29x5034,o29x5995] q29x4f3_part_0015 q29x4f3_part_0016
    q29x4f3_part_0017 q29x4f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0020 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0021 : Tree := (.leaf [o29x5335])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0022 : Tree := (.leaf [o29x5335])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0023 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0024 : Tree := (.split
    [o29x5464,o29x5487,o29x5993,o29x5729,o29x5059] q29x4f3_part_0020 q29x4f3_part_0021
    q29x4f3_part_0022 q29x4f3_part_0023)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0025 : Tree := (.split [o29x5294, o29x5295, o29x5296,
    o29x4940, o29x5186, o29x5101, o29x5149, o29x5618,
   o29x5439, o29x5440, o29x5248, o29x5057, o29x5994, o29x5228, o29x4974, o29x5167, o29x5459,
   o29x5168] q29x4f3_part_0009 q29x4f3_part_0014 q29x4f3_part_0019 q29x4f3_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0026 : Tree := (.leaf [o29x4940, o29x5149, o29x5463,
    o29x5169])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0027 : Tree := (.leaf [o29x4940,o29x5149,o29x4974,o29x5168])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0028 : Tree := (.leaf [o29x4940,o29x5463])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0029 : Tree := (.leaf [o29x4940,o29x5168])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0030 : Tree := (.leaf [o29x5168])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0031 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0032 : Tree := (.split
    [o29x5759,o29x5634,o29x5998,o29x5999,o29x5328,o29x5169] q29x4f3_part_0028 q29x4f3_part_0029
    q29x4f3_part_0030 q29x4f3_part_0031)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0033 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0034 : Tree := (.split [o29x5294, o29x5295, o29x5632,
    o29x5296, o29x5297, o29x5487, o29x5186, o29x5101,
   o29x5636, o29x5652, o29x5028, o29x5558, o29x5993, o29x5729, o29x5323, o29x5335, o29x5996,
   o29x5994, o29x5997] q29x4f3_part_0026 q29x4f3_part_0027 q29x4f3_part_0032 q29x4f3_part_0033)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0035 : Tree := (.leaf [o29x5005])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0036 : Tree := (.leaf [o29x5628])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0037 : Tree := (.leaf [o29x5295])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0038 : Tree := (.leaf [o29x5295])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0039 : Tree := (.leaf [o29x5628])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0040 : Tree := (.split [o29x6000] q29x4f3_part_0036
    q29x4f3_part_0037 q29x4f3_part_0038 q29x4f3_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0041 : Tree := (.leaf [o29x5628,o29x5549])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0042 : Tree := (.leaf [o29x5628,o29x6001])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0043 : Tree := (.split [o29x5479, o29x5632, o29x4940,
    o29x5686, o29x5316, o29x5329, o29x5606, o29x5487,
   o29x5629, o29x5690, o29x5288, o29x5172, o29x5323, o29x5994, o29x5478] q29x4f3_part_0035
    q29x4f3_part_0040 q29x4f3_part_0041 q29x4f3_part_0042)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0044 : Tree := (.split [o29x5235, o29x5302, o29x4943,
    o29x5445, o29x5136, o29x5161, o29x5170,
    o29x5688, o29x5616, o29x5276, o29x5974, o29x5148, o29x5975, o29x5976, o29x5977, o29x5978,
    o29x5242, o29x5026, o29x5979, o29x5980, o29x5728, o29x5475, o29x5981, o29x5982, o29x5246,
    o29x5089, o29x5289, o29x5454, o29x5455, o29x5480, o29x4968, o29x5338, o29x5441, o29x5983,
    o29x4972, o29x5984, o29x5457, o29x5985, o29x5986, o29x5042, o29x5373, o29x5230, o29x5987,
    o29x5125, o29x5988, o29x5989, o29x5990, o29x5991, o29x5458, o29x5627, o29x5274, o29x5668,
    o29x5477, o29x5221, o29x5719, o29x5992] q29x4f3_part_0004 q29x4f3_part_0025 q29x4f3_part_0034
    q29x4f3_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0045 : Tree := (.leaf [o29x5334, o29x5077, o29x5175])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0046 : Tree := (.leaf [o29x5334,o29x5077,o29x5175])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0047 : Tree := (.leaf [o29x5632,o29x5334,o29x5077])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0048 : Tree := (.leaf [o29x5632,o29x5334,o29x5995])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0049 : Tree := (.split [o29x5235, o29x5236, o29x4943,
    o29x5445, o29x5011, o29x5147, o29x5101, o29x5320, o29x5238,
   o29x5149, o29x5110, o29x5453, o29x4967, o29x5335, o29x6006, o29x5174, o29x5441, o29x5248,
   o29x5182, o29x6007, o29x5462, o29x5168] q29x4f3_part_0045 q29x4f3_part_0046 q29x4f3_part_0047
    q29x4f3_part_0048)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0050 : Tree := (.leaf [o29x5236, o29x5011, o29x5310])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0051 : Tree := (.leaf [o29x5632,o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0052 : Tree := (.leaf [o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0053 : Tree := (.leaf [o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0056 : Tree := (.split [o29x5632] q29x4f3_part_0052
    q29x4f3_part_0053 q29x4f3_part_0054 q29x4f3_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0057 : Tree := (.leaf [o29x5632,o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0058 : Tree := (.split [o29x5235, o29x5317, o29x5330,
    o29x5147, o29x5101, o29x5238, o29x5240, o29x5303,
   o29x5245, o29x5151, o29x5028, o29x4967, o29x5998, o29x5335, o29x5077, o29x5324, o29x6006,
   o29x5174, o29x5248, o29x5326, o29x5182, o29x5039, o29x4974, o29x5512, o29x5331, o29x5462,
   o29x5524, o29x5525, o29x5328] q29x4f3_part_0050 q29x4f3_part_0051 q29x4f3_part_0056
    q29x4f3_part_0057)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0059 : Tree := (.leaf [o29x5236, o29x5326])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0060 : Tree := (.leaf [o29x5178,o29x5245])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0061 : Tree := (.leaf [o29x5178,o29x5151])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0062 : Tree := (.leaf [o29x5579])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0063 : Tree := (.split [o29x5235, o29x5101] q29x4f3_part_0059
    q29x4f3_part_0060 q29x4f3_part_0061 q29x4f3_part_0062)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0064 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0065 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0067 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0068 : Tree := (.split [o29x5147, o29x5101, o29x5178,
    o29x5151, o29x6013, o29x5915, o29x5326, o29x6014] q29x4f3_part_0064 q29x4f3_part_0065
    q29x4f3_part_0066 q29x4f3_part_0067)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0069 : Tree := (.leaf [o29x6015,o29x5915,o29x5326,o29x5420])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0070 : Tree := (.leaf
    [o29x5147,o29x5404,o29x5915,o29x5326,o29x5420])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0071 : Tree := (.leaf [o29x5147,o29x5404,o29x5915,o29x6016])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0072 : Tree := (.leaf [o29x6015,o29x5404,o29x6016])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0073 : Tree := (.split [o29x5178,o29x5151,o29x6013,o29x6014]
    q29x4f3_part_0069 q29x4f3_part_0070 q29x4f3_part_0071 q29x4f3_part_0072)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0074 : Tree := (.leaf [o29x5101,o29x6013])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0075 : Tree := (.leaf [o29x5101,o29x5178,o29x5151,o29x6013])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0076 : Tree := (.leaf [o29x5178,o29x5151,o29x6013,o29x6016])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0078 : Tree := (.split [o29x6015,o29x6017,o29x5420]
    q29x4f3_part_0074 q29x4f3_part_0075 q29x4f3_part_0076 q29x4f3_part_0077)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0079 : Tree := (.split [o29x5632, o29x5317, o29x5445,
    o29x5330, o29x5647, o29x5634, o29x5238, o29x6008,
   o29x5638, o29x5375, o29x5998, o29x5332, o29x5077, o29x5324, o29x5564, o29x6009, o29x5182,
   o29x6010, o29x5641, o29x4974, o29x5328, o29x6011, o29x5709, o29x5128, o29x6012] q29x4f3_part_0063
    q29x4f3_part_0068 q29x4f3_part_0073 q29x4f3_part_0078)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0080 : Tree := (.leaf [o29x5235, o29x4943, o29x5089,
    o29x5375, o29x4974,
   o29x5579])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0081 : Tree := (.leaf [o29x4943])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0082 : Tree := (.leaf [o29x4943])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0084 : Tree := (.leaf [o29x4943])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0085 : Tree := (.split
    [o29x5235,o29x5089,o29x4967,o29x4974,o29x5579] q29x4f3_part_0081 q29x4f3_part_0082
    q29x4f3_part_0083 q29x4f3_part_0084)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0086 : Tree := (.leaf [o29x5235, o29x5579])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0087 : Tree := (.leaf [o29x5235,o29x5579])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0088 : Tree := (.leaf [o29x5641])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0089 : Tree := (.leaf [o29x5588,o29x5579])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0090 : Tree := (.split [o29x5330, o29x5238, o29x6008,
    o29x5089, o29x5375, o29x4974, o29x5128, o29x4996] q29x4f3_part_0086 q29x4f3_part_0087
    q29x4f3_part_0088 q29x4f3_part_0089)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0091 : Tree := (.leaf [o29x5235, o29x5993,
   o29x4974])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0092 : Tree := (.leaf [o29x5235,o29x5375,o29x4974])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0093 : Tree := (.leaf
    [o29x6020,o29x5375,o29x4974,o29x5128,o29x4996])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0094 : Tree := (.leaf [o29x5235,o29x5993])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0095 : Tree := (.split [o29x4943, o29x5136, o29x5330,
    o29x6008, o29x5089, o29x5775] q29x4f3_part_0091 q29x4f3_part_0092 q29x4f3_part_0093
    q29x4f3_part_0094)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0096 : Tree := (.split [o29x5632, o29x5445, o29x5161,
    o29x5412, o29x5101, o29x5634, o29x5028, o29x5110,
   o29x5729, o29x6018, o29x6017, o29x5638, o29x5998, o29x5335, o29x5480, o29x5182, o29x6019,
   o29x5457, o29x5328, o29x5709] q29x4f3_part_0080 q29x4f3_part_0085 q29x4f3_part_0090
    q29x4f3_part_0095)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0097 : Tree := (.split [o29x5294, o29x5295, o29x5296,
    o29x5297, o29x5237, o29x5284, o29x5333, o29x5298,
   o29x5170, o29x5186, o29x5747, o29x5547, o29x5636, o29x5652, o29x5322, o29x5980, o29x5558,
   o29x5299, o29x5429, o29x6002, o29x5415, o29x5289, o29x5323, o29x5325, o29x5996, o29x5999,
   o29x6003, o29x6004, o29x5400, o29x5258, o29x5458, o29x6005, o29x5166, o29x5169] q29x4f3_part_0049
    q29x4f3_part_0058 q29x4f3_part_0079 q29x4f3_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0098 : Tree := (.leaf [o29x5101, o29x5993, o29x5775])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0099 : Tree := (.leaf [o29x5101,o29x5375,o29x6005])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0100 : Tree := (.leaf [o29x5993,o29x5560,o29x6005])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0101 : Tree := (.leaf [o29x5993,o29x5560,o29x5775])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0102 : Tree := (.split [o29x5295, o29x5136, o29x5170,
    o29x5588, o29x5089, o29x6020,
   o29x5289, o29x5258] q29x4f3_part_0098 q29x4f3_part_0099 q29x4f3_part_0100 q29x4f3_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0103 : Tree := (.leaf [o29x5295, o29x5170, o29x5588,
   o29x5101, o29x5089, o29x6020, o29x5182, o29x5579])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0104 : Tree := (.leaf
    [o29x5295,o29x5170,o29x5238,o29x5182,o29x6016,o29x5420,o29x5641])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0105 : Tree := (.leaf
    [o29x5588,o29x5238,o29x6020,o29x6044,o29x5641])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0106 : Tree := (.leaf
    [o29x5295,o29x5588,o29x5619,o29x5089,o29x6020])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0107 : Tree := (.split [o29x6040, o29x6041, o29x5306,
    o29x6042, o29x5307, o29x5152, o29x5375, o29x5289,
   o29x5258, o29x6005, o29x5169, o29x5221, o29x6043] q29x4f3_part_0103 q29x4f3_part_0104
    q29x4f3_part_0105 q29x4f3_part_0106)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0108 : Tree := (.leaf [o29x5485, o29x6042, o29x5619,
    o29x5089, o29x5560, o29x6005])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0109 : Tree := (.leaf [o29x5601,o29x6042,o29x5641,o29x6005])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0110 : Tree := (.leaf
    [o29x5485,o29x6042,o29x5641,o29x6005,o29x5764])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0111 : Tree := (.leaf [o29x5485,o29x5619,o29x5560,o29x5764])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0112 : Tree := (.split [o29x5588, o29x6040, o29x6041,
    o29x5306, o29x5152, o29x6020, o29x6045, o29x5644,
   o29x5535, o29x5536] q29x4f3_part_0108 q29x4f3_part_0109 q29x4f3_part_0110 q29x4f3_part_0111)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0113 : Tree := (.leaf [o29x5686, o29x5136, o29x6041,
    o29x6042, o29x5775,
   o29x5289, o29x6046])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0114 : Tree := (.leaf
    [o29x5136,o29x6041,o29x6042,o29x5993,o29x5289,o29x5221])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0115 : Tree := (.leaf [o29x6041,o29x5563,o29x5764,o29x5535])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0116 : Tree := (.leaf
    [o29x5686,o29x5136,o29x5775,o29x5563,o29x6046,o29x5221])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0117 : Tree := (.split [o29x5485, o29x5588, o29x5447,
    o29x5306, o29x5619, o29x5692, o29x5089, o29x6020,
   o29x5560, o29x6045, o29x5536] q29x4f3_part_0113 q29x4f3_part_0114 q29x4f3_part_0115
    q29x4f3_part_0116)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0118 : Tree := (.split [o29x5632, o29x5297, o29x5237,
    o29x5298, o29x5161, o29x5617,
   o29x5688, o29x5976, o29x5636, o29x5343, o29x5226, o29x5243, o29x5652, o29x5557, o29x5728,
   o29x5558, o29x5246, o29x6018, o29x5638, o29x6035, o29x5418, o29x6036, o29x6037, o29x6038,
   o29x6039, o29x5720] q29x4f3_part_0102 q29x4f3_part_0107 q29x4f3_part_0112 q29x4f3_part_0117)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0119 : Tree := (.leaf [o29x5295, o29x5170])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0120 : Tree := (.leaf [o29x5295,o29x5151,o29x5391])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0121 : Tree := (.leaf [o29x5295,o29x5151,o29x5391])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0122 : Tree := (.leaf [o29x5161,o29x5617])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0123 : Tree := (.split [o29x5297, o29x5237, o29x5186,
    o29x6042, o29x5728, o29x5311, o29x5324,
   o29x5597, o29x6036, o29x5258, o29x5460, o29x6043, o29x5720] q29x4f3_part_0119 q29x4f3_part_0120
    q29x4f3_part_0121 q29x4f3_part_0122)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0124 : Tree := (.leaf [o29x6013,
   o29x5258])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0125 : Tree := (.leaf [o29x6013,o29x5258])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0126 : Tree := (.leaf [o29x5929,o29x6013,o29x6048])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0127 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0128 : Tree := (.split [o29x5295, o29x5186, o29x5151,
    o29x5311, o29x5404, o29x5324, o29x5391] q29x4f3_part_0124 q29x4f3_part_0125 q29x4f3_part_0126
    q29x4f3_part_0127)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0129 : Tree := (.leaf [o29x5151])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0130 : Tree := (.leaf [o29x5203,o29x5391,o29x6049])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0131 : Tree := (.leaf [o29x6049])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0133 : Tree := (.split
    [o29x5295,o29x5186,o29x5311,o29x5404,o29x5324,o29x6048] q29x4f3_part_0129 q29x4f3_part_0130
    q29x4f3_part_0131 q29x4f3_part_0132)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0134 : Tree := (.leaf [o29x5728, o29x6020, o29x5324])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0135 : Tree := (.leaf [o29x5295,o29x5324])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0136 : Tree := (.leaf [o29x5295,o29x5486,o29x5324,o29x6048])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0137 : Tree := (.leaf
    [o29x5485,o29x5486,o29x5588,o29x5324,o29x5764])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0138 : Tree := (.split [o29x5297, o29x5237, o29x5161,
    o29x5617, o29x5601, o29x6050, o29x6042, o29x5557,
   o29x5311, o29x5246, o29x5404, o29x5597, o29x5720] q29x4f3_part_0134 q29x4f3_part_0135
    q29x4f3_part_0136 q29x4f3_part_0137)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0139 : Tree := (.split [o29x5632, o29x5446, o29x5285,
    o29x6015, o29x5346, o29x5238, o29x5636, o29x6040,
   o29x6041, o29x5288, o29x5306, o29x5226, o29x5558, o29x5982, o29x5152, o29x6002, o29x5638,
   o29x5375, o29x6016, o29x5641, o29x5990, o29x6005, o29x6047, o29x5644, o29x6039, o29x5535,
   o29x5536] q29x4f3_part_0123 q29x4f3_part_0128 q29x4f3_part_0133 q29x4f3_part_0138)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0140 : Tree := (.leaf [o29x5588, o29x6041])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0141 : Tree := (.leaf [o29x5238,o29x5311,o29x5324,o29x6048])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0142 : Tree := (.leaf
    [o29x5482,o29x5238,o29x5311,o29x5500,o29x6048])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0143 : Tree := (.leaf [o29x5482,o29x5588,o29x5500])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0144 : Tree := (.split [o29x5486,
   o29x5237, o29x5976, o29x5226, o29x5246, o29x5990, o29x5764] q29x4f3_part_0140 q29x4f3_part_0141
    q29x4f3_part_0142 q29x4f3_part_0143)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0145 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0146 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0147 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0148 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0149 : Tree := (.split
    [o29x5295,o29x5446,o29x5238,o29x5311,o29x5324,o29x6048] q29x4f3_part_0145 q29x4f3_part_0146
    q29x4f3_part_0147 q29x4f3_part_0148)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0150 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0151 : Tree := (.leaf [o29x5688])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0152 : Tree := (.leaf [o29x5595])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0153 : Tree := (.leaf [o29x5595])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0154 : Tree := (.leaf [o29x5619])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0155 : Tree := (.split
    [o29x5482,o29x5483,o29x5486,o29x5606,o29x5500] q29x4f3_part_0151 q29x4f3_part_0152
    q29x4f3_part_0153 q29x4f3_part_0154)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0156 : Tree := (.split [o29x5632, o29x5485, o29x5617,
    o29x5346, o29x5601, o29x5636, o29x5549, o29x5288,
   o29x6050, o29x5306, o29x5496, o29x5557, o29x5982, o29x5498, o29x5638, o29x5404, o29x5597,
   o29x5641, o29x6051, o29x5706, o29x5528, o29x5529, o29x5644, o29x6052] q29x4f3_part_0144
    q29x4f3_part_0149 q29x4f3_part_0150 q29x4f3_part_0155)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0157 : Tree := (.leaf [o29x5447,
   o29x5089, o29x5775])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0158 : Tree := (.leaf [o29x6045,o29x6054])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0159 : Tree := (.leaf [o29x5486,o29x5500])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0160 : Tree := (.leaf [o29x5447,o29x6054])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0161 : Tree := (.split [o29x5632, o29x5686, o29x5563]
    q29x4f3_part_0157 q29x4f3_part_0158 q29x4f3_part_0159 q29x4f3_part_0160)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0162 : Tree := (.leaf [o29x5483,o29x5563])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0163 : Tree := (.leaf [o29x6041,o29x5597])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0164 : Tree := (.leaf [o29x5483,o29x5500,o29x5563,o29x5597])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0165 : Tree := (.leaf [o29x5483,o29x5500,o29x5563])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0166 : Tree := (.split [o29x5632,o29x6045,o29x5644]
    q29x4f3_part_0162 q29x4f3_part_0163 q29x4f3_part_0164 q29x4f3_part_0165)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0167 : Tree := (.leaf [o29x5632])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0168 : Tree := (.leaf [o29x5597])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0169 : Tree := (.leaf [o29x5597])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0171 : Tree := (.split [o29x5482, o29x5483, o29x5486,
    o29x5246, o29x5500, o29x5563, o29x5621, o29x5644,
   o29x5668] q29x4f3_part_0167 q29x4f3_part_0168 q29x4f3_part_0169 q29x4f3_part_0170)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0172 : Tree := (.leaf [o29x6054])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0174 : Tree := (.leaf [o29x5482])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0175 : Tree := (.leaf [o29x5482])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0176 : Tree := (.split
    [o29x5632,o29x5686,o29x5486,o29x5500,o29x5563] q29x4f3_part_0172 q29x4f3_part_0173
    q29x4f3_part_0174 q29x4f3_part_0175)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0177 : Tree := (.split [o29x5464, o29x5485, o29x5606,
    o29x5298, o29x5617, o29x5588, o29x5688, o29x5490,
   o29x5321, o29x5649, o29x5549, o29x6050, o29x5306, o29x5226, o29x5619, o29x5557, o29x5692,
   o29x6020, o29x6018, o29x5638, o29x5654, o29x6053, o29x5930, o29x5707, o29x5529, o29x5659,
   o29x5764, o29x5535, o29x5536] q29x4f3_part_0161 q29x4f3_part_0166 q29x4f3_part_0171
    q29x4f3_part_0176)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0178 : Tree := (.split [o29x5294, o29x5296, o29x5646,
    o29x5266, o29x5445, o29x5284, o29x5333, o29x5330,
   o29x5607, o29x5647, o29x5616, o29x5287, o29x5634, o29x5635, o29x5760, o29x5637, o29x5303,
   o29x5618, o29x5977, o29x6021, o29x6022, o29x5751, o29x6008, o29x6023, o29x5998, o29x5332,
   o29x5455, o29x6024, o29x5639, o29x5999, o29x5735, o29x6010, o29x5612, o29x5988, o29x6025,
   o29x5292, o29x5614, o29x5328, o29x6011, o29x6026, o29x5709, o29x5667, o29x5997, o29x6027,
   o29x5627, o29x6028, o29x6029, o29x6030, o29x5442, o29x5477, o29x6031, o29x6032, o29x6033,
   o29x6034, o29x5472] q29x4f3_part_0118 q29x4f3_part_0139 q29x4f3_part_0156 q29x4f3_part_0177)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0179 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0180 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0181 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0182 : Tree := (.leaf [o29x5005,o29x5298,o29x5869,o29x5689])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0183 : Tree := (.split [o29x5622, o29x5170, o29x5978]
    q29x4f3_part_0179 q29x4f3_part_0180 q29x4f3_part_0181 q29x4f3_part_0182)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0184 : Tree := (.leaf [o29x5191,o29x5170,o29x5477,o29x5221])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0186 : Tree := (.leaf [o29x5296])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0189 : Tree := (.split
    [o29x5294,o29x5622,o29x5297,o29x5447,o29x5978] q29x4f3_part_0185 q29x4f3_part_0186
    q29x4f3_part_0187 q29x4f3_part_0188)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0190 : Tree := (.leaf [o29x5005,o29x5755])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0191 : Tree := (.leaf [o29x5294,o29x5170,o29x5978])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0192 : Tree := (.leaf [o29x5294,o29x5297,o29x5978])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0193 : Tree := (.leaf [o29x5602,o29x5694,o29x5755])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0194 : Tree := (.split
    [o29x5622,o29x5298,o29x5869,o29x5689,o29x5692] q29x4f3_part_0190 q29x4f3_part_0191
    q29x4f3_part_0192 q29x4f3_part_0193)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0195 : Tree := (.split [o29x5479, o29x5686, o29x5316,
    o29x5302, o29x5809, o29x5628, o29x5487, o29x5161,
   o29x5412, o29x5589, o29x5974, o29x5690, o29x5637, o29x6066, o29x5242, o29x5243, o29x5164,
   o29x5952, o29x5246, o29x6023, o29x6067, o29x5228, o29x5800, o29x5224, o29x5478] q29x4f3_part_0183
    q29x4f3_part_0184 q29x4f3_part_0189 q29x4f3_part_0194)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0196 : Tree := (.leaf [o29x5479, o29x5295])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0197 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0198 : Tree := (.leaf [o29x5186,o29x5101,o29x6037])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0199 : Tree := (.leaf [o29x5686,o29x5186])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0200 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0201 : Tree := (.split
    [o29x5295,o29x5284,o29x5330,o29x5289,o29x5458,o29x5709] q29x4f3_part_0197 q29x4f3_part_0198
    q29x4f3_part_0199 q29x4f3_part_0200)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0202 : Tree := (.leaf [o29x6072, o29x5463, o29x5380])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0203 : Tree := (.leaf [o29x5266,o29x6041,o29x6073,o29x5289])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0204 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0205 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0206 : Tree := (.split [o29x5686, o29x5646, o29x5284,
    o29x5330, o29x5448, o29x5556, o29x5692, o29x5502,
   o29x6071, o29x5709, o29x5536, o29x5478] q29x4f3_part_0202 q29x4f3_part_0203 q29x4f3_part_0204
    q29x4f3_part_0205)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0207 : Tree := (.leaf
    [o29x5622,o29x5686,o29x6072,o29x5804,o29x5164,o29x5692,o29x5718])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0208 : Tree := (.split [o29x5294, o29x5296, o29x5136,
    o29x5297, o29x5487, o29x5298, o29x5161, o29x5412,
   o29x5759, o29x5607, o29x5447, o29x5547, o29x5450, o29x5634, o29x5690, o29x6066, o29x6068,
   o29x5242, o29x5243, o29x5870, o29x6069, o29x5557, o29x5728, o29x5558, o29x5993, o29x6008,
   o29x5246, o29x5089, o29x5335, o29x5639, o29x5999, o29x6035, o29x5228, o29x5627, o29x6070,
   o29x5221, o29x5965, o29x5719] q29x4f3_part_0196 q29x4f3_part_0201 q29x4f3_part_0206
    q29x4f3_part_0207)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0209 : Tree := (.leaf [o29x5080, o29x5622])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0210 : Tree := (.leaf [o29x5080,o29x5622])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0211 : Tree := (.leaf [o29x5080,o29x5500])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0212 : Tree := (.leaf [o29x5080,o29x5622])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0213 : Tree := (.split [o29x5294, o29x5296, o29x5686,
    o29x5628, o29x5600, o29x5297, o29x5333, o29x5298,
   o29x5759, o29x5330, o29x5607, o29x5647, o29x5688, o29x5547, o29x5634, o29x6074, o29x5490,
   o29x5321, o29x6075, o29x5690, o29x5637, o29x5226, o29x5556, o29x5557, o29x5558, o29x5692,
   o29x5560, o29x5561, o29x5653, o29x5502, o29x5332, o29x5999, o29x5707, o29x6054, o29x5679,
   o29x5627, o29x5718, o29x5665, o29x5478] q29x4f3_part_0209 q29x4f3_part_0210 q29x4f3_part_0211
    q29x4f3_part_0212)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0214 : Tree := (.leaf [o29x5243])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0215 : Tree := (.leaf [o29x5243])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0217 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0218 : Tree := (.split [o29x5242] q29x4f3_part_0214
    q29x4f3_part_0215 q29x4f3_part_0216 q29x4f3_part_0217)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0219 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0220 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0221 : Tree := (.leaf [o29x5330])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0223 : Tree := (.split [o29x5242,o29x5243] q29x4f3_part_0219
    q29x4f3_part_0220 q29x4f3_part_0221 q29x4f3_part_0222)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0224 : Tree := (.leaf [o29x5500,o29x5696])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0225 : Tree := (.leaf [o29x5500,o29x5696])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0226 : Tree := (.leaf [o29x5500,o29x5696])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0227 : Tree := (.leaf [o29x5500,o29x5696])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0228 : Tree := (.split [o29x5330,o29x5242] q29x4f3_part_0224
    q29x4f3_part_0225 q29x4f3_part_0226 q29x4f3_part_0227)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0229 : Tree := (.leaf [o29x5696])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0230 : Tree := (.leaf [o29x5696])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0231 : Tree := (.leaf [o29x5592,o29x5500,o29x5696])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0232 : Tree := (.leaf [o29x5592,o29x5696])
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0233 : Tree := (.split [o29x5730] q29x4f3_part_0229
    q29x4f3_part_0230 q29x4f3_part_0231 q29x4f3_part_0232)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0234 : Tree := (.split [o29x5294, o29x5080, o29x5622,
    o29x5686, o29x5628, o29x5623, o29x5412, o29x5759,
   o29x5690, o29x5602, o29x5694, o29x5224] q29x4f3_part_0218 q29x4f3_part_0223 q29x4f3_part_0228
    q29x4f3_part_0233)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0235 : Tree := (.split [o29x5632, o29x5329, o29x5485,
    o29x5606, o29x5629, o29x5617, o29x5588, o29x6055,
   o29x5285, o29x5616, o29x5648, o29x5287, o29x5492, o29x5760, o29x5549, o29x5652, o29x5619,
   o29x6056, o29x5299, o29x6057, o29x6020, o29x5559, o29x5775, o29x6058, o29x5638, o29x5323,
   o29x5698, o29x6059, o29x5509, o29x5666, o29x5762, o29x5229, o29x6060, o29x6061, o29x6062,
   o29x5327, o29x6063, o29x6064, o29x6065, o29x6046, o29x5631, o29x5997, o29x5763, o29x5716]
    q29x4f3_part_0195 q29x4f3_part_0208 q29x4f3_part_0213 q29x4f3_part_0234)
/-- Generated certificate helper. -/
noncomputable def q29x4f3_part_0236 : Tree := (.split [] q29x4f3_part_0044 q29x4f3_part_0097
    q29x4f3_part_0178 q29x4f3_part_0235)

/-- Generated certificate tree. -/
noncomputable def q29x4f3 : Tree := q29x4f3_part_0236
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
