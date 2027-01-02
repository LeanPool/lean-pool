/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x11 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x11f1` for the tripleq17x11face1 case. -/
noncomputable def q17x11f1Part0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0001 : Tree := (.leaf [o17x6147,o17x5235])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0002 : Tree := (.leaf [o17x6147,o17x5235])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0003 : Tree := (.leaf [o17x6147,o17x5235])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0004 : Tree := (.split [o17x6086, o17x6143,
    o17x6008, o17x5231, o17x5082, o17x5254, o17x6144, o17x5234, o17x6145, o17x6146, o17x5134]
    q17x11f1Part0000 q17x11f1Part0001 q17x11f1Part0002 q17x11f1Part0003)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0005 : Tree := (.leaf [o17x6086])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0007 : Tree := (.leaf [o17x6149,o17x5145,o17x6150])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0008 : Tree := (.leaf [o17x5246,o17x6041,o17x5460])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0009 : Tree := (.split [o17x6143, o17x5231, o17x5254,
    o17x6144, o17x5234, o17x6145, o17x6148, o17x6147,
   o17x5235] q17x11f1Part0005 q17x11f1Part0006 q17x11f1Part0007 q17x11f1Part0008)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0010 : Tree := (.leaf [o17x5134])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0011 : Tree := (.leaf [o17x6143])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0012 : Tree := (.leaf [o17x6151,o17x5134])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0013 : Tree := (.leaf [o17x6143,o17x5134])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0014 : Tree := (.split [o17x5385, o17x5231, o17x5082,
    o17x5254, o17x6036, o17x5234, o17x6145, o17x5232,
   o17x5262, o17x5239, o17x6148, o17x6147, o17x5235] q17x11f1Part0010 q17x11f1Part0011
    q17x11f1Part0012 q17x11f1Part0013)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0015 : Tree := (.leaf [o17x6146])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0016 : Tree := (.leaf [o17x5231])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0017 : Tree := (.leaf [o17x5231,o17x6146])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0018 : Tree := (.leaf [o17x5346,o17x6146])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0019 : Tree := (.split [o17x6086, o17x6143, o17x6008,
    o17x6144, o17x5105, o17x5234, o17x6145, o17x6152,
   o17x6153, o17x6154, o17x5241, o17x6147, o17x5235] q17x11f1Part0015 q17x11f1Part0016
    q17x11f1Part0017 q17x11f1Part0018)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0020 : Tree := (.split [o17x5369, o17x6128, o17x5224,
    o17x6129,
    o17x6130, o17x6131, o17x5348, o17x5108, o17x5135, o17x5227, o17x6058, o17x5364, o17x6040,
    o17x6083, o17x6132, o17x6133, o17x5125, o17x5186, o17x6134, o17x6072, o17x5113, o17x5117,
    o17x6047, o17x6135, o17x5421, o17x6136, o17x6137, o17x5228, o17x6138, o17x5229, o17x6139,
    o17x5244, o17x5230, o17x5487, o17x6140, o17x6141, o17x6142] q17x11f1Part0004
    q17x11f1Part0009 q17x11f1Part0014 q17x11f1Part0019)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0021 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0022 : Tree := (.leaf [o17x5275,o17x6164])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0023 : Tree := (.leaf [o17x5254,o17x6164])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0024 : Tree := (.leaf [o17x6144,o17x5275])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0025 : Tree := (.split [o17x5246, o17x6149, o17x6036,
    o17x5369,
   o17x6128, o17x6131, o17x5348, o17x6163, o17x6072, o17x5113, o17x6138, o17x5487, o17x6141,
   o17x6142] q17x11f1Part0021 q17x11f1Part0022 q17x11f1Part0023 q17x11f1Part0024)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0026 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0027 : Tree := (.leaf [o17x5264,o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0028 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0029 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0030 : Tree := (.split [o17x6165, o17x5248, o17x5246,
    o17x6149, o17x5250, o17x6166, o17x6167, o17x6138,
   o17x5487] q17x11f1Part0026 q17x11f1Part0027 q17x11f1Part0028 q17x11f1Part0029)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0031 : Tree := (.leaf [o17x5254, o17x6128, o17x6072,
   o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0032 : Tree := (.leaf [o17x5248,o17x5246,o17x5308,o17x6138])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0033 : Tree := (.leaf [o17x5248,o17x5254,o17x5308])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0034 : Tree := (.leaf
    [o17x5248,o17x5246,o17x6128,o17x5308,o17x6138])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0035 : Tree := (.split [o17x5249, o17x6149, o17x6036,
    o17x5369, o17x6166, o17x5232, o17x6131, o17x6169,
   o17x6135, o17x5361, o17x6164, o17x5487, o17x6142] q17x11f1Part0031 q17x11f1Part0032
    q17x11f1Part0033 q17x11f1Part0034)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0036 : Tree := (.leaf [o17x6144, o17x5369, o17x6072,
   o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0037 : Tree := (.leaf [o17x6165,o17x6149,o17x6172,o17x5487])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0038 : Tree := (.leaf
    [o17x6165,o17x6149,o17x5369,o17x6172,o17x5487])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0039 : Tree := (.leaf [o17x6165,o17x6144,o17x6172])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0040 : Tree := (.split [o17x6170, o17x5246, o17x5105,
    o17x5250, o17x6128, o17x6152, o17x5348, o17x5251,
   o17x5421, o17x6138, o17x5275, o17x6171, o17x6141] q17x11f1Part0036 q17x11f1Part0037
    q17x11f1Part0038 q17x11f1Part0039)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0041 : Tree := (.split [o17x6143, o17x5231, o17x5234,
    o17x6145, o17x6155, o17x5238, o17x6154, o17x6156,
   o17x5239, o17x5240, o17x5135, o17x6157, o17x5241, o17x5242, o17x6083, o17x5472, o17x6158,
   o17x6148, o17x6147, o17x5235, o17x5243, o17x6159, o17x6136, o17x6160, o17x5244, o17x5278,
   o17x5245, o17x6161, o17x5459, o17x6162] q17x11f1Part0025 q17x11f1Part0030 q17x11f1Part0035
    q17x11f1Part0040)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0042 : Tree := (.leaf [o17x5134])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0043 : Tree := (.leaf [o17x5263])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0044 : Tree := (.leaf [o17x5263])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0046 : Tree := (.split [o17x6174, o17x5234, o17x6151,
    o17x5348,
   o17x5262, o17x5145, o17x6072] q17x11f1Part0042 q17x11f1Part0043 q17x11f1Part0044
    q17x11f1Part0045)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0047 : Tree := (.leaf [o17x6151, o17x6176, o17x5145,
   o17x6072, o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0048 : Tree := (.leaf [o17x6166,o17x6151,o17x5262,o17x6072])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0049 : Tree := (.leaf
    [o17x6151,o17x6176,o17x5262,o17x6072,o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0050 : Tree := (.leaf [o17x6072,o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0051 : Tree := (.split [o17x6174, o17x5295, o17x5263,
    o17x5234, o17x6175] q17x11f1Part0047 q17x11f1Part0048 q17x11f1Part0049 q17x11f1Part0050)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0056 : Tree := (.split [o17x6174, o17x5263, o17x6151,
    o17x6176, o17x5262, o17x5145, o17x6072, o17x5113,
   o17x6055] q17x11f1Part0052 q17x11f1Part0053 q17x11f1Part0054 q17x11f1Part0055)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0057 : Tree := (.leaf [o17x6174,o17x6040,o17x5145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0058 : Tree := (.leaf [o17x6040,o17x6177,o17x5245])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0059 : Tree := (.leaf [o17x6174,o17x6040,o17x5145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0060 : Tree := (.leaf [o17x6040])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0061 : Tree := (.split
    [o17x5234,o17x5348,o17x5242,o17x6072,o17x5113] q17x11f1Part0057 q17x11f1Part0058
    q17x11f1Part0059 q17x11f1Part0060)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0062 : Tree := (.split [o17x6143, o17x5231, o17x6149,
    o17x5254, o17x6036, o17x5369, o17x6145, o17x5232,
   o17x6173, o17x5224, o17x5226, o17x6130, o17x6131, o17x5239, o17x5135, o17x5241, o17x6083,
   o17x5472, o17x5136, o17x6148, o17x6147, o17x5386, o17x5235, o17x6135, o17x6136, o17x5396,
   o17x5260, o17x5487, o17x5459, o17x6142] q17x11f1Part0046 q17x11f1Part0051 q17x11f1Part0056
    q17x11f1Part0061)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0063 : Tree := (.leaf [o17x6146])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0064 : Tree := (.leaf [o17x6180])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0066 : Tree := (.leaf [o17x6180])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0067 : Tree := (.split [o17x5236, o17x6145, o17x5346,
    o17x6131,
   o17x6153, o17x6041, o17x5113] q17x11f1Part0063 q17x11f1Part0064 q17x11f1Part0065
    q17x11f1Part0066)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0068 : Tree := (.leaf [o17x5346, o17x5268, o17x6041,
   o17x6072, o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0069 : Tree := (.leaf [o17x5250,o17x5346,o17x6153,o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0070 : Tree := (.leaf [o17x6072,o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0071 : Tree := (.leaf
    [o17x5346,o17x5268,o17x6153,o17x6072,o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0072 : Tree := (.split [o17x5236, o17x5166, o17x6180,
    o17x6145, o17x5202] q17x11f1Part0068 q17x11f1Part0069 q17x11f1Part0070 q17x11f1Part0071)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0073 : Tree := (.leaf [o17x5236,o17x5108,o17x6041])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0074 : Tree := (.leaf [o17x5108,o17x5187,o17x6161])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0075 : Tree := (.leaf [o17x5108])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0076 : Tree := (.leaf [o17x5236,o17x5108,o17x6041])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0077 : Tree := (.split
    [o17x6145,o17x6131,o17x6158,o17x6072,o17x5113] q17x11f1Part0073 q17x11f1Part0074
    q17x11f1Part0075 q17x11f1Part0076)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0082 : Tree := (.split [o17x5236, o17x6180, o17x5346,
    o17x5268, o17x6153, o17x6041, o17x6072, o17x5113,
   o17x5138] q17x11f1Part0078 q17x11f1Part0079 q17x11f1Part0080 q17x11f1Part0081)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0083 : Tree := (.split [o17x6143, o17x5231, o17x5246,
    o17x6144, o17x5105, o17x6128, o17x5234, o17x6152,
   o17x5347, o17x6129, o17x6178, o17x6130, o17x5348, o17x6154, o17x5135, o17x6157, o17x6056,
   o17x5241, o17x6083, o17x6148, o17x6163, o17x6147, o17x5235, o17x5421, o17x6094, o17x6138,
   o17x5244, o17x6179, o17x6141, o17x6162] q17x11f1Part0067 q17x11f1Part0072 q17x11f1Part0077
    q17x11f1Part0082)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0084 : Tree := (.split [o17x5213, o17x6109, o17x6110,
    o17x5214, o17x6111, o17x6112, o17x5215,
    o17x5216, o17x6113, o17x5271, o17x5217, o17x6114, o17x6115, o17x5302, o17x6116, o17x5450,
    o17x6117, o17x5320, o17x6118, o17x5321, o17x5340, o17x6119, o17x5292, o17x6120, o17x6121,
    o17x5463, o17x6122, o17x5218, o17x5219, o17x6123, o17x5220, o17x6124, o17x6125, o17x5221,
    o17x5222, o17x6126, o17x6127, o17x5223] q17x11f1Part0020 q17x11f1Part0041 q17x11f1Part0062
    q17x11f1Part0083)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0085 : Tree := (.leaf [o17x5246, o17x6149, o17x5406,
    o17x6196])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0086 : Tree := (.leaf [o17x5295,o17x5406,o17x6196])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0087 : Tree := (.leaf [o17x5295,o17x6198,o17x5306])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0088 : Tree := (.leaf [o17x5295,o17x6198,o17x6199])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0089 : Tree := (.leaf [o17x6200,o17x6196,o17x5509])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0090 : Tree := (.split [o17x5294,o17x5302,o17x6197,o17x6117]
    q17x11f1Part0086 q17x11f1Part0087 q17x11f1Part0088 q17x11f1Part0089)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0091 : Tree := (.leaf [o17x5246])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0092 : Tree := (.leaf [o17x6117])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0094 : Tree := (.leaf [o17x5246])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0095 : Tree := (.split [o17x6149,o17x5406,o17x5302,o17x5400]
    q17x11f1Part0091 q17x11f1Part0092 q17x11f1Part0093 q17x11f1Part0094)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0096 : Tree := (.leaf [o17x6149])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0097 : Tree := (.leaf [o17x5302])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0098 : Tree := (.leaf [o17x6149])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0099 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0100 : Tree := (.split [o17x5246,o17x6196,o17x6117,o17x6201]
    q17x11f1Part0096 q17x11f1Part0097 q17x11f1Part0098 q17x11f1Part0099)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0101 : Tree := (.split [o17x6143,
   o17x5231, o17x6109, o17x5214, o17x5250, o17x6166, o17x5282, o17x6190, o17x6191, o17x5283,
   o17x5284, o17x6192, o17x5243, o17x6193, o17x5309, o17x6136, o17x6194, o17x5244, o17x6195,
   o17x5245, o17x6161] q17x11f1Part0085 q17x11f1Part0090 q17x11f1Part0095 q17x11f1Part0100)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0102 : Tree := (.leaf [o17x5295, o17x6200, o17x6109,
    o17x5214, o17x6198, o17x5306])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0103 : Tree := (.leaf
    [o17x5295,o17x6200,o17x6198,o17x5306,o17x6113,o17x5217])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0104 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0105 : Tree := (.leaf [o17x5306])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0106 : Tree := (.leaf [o17x6101])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0107 : Tree := (.leaf [o17x5306])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0108 : Tree := (.split
    [o17x5295,o17x6109,o17x6198,o17x6210,o17x5217,o17x6211] q17x11f1Part0104 q17x11f1Part0105
    q17x11f1Part0106 q17x11f1Part0107)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0110 : Tree := (.leaf [o17x6198])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0111 : Tree := (.leaf [o17x6198])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0112 : Tree := (.leaf [o17x5435])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0113 : Tree := (.split
    [o17x6200,o17x5214,o17x5306,o17x5194,o17x6113,o17x5265] q17x11f1Part0109 q17x11f1Part0110
    q17x11f1Part0111 q17x11f1Part0112)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0114 : Tree := (.split [o17x5234, o17x6145, o17x5282,
    o17x6190, o17x5232, o17x6202, o17x5298, o17x5293,
   o17x6112, o17x5299, o17x6203, o17x5216, o17x6204, o17x5294, o17x6153, o17x6205, o17x5262,
   o17x6199, o17x5241, o17x5509, o17x6148, o17x6169, o17x5251, o17x5302, o17x6193, o17x6117,
   o17x5309, o17x5396, o17x6206, o17x6207, o17x6208, o17x6209, o17x6179, o17x5417, o17x5304]
    q17x11f1Part0102 q17x11f1Part0103 q17x11f1Part0108 q17x11f1Part0113)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0115 : Tree := (.leaf [o17x5231, o17x6191, o17x6214])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0116 : Tree := (.leaf [o17x6215,o17x5296,o17x6117])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0117 : Tree := (.leaf [o17x6216,o17x6214,o17x5311,o17x6217])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0118 : Tree := (.leaf [o17x5231,o17x5284,o17x6117])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0119 : Tree := (.split [o17x6143,
   o17x6203, o17x6204, o17x6210, o17x6136] q17x11f1Part0115 q17x11f1Part0116 q17x11f1Part0117
    q17x11f1Part0118)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0120 : Tree := (.leaf [o17x6204])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0121 : Tree := (.leaf [o17x6204,o17x6101])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0123 : Tree := (.leaf [o17x6204])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0124 : Tree := (.split [o17x5234, o17x6202, o17x6215,
    o17x6153, o17x5509, o17x5296, o17x6117, o17x6136,
   o17x6208, o17x6218] q17x11f1Part0120 q17x11f1Part0121 q17x11f1Part0122 q17x11f1Part0123)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0125 : Tree := (.leaf [o17x6143,
   o17x6216])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0126 : Tree := (.leaf [o17x6136])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0127 : Tree := (.leaf [o17x6143,o17x5436])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0128 : Tree := (.leaf [o17x6143,o17x6203,o17x6204])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0129 : Tree := (.split [o17x6215, o17x6210, o17x6219,
    o17x5311, o17x6217, o17x5441, o17x6208] q17x11f1Part0125 q17x11f1Part0126 q17x11f1Part0127
    q17x11f1Part0128)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0134 : Tree := (.split [o17x5234, o17x6202, o17x6203,
    o17x6204, o17x6215, o17x5296, o17x6117, o17x6136,
   o17x6208] q17x11f1Part0130 q17x11f1Part0131 q17x11f1Part0132 q17x11f1Part0133)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0135 : Tree := (.split [o17x5295, o17x5263, o17x6109,
    o17x5250, o17x6166, o17x6145, o17x6190, o17x5293,
   o17x6198, o17x5299, o17x6205, o17x5262, o17x6212, o17x6199, o17x5217, o17x5252, o17x6172,
   o17x5302, o17x6213, o17x6211, o17x5288, o17x5304, o17x5310, o17x6161] q17x11f1Part0119
    q17x11f1Part0124 q17x11f1Part0129 q17x11f1Part0134)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0136 : Tree := (.leaf [o17x6143, o17x5283, o17x5195])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0137 : Tree := (.leaf [o17x5300,o17x6222,o17x5302])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0138 : Tree := (.leaf [o17x6143,o17x6192,o17x5302])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0139 : Tree := (.leaf [o17x5197,o17x5195,o17x6223,o17x5444])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0140 : Tree := (.split [o17x5231,
   o17x5293, o17x5299, o17x5194, o17x5244] q17x11f1Part0136 q17x11f1Part0137 q17x11f1Part0138
    q17x11f1Part0139)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0141 : Tree := (.leaf [o17x5299])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0142 : Tree := (.leaf [o17x5299,o17x5435])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0143 : Tree := (.leaf [o17x5299])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0145 : Tree := (.split [o17x6145, o17x5298, o17x5300,
    o17x5262, o17x6199, o17x6222, o17x5302, o17x5244,
   o17x5417, o17x5208] q17x11f1Part0141 q17x11f1Part0142 q17x11f1Part0143 q17x11f1Part0144)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0147 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0149 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0150 : Tree := (.split [o17x6145, o17x5298, o17x5293,
    o17x5299, o17x5300, o17x6222, o17x5302, o17x5244,
   o17x5417] q17x11f1Part0146 q17x11f1Part0147 q17x11f1Part0148 q17x11f1Part0149)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0151 : Tree := (.leaf [o17x5231,
   o17x5197])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0152 : Tree := (.leaf [o17x5244])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0153 : Tree := (.leaf [o17x5231,o17x5293,o17x5299])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0154 : Tree := (.leaf [o17x5231,o17x6225])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0155 : Tree := (.split [o17x5300, o17x5194, o17x5414,
    o17x6223, o17x5444, o17x6224, o17x5417] q17x11f1Part0151 q17x11f1Part0152 q17x11f1Part0153
    q17x11f1Part0154)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0156 : Tree := (.split [o17x6200, o17x6180, o17x5214,
    o17x5250, o17x6166, o17x5234, o17x5282, o17x6203,
   o17x6204, o17x5306, o17x5294, o17x6153, o17x5211, o17x6113, o17x5509, o17x5314, o17x5265,
   o17x6197, o17x5308, o17x6117, o17x6220, o17x6221, o17x6207, o17x5245] q17x11f1Part0140
    q17x11f1Part0145 q17x11f1Part0150 q17x11f1Part0155)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0157 : Tree := (.split [o17x5264, o17x6168, o17x6170,
    o17x5249, o17x6155, o17x5238, o17x6176, o17x5268,
   o17x6167, o17x6181, o17x6156, o17x5270, o17x5240, o17x5271, o17x6182, o17x5272, o17x6183,
   o17x6114, o17x5483, o17x5273, o17x6184, o17x5253, o17x5274, o17x6185, o17x6186, o17x6187,
   o17x6188, o17x6160, o17x5277, o17x5278, o17x5279, o17x6189, o17x5281] q17x11f1Part0101
    q17x11f1Part0114 q17x11f1Part0135 q17x11f1Part0156)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0158 : Tree := (.leaf [o17x5145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0159 : Tree := (.leaf [o17x6166])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0160 : Tree := (.leaf [o17x6166,o17x5145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0161 : Tree := (.leaf [o17x5145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0162 : Tree := (.split [o17x6032, o17x6232, o17x5358,
    o17x5136] q17x11f1Part0158 q17x11f1Part0159 q17x11f1Part0160 q17x11f1Part0161)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0163 : Tree := (.leaf [o17x6168,o17x6166])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0164 : Tree := (.leaf [o17x5145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0165 : Tree := (.leaf [o17x6190])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0166 : Tree := (.leaf [o17x5145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0167 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0168 : Tree := (.split [o17x6232,o17x6166,o17x5358,o17x6160]
    q17x11f1Part0164 q17x11f1Part0165 q17x11f1Part0166 q17x11f1Part0167)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0170 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0171 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0172 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0173 : Tree := (.split [o17x5214,o17x6166,o17x5358,o17x5273]
    q17x11f1Part0169 q17x11f1Part0170 q17x11f1Part0171 q17x11f1Part0172)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0174 : Tree := (.split [o17x6174, o17x5264, o17x5254,
    o17x6036, o17x5213,
   o17x6151, o17x5232, o17x6173, o17x5397, o17x6130, o17x6229, o17x5325, o17x6131, o17x6181,
   o17x6214, o17x5262, o17x6230, o17x6114, o17x5235, o17x5327, o17x5379, o17x6136, o17x6175,
   o17x6231, o17x6124] q17x11f1Part0162 q17x11f1Part0163 q17x11f1Part0168 q17x11f1Part0173)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0175 : Tree := (.leaf [o17x6174,
   o17x5213, o17x6151, o17x6233])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0176 : Tree := (.leaf [o17x6174])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0177 : Tree := (.leaf [o17x6174])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0178 : Tree := (.leaf [o17x6174])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0179 : Tree := (.leaf [o17x6215,o17x6214])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0180 : Tree := (.split
    [o17x6151,o17x6198,o17x6156,o17x6233,o17x5441] q17x11f1Part0176 q17x11f1Part0177
    q17x11f1Part0178 q17x11f1Part0179)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0181 : Tree := (.leaf [o17x6174,o17x6151,o17x6233,o17x6234])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0182 : Tree := (.leaf [o17x5213,o17x6233])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0183 : Tree := (.leaf [o17x6217])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0184 : Tree := (.leaf [o17x6174,o17x6233])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0185 : Tree := (.leaf [o17x6195])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0186 : Tree := (.split [o17x5231,o17x5406,o17x6214]
    q17x11f1Part0182 q17x11f1Part0183 q17x11f1Part0184 q17x11f1Part0185)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0187 : Tree := (.split [o17x5264, o17x6168, o17x6170,
    o17x5249, o17x6109, o17x5250, o17x6166, o17x6190,
   o17x5293, o17x6210, o17x5262, o17x5272, o17x6114, o17x5483, o17x5335, o17x5273, o17x6172,
   o17x5302, o17x5311, o17x6160, o17x5332, o17x5279, o17x6189, o17x5281] q17x11f1Part0175
    q17x11f1Part0180 q17x11f1Part0181 q17x11f1Part0186)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0188 : Tree := (.leaf [o17x6124])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0189 : Tree := (.leaf [o17x5249])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0190 : Tree := (.leaf [o17x6235])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0191 : Tree := (.leaf [o17x5249])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0192 : Tree := (.split [o17x5254, o17x6114]
    q17x11f1Part0188 q17x11f1Part0189 q17x11f1Part0190 q17x11f1Part0191)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0193 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0194 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0195 : Tree := (.leaf [o17x5357])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0196 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0197 : Tree := (.split [o17x5249,o17x5250]
    q17x11f1Part0193 q17x11f1Part0194 q17x11f1Part0195 q17x11f1Part0196)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0198 : Tree := (.leaf [o17x5249,o17x5250,o17x5357])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0199 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0200 : Tree := (.split [o17x6174, o17x5264, o17x6036,
    o17x5213, o17x6109, o17x6232, o17x6166, o17x6151,
   o17x6190, o17x5232, o17x6173, o17x5397, o17x6130, o17x6131, o17x6214, o17x5262, o17x6233,
   o17x5333, o17x6172, o17x5379, o17x6136, o17x6175, o17x6160, o17x6231, o17x5381]
    q17x11f1Part0192 q17x11f1Part0197 q17x11f1Part0198 q17x11f1Part0199)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0201 : Tree := (.leaf [o17x5254, o17x6135])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0202 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0203 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0204 : Tree := (.leaf [o17x6154,o17x6135])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0205 : Tree := (.split [o17x6036, o17x5213, o17x6214,
    o17x6237] q17x11f1Part0201 q17x11f1Part0202 q17x11f1Part0203 q17x11f1Part0204)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0206 : Tree := (.leaf [o17x5215,o17x6154])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0207 : Tree := (.leaf [o17x6191])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0208 : Tree := (.leaf [o17x6151])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0209 : Tree := (.leaf [o17x5246,o17x6191])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0210 : Tree := (.split [o17x5264,o17x6214,o17x6195,o17x6237]
    q17x11f1Part0206 q17x11f1Part0207 q17x11f1Part0208 q17x11f1Part0209)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0211 : Tree := (.leaf
    [o17x6174,o17x5264,o17x6151,o17x6214,o17x6233])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0212 : Tree := (.leaf [o17x5234])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0213 : Tree := (.leaf [o17x5284])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0214 : Tree := (.leaf [o17x6214])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0215 : Tree := (.leaf [o17x5234])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0216 : Tree := (.split [o17x5264,o17x5246,o17x5213,o17x6154]
    q17x11f1Part0212 q17x11f1Part0213 q17x11f1Part0214 q17x11f1Part0215)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0217 : Tree := (.split [o17x6168, o17x5231, o17x6170,
    o17x5249, o17x6109, o17x5214, o17x5250, o17x6166,
   o17x6190, o17x5406, o17x6156, o17x6114, o17x5273, o17x6236, o17x6172, o17x5302, o17x6136,
   o17x5336, o17x5340, o17x6189, o17x5459] q17x11f1Part0205 q17x11f1Part0210 q17x11f1Part0211
    q17x11f1Part0216)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0218 : Tree := (.split [o17x6143, o17x5295, o17x5248,
    o17x6149, o17x5263, o17x6145, o17x6216, o17x6155,
   o17x6176, o17x6167, o17x6212, o17x5242, o17x5258, o17x5243, o17x6169, o17x5259, o17x6226,
   o17x5319, o17x6211, o17x5320, o17x6194, o17x5396, o17x5432, o17x6227, o17x5380, o17x5461,
   o17x5475, o17x6139, o17x5288, o17x5400, o17x5277, o17x5322, o17x5260, o17x5289, o17x5487,
   o17x6161, o17x6228, o17x6126] q17x11f1Part0174 q17x11f1Part0187 q17x11f1Part0200
    q17x11f1Part0217)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0219 : Tree := (.leaf [o17x6041])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0220 : Tree := (.leaf [o17x5250])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0221 : Tree := (.leaf [o17x6041])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0222 : Tree := (.leaf [o17x5250,o17x6041])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0223 : Tree := (.split [o17x5355, o17x5351, o17x6249,
    o17x6056] q17x11f1Part0219 q17x11f1Part0220 q17x11f1Part0221 q17x11f1Part0222)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0224 : Tree := (.leaf [o17x5264,o17x5250])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0226 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0227 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0228 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0229 : Tree := (.split [o17x6109,o17x5250,o17x6249,o17x6183]
    q17x11f1Part0225 q17x11f1Part0226 q17x11f1Part0227 q17x11f1Part0228)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0230 : Tree := (.leaf [o17x6041])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0231 : Tree := (.leaf [o17x5282])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0232 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0233 : Tree := (.leaf [o17x6041])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0234 : Tree := (.split [o17x5351,o17x5250,o17x6249,o17x5278]
    q17x11f1Part0230 q17x11f1Part0231 q17x11f1Part0232 q17x11f1Part0233)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0235 : Tree := (.split [o17x5236, o17x6168, o17x6144,
    o17x5105, o17x6110,
   o17x5346, o17x6152, o17x5347, o17x6246, o17x5257, o17x6229, o17x5325, o17x5348, o17x6153,
   o17x5270, o17x5195, o17x5271, o17x5266, o17x6147, o17x6247, o17x6248, o17x5244, o17x5202,
   o17x5350, o17x5219] q17x11f1Part0223 q17x11f1Part0224 q17x11f1Part0229 q17x11f1Part0234)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0236 : Tree := (.leaf [o17x5236,
   o17x6110, o17x5346, o17x5237])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0237 : Tree := (.leaf [o17x5236])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0238 : Tree := (.leaf [o17x5236])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0239 : Tree := (.leaf [o17x5300,o17x5195])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0240 : Tree := (.leaf [o17x5236])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0241 : Tree := (.split
    [o17x5346,o17x5306,o17x5240,o17x5237,o17x6224] q17x11f1Part0237 q17x11f1Part0238
    q17x11f1Part0239 q17x11f1Part0240)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0242 : Tree := (.leaf [o17x6110,o17x5237])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0243 : Tree := (.leaf [o17x5444])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0244 : Tree := (.leaf [o17x6194])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0245 : Tree := (.leaf [o17x5236,o17x5237])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0246 : Tree := (.split [o17x6143,o17x6196,o17x5195]
    q17x11f1Part0242 q17x11f1Part0243 q17x11f1Part0244 q17x11f1Part0245)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0247 : Tree := (.leaf [o17x5236,o17x5346,o17x5237,o17x5446])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0248 : Tree := (.split [o17x5264, o17x6168, o17x6170,
    o17x5249, o17x5214, o17x5250, o17x6166, o17x5282,
   o17x6203, o17x6153, o17x5194, o17x5271, o17x6182, o17x6250, o17x6183, o17x6184, o17x6223,
   o17x5308, o17x6117, o17x6251, o17x6187, o17x5278, o17x6189, o17x5281] q17x11f1Part0236
    q17x11f1Part0241 q17x11f1Part0246 q17x11f1Part0247)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0249 : Tree := (.leaf [o17x6144, o17x5421])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0250 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0251 : Tree := (.leaf [o17x5239,o17x5421])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0252 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0253 : Tree := (.split [o17x5105, o17x6110, o17x5195,
    o17x6253] q17x11f1Part0249 q17x11f1Part0250 q17x11f1Part0251 q17x11f1Part0252)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0254 : Tree := (.leaf [o17x6111,o17x5239])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0255 : Tree := (.leaf [o17x5283])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0256 : Tree := (.leaf [o17x6149,o17x5283])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0257 : Tree := (.leaf [o17x5346])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0258 : Tree := (.split [o17x6168,o17x5195,o17x6194,o17x6253]
    q17x11f1Part0254 q17x11f1Part0255 q17x11f1Part0256 q17x11f1Part0257)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0259 : Tree := (.leaf [o17x6145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0260 : Tree := (.leaf [o17x6192])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0261 : Tree := (.leaf [o17x6145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0262 : Tree := (.leaf [o17x5195])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0263 : Tree := (.split [o17x6168,o17x6149,o17x6110,o17x5239]
    q17x11f1Part0259 q17x11f1Part0260 q17x11f1Part0261 q17x11f1Part0262)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0264 : Tree := (.leaf
    [o17x5236,o17x6168,o17x5346,o17x5195,o17x5237])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0265 : Tree := (.split [o17x5264, o17x6143, o17x6170,
    o17x5249, o17x6109, o17x5214, o17x5250, o17x6166,
   o17x5282, o17x6196, o17x5240, o17x5271, o17x6183, o17x5285, o17x5308, o17x6117, o17x5244,
   o17x6252, o17x6121, o17x5281, o17x6162] q17x11f1Part0253 q17x11f1Part0258 q17x11f1Part0263
    q17x11f1Part0264)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0266 : Tree := (.leaf [o17x5219])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0267 : Tree := (.leaf [o17x6170])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0268 : Tree := (.leaf [o17x6170])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0269 : Tree := (.leaf [o17x5452])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0270 : Tree := (.split [o17x6144, o17x5271]
    q17x11f1Part0266 q17x11f1Part0267 q17x11f1Part0268 q17x11f1Part0269)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0271 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0272 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0273 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0274 : Tree := (.leaf [o17x6256])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0275 : Tree := (.split [o17x6170,o17x6166]
    q17x11f1Part0271 q17x11f1Part0272 q17x11f1Part0273 q17x11f1Part0274)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0276 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0277 : Tree := (.leaf [o17x6170,o17x6166,o17x6256])
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0278 : Tree := (.split [o17x5236, o17x6168, o17x5105,
    o17x5351, o17x6110, o17x5214, o17x5250, o17x5346,
   o17x5282, o17x6152, o17x5347, o17x6246, o17x5257, o17x5348, o17x6153, o17x5195, o17x5237,
   o17x6254, o17x5308, o17x6248, o17x5244, o17x5202, o17x5278, o17x5350, o17x6255]
    q17x11f1Part0270 q17x11f1Part0275 q17x11f1Part0276 q17x11f1Part0277)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0279 : Tree := (.split [o17x6165, o17x5231, o17x6200,
    o17x5246, o17x6180, o17x5234, o17x5197, o17x5238,
   o17x5268, o17x5269, o17x5211, o17x6238, o17x6158, o17x5341, o17x6159, o17x5313, o17x5251,
   o17x5265, o17x6116, o17x6239, o17x6220, o17x5228, o17x6094, o17x6201, o17x6188, o17x6240,
   o17x6241, o17x6138, o17x6195, o17x6179, o17x6242, o17x6243, o17x6244, o17x6245, o17x5344,
   o17x5245, o17x5345, o17x5223] q17x11f1Part0235 q17x11f1Part0248 q17x11f1Part0265
    q17x11f1Part0278)
/-- Generated certificate helper. -/
noncomputable def q17x11f1Part0280 : Tree := (.split [] q17x11f1Part0084
    q17x11f1Part0157 q17x11f1Part0218 q17x11f1Part0279)

/-- Generated certificate tree. -/
noncomputable def q17x11f1 : Tree := q17x11f1Part0280
theorem okq17x11f1 : (covered 17 dirs17 (5, 3, 3) (-1, 0, 0) (0, 1, 1) q17x11f1 |||
  (sunMask% [
      "d02z16/a0d020004z10/4z18/1z32/8z54/400000000010000004z20/2z26/1z93/8z187/4z11/",
      "8z61/8001a08z19/141a08001z68/4z20/8z90/4z17/4z22/4z21/401z25/8z37/4z44/80001z1",
      "79/100e00260084z114/8000408z31/4000001z108/802z35/5004z225/160018000004z45/6z2",
      "0/4z29/1z118/2z45/8z328/4z13/4z148/1002000cz420/4z260/405001z292/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
