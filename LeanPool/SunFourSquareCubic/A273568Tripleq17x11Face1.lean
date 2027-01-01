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
noncomputable def q17x11f1_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0001 : Tree := (.leaf [o17x6147,o17x5235])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0002 : Tree := (.leaf [o17x6147,o17x5235])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0003 : Tree := (.leaf [o17x6147,o17x5235])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0004 : Tree := (.split [o17x6086, o17x6143,
    o17x6008, o17x5231, o17x5082, o17x5254, o17x6144, o17x5234, o17x6145, o17x6146, o17x5134]
    q17x11f1_part_0000 q17x11f1_part_0001 q17x11f1_part_0002 q17x11f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0005 : Tree := (.leaf [o17x6086])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0007 : Tree := (.leaf [o17x6149,o17x5145,o17x6150])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0008 : Tree := (.leaf [o17x5246,o17x6041,o17x5460])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0009 : Tree := (.split [o17x6143, o17x5231, o17x5254,
    o17x6144, o17x5234, o17x6145, o17x6148, o17x6147,
   o17x5235] q17x11f1_part_0005 q17x11f1_part_0006 q17x11f1_part_0007 q17x11f1_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0010 : Tree := (.leaf [o17x5134])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0011 : Tree := (.leaf [o17x6143])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0012 : Tree := (.leaf [o17x6151,o17x5134])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0013 : Tree := (.leaf [o17x6143,o17x5134])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0014 : Tree := (.split [o17x5385, o17x5231, o17x5082,
    o17x5254, o17x6036, o17x5234, o17x6145, o17x5232,
   o17x5262, o17x5239, o17x6148, o17x6147, o17x5235] q17x11f1_part_0010 q17x11f1_part_0011
    q17x11f1_part_0012 q17x11f1_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0015 : Tree := (.leaf [o17x6146])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0016 : Tree := (.leaf [o17x5231])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0017 : Tree := (.leaf [o17x5231,o17x6146])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0018 : Tree := (.leaf [o17x5346,o17x6146])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0019 : Tree := (.split [o17x6086, o17x6143, o17x6008,
    o17x6144, o17x5105, o17x5234, o17x6145, o17x6152,
   o17x6153, o17x6154, o17x5241, o17x6147, o17x5235] q17x11f1_part_0015 q17x11f1_part_0016
    q17x11f1_part_0017 q17x11f1_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0020 : Tree := (.split [o17x5369, o17x6128, o17x5224,
    o17x6129,
    o17x6130, o17x6131, o17x5348, o17x5108, o17x5135, o17x5227, o17x6058, o17x5364, o17x6040,
    o17x6083, o17x6132, o17x6133, o17x5125, o17x5186, o17x6134, o17x6072, o17x5113, o17x5117,
    o17x6047, o17x6135, o17x5421, o17x6136, o17x6137, o17x5228, o17x6138, o17x5229, o17x6139,
    o17x5244, o17x5230, o17x5487, o17x6140, o17x6141, o17x6142] q17x11f1_part_0004
    q17x11f1_part_0009 q17x11f1_part_0014 q17x11f1_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0021 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0022 : Tree := (.leaf [o17x5275,o17x6164])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0023 : Tree := (.leaf [o17x5254,o17x6164])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0024 : Tree := (.leaf [o17x6144,o17x5275])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0025 : Tree := (.split [o17x5246, o17x6149, o17x6036,
    o17x5369,
   o17x6128, o17x6131, o17x5348, o17x6163, o17x6072, o17x5113, o17x6138, o17x5487, o17x6141,
   o17x6142] q17x11f1_part_0021 q17x11f1_part_0022 q17x11f1_part_0023 q17x11f1_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0026 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0027 : Tree := (.leaf [o17x5264,o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0028 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0029 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0030 : Tree := (.split [o17x6165, o17x5248, o17x5246,
    o17x6149, o17x5250, o17x6166, o17x6167, o17x6138,
   o17x5487] q17x11f1_part_0026 q17x11f1_part_0027 q17x11f1_part_0028 q17x11f1_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0031 : Tree := (.leaf [o17x5254, o17x6128, o17x6072,
   o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0032 : Tree := (.leaf [o17x5248,o17x5246,o17x5308,o17x6138])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0033 : Tree := (.leaf [o17x5248,o17x5254,o17x5308])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0034 : Tree := (.leaf
    [o17x5248,o17x5246,o17x6128,o17x5308,o17x6138])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0035 : Tree := (.split [o17x5249, o17x6149, o17x6036,
    o17x5369, o17x6166, o17x5232, o17x6131, o17x6169,
   o17x6135, o17x5361, o17x6164, o17x5487, o17x6142] q17x11f1_part_0031 q17x11f1_part_0032
    q17x11f1_part_0033 q17x11f1_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0036 : Tree := (.leaf [o17x6144, o17x5369, o17x6072,
   o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0037 : Tree := (.leaf [o17x6165,o17x6149,o17x6172,o17x5487])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0038 : Tree := (.leaf
    [o17x6165,o17x6149,o17x5369,o17x6172,o17x5487])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0039 : Tree := (.leaf [o17x6165,o17x6144,o17x6172])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0040 : Tree := (.split [o17x6170, o17x5246, o17x5105,
    o17x5250, o17x6128, o17x6152, o17x5348, o17x5251,
   o17x5421, o17x6138, o17x5275, o17x6171, o17x6141] q17x11f1_part_0036 q17x11f1_part_0037
    q17x11f1_part_0038 q17x11f1_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0041 : Tree := (.split [o17x6143, o17x5231, o17x5234,
    o17x6145, o17x6155, o17x5238, o17x6154, o17x6156,
   o17x5239, o17x5240, o17x5135, o17x6157, o17x5241, o17x5242, o17x6083, o17x5472, o17x6158,
   o17x6148, o17x6147, o17x5235, o17x5243, o17x6159, o17x6136, o17x6160, o17x5244, o17x5278,
   o17x5245, o17x6161, o17x5459, o17x6162] q17x11f1_part_0025 q17x11f1_part_0030 q17x11f1_part_0035
    q17x11f1_part_0040)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0042 : Tree := (.leaf [o17x5134])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0043 : Tree := (.leaf [o17x5263])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0044 : Tree := (.leaf [o17x5263])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0046 : Tree := (.split [o17x6174, o17x5234, o17x6151,
    o17x5348,
   o17x5262, o17x5145, o17x6072] q17x11f1_part_0042 q17x11f1_part_0043 q17x11f1_part_0044
    q17x11f1_part_0045)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0047 : Tree := (.leaf [o17x6151, o17x6176, o17x5145,
   o17x6072, o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0048 : Tree := (.leaf [o17x6166,o17x6151,o17x5262,o17x6072])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0049 : Tree := (.leaf
    [o17x6151,o17x6176,o17x5262,o17x6072,o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0050 : Tree := (.leaf [o17x6072,o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0051 : Tree := (.split [o17x6174, o17x5295, o17x5263,
    o17x5234, o17x6175] q17x11f1_part_0047 q17x11f1_part_0048 q17x11f1_part_0049 q17x11f1_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0056 : Tree := (.split [o17x6174, o17x5263, o17x6151,
    o17x6176, o17x5262, o17x5145, o17x6072, o17x5113,
   o17x6055] q17x11f1_part_0052 q17x11f1_part_0053 q17x11f1_part_0054 q17x11f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0057 : Tree := (.leaf [o17x6174,o17x6040,o17x5145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0058 : Tree := (.leaf [o17x6040,o17x6177,o17x5245])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0059 : Tree := (.leaf [o17x6174,o17x6040,o17x5145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0060 : Tree := (.leaf [o17x6040])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0061 : Tree := (.split
    [o17x5234,o17x5348,o17x5242,o17x6072,o17x5113] q17x11f1_part_0057 q17x11f1_part_0058
    q17x11f1_part_0059 q17x11f1_part_0060)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0062 : Tree := (.split [o17x6143, o17x5231, o17x6149,
    o17x5254, o17x6036, o17x5369, o17x6145, o17x5232,
   o17x6173, o17x5224, o17x5226, o17x6130, o17x6131, o17x5239, o17x5135, o17x5241, o17x6083,
   o17x5472, o17x5136, o17x6148, o17x6147, o17x5386, o17x5235, o17x6135, o17x6136, o17x5396,
   o17x5260, o17x5487, o17x5459, o17x6142] q17x11f1_part_0046 q17x11f1_part_0051 q17x11f1_part_0056
    q17x11f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0063 : Tree := (.leaf [o17x6146])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0064 : Tree := (.leaf [o17x6180])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0066 : Tree := (.leaf [o17x6180])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0067 : Tree := (.split [o17x5236, o17x6145, o17x5346,
    o17x6131,
   o17x6153, o17x6041, o17x5113] q17x11f1_part_0063 q17x11f1_part_0064 q17x11f1_part_0065
    q17x11f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0068 : Tree := (.leaf [o17x5346, o17x5268, o17x6041,
   o17x6072, o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0069 : Tree := (.leaf [o17x5250,o17x5346,o17x6153,o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0070 : Tree := (.leaf [o17x6072,o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0071 : Tree := (.leaf
    [o17x5346,o17x5268,o17x6153,o17x6072,o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0072 : Tree := (.split [o17x5236, o17x5166, o17x6180,
    o17x6145, o17x5202] q17x11f1_part_0068 q17x11f1_part_0069 q17x11f1_part_0070 q17x11f1_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0073 : Tree := (.leaf [o17x5236,o17x5108,o17x6041])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0074 : Tree := (.leaf [o17x5108,o17x5187,o17x6161])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0075 : Tree := (.leaf [o17x5108])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0076 : Tree := (.leaf [o17x5236,o17x5108,o17x6041])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0077 : Tree := (.split
    [o17x6145,o17x6131,o17x6158,o17x6072,o17x5113] q17x11f1_part_0073 q17x11f1_part_0074
    q17x11f1_part_0075 q17x11f1_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0082 : Tree := (.split [o17x5236, o17x6180, o17x5346,
    o17x5268, o17x6153, o17x6041, o17x6072, o17x5113,
   o17x5138] q17x11f1_part_0078 q17x11f1_part_0079 q17x11f1_part_0080 q17x11f1_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0083 : Tree := (.split [o17x6143, o17x5231, o17x5246,
    o17x6144, o17x5105, o17x6128, o17x5234, o17x6152,
   o17x5347, o17x6129, o17x6178, o17x6130, o17x5348, o17x6154, o17x5135, o17x6157, o17x6056,
   o17x5241, o17x6083, o17x6148, o17x6163, o17x6147, o17x5235, o17x5421, o17x6094, o17x6138,
   o17x5244, o17x6179, o17x6141, o17x6162] q17x11f1_part_0067 q17x11f1_part_0072 q17x11f1_part_0077
    q17x11f1_part_0082)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0084 : Tree := (.split [o17x5213, o17x6109, o17x6110,
    o17x5214, o17x6111, o17x6112, o17x5215,
    o17x5216, o17x6113, o17x5271, o17x5217, o17x6114, o17x6115, o17x5302, o17x6116, o17x5450,
    o17x6117, o17x5320, o17x6118, o17x5321, o17x5340, o17x6119, o17x5292, o17x6120, o17x6121,
    o17x5463, o17x6122, o17x5218, o17x5219, o17x6123, o17x5220, o17x6124, o17x6125, o17x5221,
    o17x5222, o17x6126, o17x6127, o17x5223] q17x11f1_part_0020 q17x11f1_part_0041 q17x11f1_part_0062
    q17x11f1_part_0083)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0085 : Tree := (.leaf [o17x5246, o17x6149, o17x5406,
    o17x6196])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0086 : Tree := (.leaf [o17x5295,o17x5406,o17x6196])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0087 : Tree := (.leaf [o17x5295,o17x6198,o17x5306])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0088 : Tree := (.leaf [o17x5295,o17x6198,o17x6199])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0089 : Tree := (.leaf [o17x6200,o17x6196,o17x5509])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0090 : Tree := (.split [o17x5294,o17x5302,o17x6197,o17x6117]
    q17x11f1_part_0086 q17x11f1_part_0087 q17x11f1_part_0088 q17x11f1_part_0089)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0091 : Tree := (.leaf [o17x5246])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0092 : Tree := (.leaf [o17x6117])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0094 : Tree := (.leaf [o17x5246])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0095 : Tree := (.split [o17x6149,o17x5406,o17x5302,o17x5400]
    q17x11f1_part_0091 q17x11f1_part_0092 q17x11f1_part_0093 q17x11f1_part_0094)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0096 : Tree := (.leaf [o17x6149])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0097 : Tree := (.leaf [o17x5302])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0098 : Tree := (.leaf [o17x6149])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0099 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0100 : Tree := (.split [o17x5246,o17x6196,o17x6117,o17x6201]
    q17x11f1_part_0096 q17x11f1_part_0097 q17x11f1_part_0098 q17x11f1_part_0099)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0101 : Tree := (.split [o17x6143,
   o17x5231, o17x6109, o17x5214, o17x5250, o17x6166, o17x5282, o17x6190, o17x6191, o17x5283,
   o17x5284, o17x6192, o17x5243, o17x6193, o17x5309, o17x6136, o17x6194, o17x5244, o17x6195,
   o17x5245, o17x6161] q17x11f1_part_0085 q17x11f1_part_0090 q17x11f1_part_0095 q17x11f1_part_0100)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0102 : Tree := (.leaf [o17x5295, o17x6200, o17x6109,
    o17x5214, o17x6198, o17x5306])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0103 : Tree := (.leaf
    [o17x5295,o17x6200,o17x6198,o17x5306,o17x6113,o17x5217])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0104 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0105 : Tree := (.leaf [o17x5306])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0106 : Tree := (.leaf [o17x6101])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0107 : Tree := (.leaf [o17x5306])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0108 : Tree := (.split
    [o17x5295,o17x6109,o17x6198,o17x6210,o17x5217,o17x6211] q17x11f1_part_0104 q17x11f1_part_0105
    q17x11f1_part_0106 q17x11f1_part_0107)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0110 : Tree := (.leaf [o17x6198])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0111 : Tree := (.leaf [o17x6198])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0112 : Tree := (.leaf [o17x5435])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0113 : Tree := (.split
    [o17x6200,o17x5214,o17x5306,o17x5194,o17x6113,o17x5265] q17x11f1_part_0109 q17x11f1_part_0110
    q17x11f1_part_0111 q17x11f1_part_0112)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0114 : Tree := (.split [o17x5234, o17x6145, o17x5282,
    o17x6190, o17x5232, o17x6202, o17x5298, o17x5293,
   o17x6112, o17x5299, o17x6203, o17x5216, o17x6204, o17x5294, o17x6153, o17x6205, o17x5262,
   o17x6199, o17x5241, o17x5509, o17x6148, o17x6169, o17x5251, o17x5302, o17x6193, o17x6117,
   o17x5309, o17x5396, o17x6206, o17x6207, o17x6208, o17x6209, o17x6179, o17x5417, o17x5304]
    q17x11f1_part_0102 q17x11f1_part_0103 q17x11f1_part_0108 q17x11f1_part_0113)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0115 : Tree := (.leaf [o17x5231, o17x6191, o17x6214])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0116 : Tree := (.leaf [o17x6215,o17x5296,o17x6117])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0117 : Tree := (.leaf [o17x6216,o17x6214,o17x5311,o17x6217])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0118 : Tree := (.leaf [o17x5231,o17x5284,o17x6117])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0119 : Tree := (.split [o17x6143,
   o17x6203, o17x6204, o17x6210, o17x6136] q17x11f1_part_0115 q17x11f1_part_0116 q17x11f1_part_0117
    q17x11f1_part_0118)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0120 : Tree := (.leaf [o17x6204])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0121 : Tree := (.leaf [o17x6204,o17x6101])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0123 : Tree := (.leaf [o17x6204])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0124 : Tree := (.split [o17x5234, o17x6202, o17x6215,
    o17x6153, o17x5509, o17x5296, o17x6117, o17x6136,
   o17x6208, o17x6218] q17x11f1_part_0120 q17x11f1_part_0121 q17x11f1_part_0122 q17x11f1_part_0123)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0125 : Tree := (.leaf [o17x6143,
   o17x6216])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0126 : Tree := (.leaf [o17x6136])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0127 : Tree := (.leaf [o17x6143,o17x5436])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0128 : Tree := (.leaf [o17x6143,o17x6203,o17x6204])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0129 : Tree := (.split [o17x6215, o17x6210, o17x6219,
    o17x5311, o17x6217, o17x5441, o17x6208] q17x11f1_part_0125 q17x11f1_part_0126 q17x11f1_part_0127
    q17x11f1_part_0128)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0134 : Tree := (.split [o17x5234, o17x6202, o17x6203,
    o17x6204, o17x6215, o17x5296, o17x6117, o17x6136,
   o17x6208] q17x11f1_part_0130 q17x11f1_part_0131 q17x11f1_part_0132 q17x11f1_part_0133)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0135 : Tree := (.split [o17x5295, o17x5263, o17x6109,
    o17x5250, o17x6166, o17x6145, o17x6190, o17x5293,
   o17x6198, o17x5299, o17x6205, o17x5262, o17x6212, o17x6199, o17x5217, o17x5252, o17x6172,
   o17x5302, o17x6213, o17x6211, o17x5288, o17x5304, o17x5310, o17x6161] q17x11f1_part_0119
    q17x11f1_part_0124 q17x11f1_part_0129 q17x11f1_part_0134)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0136 : Tree := (.leaf [o17x6143, o17x5283, o17x5195])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0137 : Tree := (.leaf [o17x5300,o17x6222,o17x5302])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0138 : Tree := (.leaf [o17x6143,o17x6192,o17x5302])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0139 : Tree := (.leaf [o17x5197,o17x5195,o17x6223,o17x5444])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0140 : Tree := (.split [o17x5231,
   o17x5293, o17x5299, o17x5194, o17x5244] q17x11f1_part_0136 q17x11f1_part_0137 q17x11f1_part_0138
    q17x11f1_part_0139)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0141 : Tree := (.leaf [o17x5299])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0142 : Tree := (.leaf [o17x5299,o17x5435])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0143 : Tree := (.leaf [o17x5299])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0145 : Tree := (.split [o17x6145, o17x5298, o17x5300,
    o17x5262, o17x6199, o17x6222, o17x5302, o17x5244,
   o17x5417, o17x5208] q17x11f1_part_0141 q17x11f1_part_0142 q17x11f1_part_0143 q17x11f1_part_0144)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0147 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0149 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0150 : Tree := (.split [o17x6145, o17x5298, o17x5293,
    o17x5299, o17x5300, o17x6222, o17x5302, o17x5244,
   o17x5417] q17x11f1_part_0146 q17x11f1_part_0147 q17x11f1_part_0148 q17x11f1_part_0149)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0151 : Tree := (.leaf [o17x5231,
   o17x5197])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0152 : Tree := (.leaf [o17x5244])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0153 : Tree := (.leaf [o17x5231,o17x5293,o17x5299])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0154 : Tree := (.leaf [o17x5231,o17x6225])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0155 : Tree := (.split [o17x5300, o17x5194, o17x5414,
    o17x6223, o17x5444, o17x6224, o17x5417] q17x11f1_part_0151 q17x11f1_part_0152 q17x11f1_part_0153
    q17x11f1_part_0154)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0156 : Tree := (.split [o17x6200, o17x6180, o17x5214,
    o17x5250, o17x6166, o17x5234, o17x5282, o17x6203,
   o17x6204, o17x5306, o17x5294, o17x6153, o17x5211, o17x6113, o17x5509, o17x5314, o17x5265,
   o17x6197, o17x5308, o17x6117, o17x6220, o17x6221, o17x6207, o17x5245] q17x11f1_part_0140
    q17x11f1_part_0145 q17x11f1_part_0150 q17x11f1_part_0155)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0157 : Tree := (.split [o17x5264, o17x6168, o17x6170,
    o17x5249, o17x6155, o17x5238, o17x6176, o17x5268,
   o17x6167, o17x6181, o17x6156, o17x5270, o17x5240, o17x5271, o17x6182, o17x5272, o17x6183,
   o17x6114, o17x5483, o17x5273, o17x6184, o17x5253, o17x5274, o17x6185, o17x6186, o17x6187,
   o17x6188, o17x6160, o17x5277, o17x5278, o17x5279, o17x6189, o17x5281] q17x11f1_part_0101
    q17x11f1_part_0114 q17x11f1_part_0135 q17x11f1_part_0156)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0158 : Tree := (.leaf [o17x5145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0159 : Tree := (.leaf [o17x6166])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0160 : Tree := (.leaf [o17x6166,o17x5145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0161 : Tree := (.leaf [o17x5145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0162 : Tree := (.split [o17x6032, o17x6232, o17x5358,
    o17x5136] q17x11f1_part_0158 q17x11f1_part_0159 q17x11f1_part_0160 q17x11f1_part_0161)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0163 : Tree := (.leaf [o17x6168,o17x6166])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0164 : Tree := (.leaf [o17x5145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0165 : Tree := (.leaf [o17x6190])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0166 : Tree := (.leaf [o17x5145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0167 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0168 : Tree := (.split [o17x6232,o17x6166,o17x5358,o17x6160]
    q17x11f1_part_0164 q17x11f1_part_0165 q17x11f1_part_0166 q17x11f1_part_0167)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0170 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0171 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0172 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0173 : Tree := (.split [o17x5214,o17x6166,o17x5358,o17x5273]
    q17x11f1_part_0169 q17x11f1_part_0170 q17x11f1_part_0171 q17x11f1_part_0172)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0174 : Tree := (.split [o17x6174, o17x5264, o17x5254,
    o17x6036, o17x5213,
   o17x6151, o17x5232, o17x6173, o17x5397, o17x6130, o17x6229, o17x5325, o17x6131, o17x6181,
   o17x6214, o17x5262, o17x6230, o17x6114, o17x5235, o17x5327, o17x5379, o17x6136, o17x6175,
   o17x6231, o17x6124] q17x11f1_part_0162 q17x11f1_part_0163 q17x11f1_part_0168 q17x11f1_part_0173)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0175 : Tree := (.leaf [o17x6174,
   o17x5213, o17x6151, o17x6233])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0176 : Tree := (.leaf [o17x6174])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0177 : Tree := (.leaf [o17x6174])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0178 : Tree := (.leaf [o17x6174])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0179 : Tree := (.leaf [o17x6215,o17x6214])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0180 : Tree := (.split
    [o17x6151,o17x6198,o17x6156,o17x6233,o17x5441] q17x11f1_part_0176 q17x11f1_part_0177
    q17x11f1_part_0178 q17x11f1_part_0179)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0181 : Tree := (.leaf [o17x6174,o17x6151,o17x6233,o17x6234])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0182 : Tree := (.leaf [o17x5213,o17x6233])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0183 : Tree := (.leaf [o17x6217])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0184 : Tree := (.leaf [o17x6174,o17x6233])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0185 : Tree := (.leaf [o17x6195])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0186 : Tree := (.split [o17x5231,o17x5406,o17x6214]
    q17x11f1_part_0182 q17x11f1_part_0183 q17x11f1_part_0184 q17x11f1_part_0185)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0187 : Tree := (.split [o17x5264, o17x6168, o17x6170,
    o17x5249, o17x6109, o17x5250, o17x6166, o17x6190,
   o17x5293, o17x6210, o17x5262, o17x5272, o17x6114, o17x5483, o17x5335, o17x5273, o17x6172,
   o17x5302, o17x5311, o17x6160, o17x5332, o17x5279, o17x6189, o17x5281] q17x11f1_part_0175
    q17x11f1_part_0180 q17x11f1_part_0181 q17x11f1_part_0186)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0188 : Tree := (.leaf [o17x6124])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0189 : Tree := (.leaf [o17x5249])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0190 : Tree := (.leaf [o17x6235])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0191 : Tree := (.leaf [o17x5249])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0192 : Tree := (.split [o17x5254, o17x6114]
    q17x11f1_part_0188 q17x11f1_part_0189 q17x11f1_part_0190 q17x11f1_part_0191)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0193 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0194 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0195 : Tree := (.leaf [o17x5357])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0196 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0197 : Tree := (.split [o17x5249,o17x5250]
    q17x11f1_part_0193 q17x11f1_part_0194 q17x11f1_part_0195 q17x11f1_part_0196)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0198 : Tree := (.leaf [o17x5249,o17x5250,o17x5357])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0199 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0200 : Tree := (.split [o17x6174, o17x5264, o17x6036,
    o17x5213, o17x6109, o17x6232, o17x6166, o17x6151,
   o17x6190, o17x5232, o17x6173, o17x5397, o17x6130, o17x6131, o17x6214, o17x5262, o17x6233,
   o17x5333, o17x6172, o17x5379, o17x6136, o17x6175, o17x6160, o17x6231, o17x5381]
    q17x11f1_part_0192 q17x11f1_part_0197 q17x11f1_part_0198 q17x11f1_part_0199)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0201 : Tree := (.leaf [o17x5254, o17x6135])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0202 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0203 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0204 : Tree := (.leaf [o17x6154,o17x6135])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0205 : Tree := (.split [o17x6036, o17x5213, o17x6214,
    o17x6237] q17x11f1_part_0201 q17x11f1_part_0202 q17x11f1_part_0203 q17x11f1_part_0204)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0206 : Tree := (.leaf [o17x5215,o17x6154])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0207 : Tree := (.leaf [o17x6191])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0208 : Tree := (.leaf [o17x6151])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0209 : Tree := (.leaf [o17x5246,o17x6191])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0210 : Tree := (.split [o17x5264,o17x6214,o17x6195,o17x6237]
    q17x11f1_part_0206 q17x11f1_part_0207 q17x11f1_part_0208 q17x11f1_part_0209)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0211 : Tree := (.leaf
    [o17x6174,o17x5264,o17x6151,o17x6214,o17x6233])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0212 : Tree := (.leaf [o17x5234])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0213 : Tree := (.leaf [o17x5284])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0214 : Tree := (.leaf [o17x6214])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0215 : Tree := (.leaf [o17x5234])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0216 : Tree := (.split [o17x5264,o17x5246,o17x5213,o17x6154]
    q17x11f1_part_0212 q17x11f1_part_0213 q17x11f1_part_0214 q17x11f1_part_0215)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0217 : Tree := (.split [o17x6168, o17x5231, o17x6170,
    o17x5249, o17x6109, o17x5214, o17x5250, o17x6166,
   o17x6190, o17x5406, o17x6156, o17x6114, o17x5273, o17x6236, o17x6172, o17x5302, o17x6136,
   o17x5336, o17x5340, o17x6189, o17x5459] q17x11f1_part_0205 q17x11f1_part_0210 q17x11f1_part_0211
    q17x11f1_part_0216)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0218 : Tree := (.split [o17x6143, o17x5295, o17x5248,
    o17x6149, o17x5263, o17x6145, o17x6216, o17x6155,
   o17x6176, o17x6167, o17x6212, o17x5242, o17x5258, o17x5243, o17x6169, o17x5259, o17x6226,
   o17x5319, o17x6211, o17x5320, o17x6194, o17x5396, o17x5432, o17x6227, o17x5380, o17x5461,
   o17x5475, o17x6139, o17x5288, o17x5400, o17x5277, o17x5322, o17x5260, o17x5289, o17x5487,
   o17x6161, o17x6228, o17x6126] q17x11f1_part_0174 q17x11f1_part_0187 q17x11f1_part_0200
    q17x11f1_part_0217)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0219 : Tree := (.leaf [o17x6041])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0220 : Tree := (.leaf [o17x5250])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0221 : Tree := (.leaf [o17x6041])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0222 : Tree := (.leaf [o17x5250,o17x6041])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0223 : Tree := (.split [o17x5355, o17x5351, o17x6249,
    o17x6056] q17x11f1_part_0219 q17x11f1_part_0220 q17x11f1_part_0221 q17x11f1_part_0222)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0224 : Tree := (.leaf [o17x5264,o17x5250])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0226 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0227 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0228 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0229 : Tree := (.split [o17x6109,o17x5250,o17x6249,o17x6183]
    q17x11f1_part_0225 q17x11f1_part_0226 q17x11f1_part_0227 q17x11f1_part_0228)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0230 : Tree := (.leaf [o17x6041])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0231 : Tree := (.leaf [o17x5282])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0232 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0233 : Tree := (.leaf [o17x6041])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0234 : Tree := (.split [o17x5351,o17x5250,o17x6249,o17x5278]
    q17x11f1_part_0230 q17x11f1_part_0231 q17x11f1_part_0232 q17x11f1_part_0233)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0235 : Tree := (.split [o17x5236, o17x6168, o17x6144,
    o17x5105, o17x6110,
   o17x5346, o17x6152, o17x5347, o17x6246, o17x5257, o17x6229, o17x5325, o17x5348, o17x6153,
   o17x5270, o17x5195, o17x5271, o17x5266, o17x6147, o17x6247, o17x6248, o17x5244, o17x5202,
   o17x5350, o17x5219] q17x11f1_part_0223 q17x11f1_part_0224 q17x11f1_part_0229 q17x11f1_part_0234)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0236 : Tree := (.leaf [o17x5236,
   o17x6110, o17x5346, o17x5237])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0237 : Tree := (.leaf [o17x5236])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0238 : Tree := (.leaf [o17x5236])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0239 : Tree := (.leaf [o17x5300,o17x5195])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0240 : Tree := (.leaf [o17x5236])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0241 : Tree := (.split
    [o17x5346,o17x5306,o17x5240,o17x5237,o17x6224] q17x11f1_part_0237 q17x11f1_part_0238
    q17x11f1_part_0239 q17x11f1_part_0240)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0242 : Tree := (.leaf [o17x6110,o17x5237])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0243 : Tree := (.leaf [o17x5444])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0244 : Tree := (.leaf [o17x6194])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0245 : Tree := (.leaf [o17x5236,o17x5237])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0246 : Tree := (.split [o17x6143,o17x6196,o17x5195]
    q17x11f1_part_0242 q17x11f1_part_0243 q17x11f1_part_0244 q17x11f1_part_0245)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0247 : Tree := (.leaf [o17x5236,o17x5346,o17x5237,o17x5446])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0248 : Tree := (.split [o17x5264, o17x6168, o17x6170,
    o17x5249, o17x5214, o17x5250, o17x6166, o17x5282,
   o17x6203, o17x6153, o17x5194, o17x5271, o17x6182, o17x6250, o17x6183, o17x6184, o17x6223,
   o17x5308, o17x6117, o17x6251, o17x6187, o17x5278, o17x6189, o17x5281] q17x11f1_part_0236
    q17x11f1_part_0241 q17x11f1_part_0246 q17x11f1_part_0247)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0249 : Tree := (.leaf [o17x6144, o17x5421])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0250 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0251 : Tree := (.leaf [o17x5239,o17x5421])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0252 : Tree := (.leaf [o17x6168])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0253 : Tree := (.split [o17x5105, o17x6110, o17x5195,
    o17x6253] q17x11f1_part_0249 q17x11f1_part_0250 q17x11f1_part_0251 q17x11f1_part_0252)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0254 : Tree := (.leaf [o17x6111,o17x5239])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0255 : Tree := (.leaf [o17x5283])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0256 : Tree := (.leaf [o17x6149,o17x5283])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0257 : Tree := (.leaf [o17x5346])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0258 : Tree := (.split [o17x6168,o17x5195,o17x6194,o17x6253]
    q17x11f1_part_0254 q17x11f1_part_0255 q17x11f1_part_0256 q17x11f1_part_0257)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0259 : Tree := (.leaf [o17x6145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0260 : Tree := (.leaf [o17x6192])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0261 : Tree := (.leaf [o17x6145])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0262 : Tree := (.leaf [o17x5195])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0263 : Tree := (.split [o17x6168,o17x6149,o17x6110,o17x5239]
    q17x11f1_part_0259 q17x11f1_part_0260 q17x11f1_part_0261 q17x11f1_part_0262)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0264 : Tree := (.leaf
    [o17x5236,o17x6168,o17x5346,o17x5195,o17x5237])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0265 : Tree := (.split [o17x5264, o17x6143, o17x6170,
    o17x5249, o17x6109, o17x5214, o17x5250, o17x6166,
   o17x5282, o17x6196, o17x5240, o17x5271, o17x6183, o17x5285, o17x5308, o17x6117, o17x5244,
   o17x6252, o17x6121, o17x5281, o17x6162] q17x11f1_part_0253 q17x11f1_part_0258 q17x11f1_part_0263
    q17x11f1_part_0264)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0266 : Tree := (.leaf [o17x5219])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0267 : Tree := (.leaf [o17x6170])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0268 : Tree := (.leaf [o17x6170])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0269 : Tree := (.leaf [o17x5452])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0270 : Tree := (.split [o17x6144, o17x5271]
    q17x11f1_part_0266 q17x11f1_part_0267 q17x11f1_part_0268 q17x11f1_part_0269)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0271 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0272 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0273 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0274 : Tree := (.leaf [o17x6256])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0275 : Tree := (.split [o17x6170,o17x6166]
    q17x11f1_part_0271 q17x11f1_part_0272 q17x11f1_part_0273 q17x11f1_part_0274)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0276 : Tree := (.leaf [o17x5264])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0277 : Tree := (.leaf [o17x6170,o17x6166,o17x6256])
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0278 : Tree := (.split [o17x5236, o17x6168, o17x5105,
    o17x5351, o17x6110, o17x5214, o17x5250, o17x5346,
   o17x5282, o17x6152, o17x5347, o17x6246, o17x5257, o17x5348, o17x6153, o17x5195, o17x5237,
   o17x6254, o17x5308, o17x6248, o17x5244, o17x5202, o17x5278, o17x5350, o17x6255]
    q17x11f1_part_0270 q17x11f1_part_0275 q17x11f1_part_0276 q17x11f1_part_0277)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0279 : Tree := (.split [o17x6165, o17x5231, o17x6200,
    o17x5246, o17x6180, o17x5234, o17x5197, o17x5238,
   o17x5268, o17x5269, o17x5211, o17x6238, o17x6158, o17x5341, o17x6159, o17x5313, o17x5251,
   o17x5265, o17x6116, o17x6239, o17x6220, o17x5228, o17x6094, o17x6201, o17x6188, o17x6240,
   o17x6241, o17x6138, o17x6195, o17x6179, o17x6242, o17x6243, o17x6244, o17x6245, o17x5344,
   o17x5245, o17x5345, o17x5223] q17x11f1_part_0235 q17x11f1_part_0248 q17x11f1_part_0265
    q17x11f1_part_0278)
/-- Generated certificate helper. -/
noncomputable def q17x11f1_part_0280 : Tree := (.split [] q17x11f1_part_0084
    q17x11f1_part_0157 q17x11f1_part_0218 q17x11f1_part_0279)

/-- Generated certificate tree. -/
noncomputable def q17x11f1 : Tree := q17x11f1_part_0280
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
