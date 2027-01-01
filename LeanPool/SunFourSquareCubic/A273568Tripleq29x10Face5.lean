/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x10 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x10f5` for the tripleq29x10face5 case. -/
noncomputable def q29x10f5_part_0000 : Tree := (.leaf [o29x5092, o29x8946, o29x8989,
    o29x9010])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0001 : Tree := (.leaf [o29x5365,o29x8946,o29x9036,o29x9010])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0002 : Tree := (.leaf [o29x5092,o29x9340,o29x5436])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0003 : Tree := (.leaf [o29x5092,o29x9010])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0004 : Tree := (.leaf [o29x5365,o29x9010])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0005 : Tree := (.leaf [o29x5092,o29x5436])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0006 : Tree := (.leaf [o29x5310,o29x5328,o29x9327])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0007 : Tree := (.split
    [o29x9340,o29x9101,o29x9027,o29x9357,o29x5459] q29x10f5_part_0003 q29x10f5_part_0004
    q29x10f5_part_0005 q29x10f5_part_0006)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0008 : Tree := (.split [o29x9197, o29x5203,
    o29x5817, o29x9311, o29x9077, o29x9203, o29x8986, o29x9330, o29x8941, o29x8942, o29x5363,
    o29x8998, o29x9215, o29x5815, o29x9087, o29x9025, o29x9102, o29x5390, o29x5384, o29x9412,
    o29x9147, o29x5112, o29x5324, o29x5033, o29x5155, o29x6141, o29x6142, o29x9051, o29x5391,
    o29x9455, o29x5308, o29x5900, o29x6159, o29x9139, o29x8974, o29x9696, o29x9280, o29x9105]
    q29x10f5_part_0000 q29x10f5_part_0001 q29x10f5_part_0002 q29x10f5_part_0007)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0009 : Tree := (.leaf [o29x5365])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0013 : Tree := (.split [o29x9197, o29x5235, o29x9311,
   o29x5237, o29x9330, o29x5149, o29x8998, o29x9130, o29x5155, o29x9182, o29x5156, o29x9036]
    q29x10f5_part_0009 q29x10f5_part_0010 q29x10f5_part_0011 q29x10f5_part_0012)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0014 : Tree := (.leaf [o29x5383,
   o29x9168])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0015 : Tree := (.leaf [o29x9651,o29x9097,o29x9354])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0016 : Tree := (.leaf [o29x9197,o29x9330,o29x9354])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0017 : Tree := (.leaf [o29x9197,o29x9330,o29x9354])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0018 : Tree := (.split [o29x5235, o29x9017, o29x9329,
    o29x9311, o29x5237, o29x5346, o29x5101, o29x9071,
   o29x8945, o29x5149, o29x6068, o29x8990, o29x9130, o29x5156, o29x5217] q29x10f5_part_0014
    q29x10f5_part_0015 q29x10f5_part_0016 q29x10f5_part_0017)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0019 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0020 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0021 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0022 : Tree := (.leaf [o29x5235,o29x9354])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0023 : Tree := (.split [o29x9197, o29x9340, o29x9311,
    o29x5237, o29x9330, o29x8941, o29x9071, o29x9412,
   o29x4993, o29x9139, o29x9696, o29x9280] q29x10f5_part_0019 q29x10f5_part_0020 q29x10f5_part_0021
    q29x10f5_part_0022)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0024 : Tree := (.leaf [o29x9017, o29x9340, o29x9130])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0025 : Tree := (.leaf [o29x9017,o29x5217])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0026 : Tree := (.leaf [o29x9340,o29x9130,o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0027 : Tree := (.leaf [o29x9017,o29x9340,o29x9648])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0028 : Tree := (.split [o29x9197, o29x5235, o29x9311,
    o29x5237, o29x9330, o29x9071, o29x6068, o29x9612,
   o29x9354] q29x10f5_part_0024 q29x10f5_part_0025 q29x10f5_part_0026 q29x10f5_part_0027)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0029 : Tree := (.split [o29x5203, o29x5817, o29x9077,
    o29x9069, o29x9203, o29x8986, o29x9101, o29x9107,
   o29x5310, o29x5318, o29x5838, o29x5267, o29x5363, o29x5103, o29x9215, o29x9144, o29x8946,
   o29x9098, o29x9087, o29x9025, o29x9027, o29x5384, o29x5088, o29x9129, o29x5112, o29x5324,
   o29x9029, o29x5248, o29x5185, o29x6189, o29x9655, o29x5182, o29x9194, o29x9341, o29x9033,
   o29x6151, o29x9196, o29x9422, o29x5231, o29x5328, o29x5308, o29x5459, o29x5900, o29x5919,
   o29x6159, o29x9406, o29x8974, o29x9105, o29x9092] q29x10f5_part_0013 q29x10f5_part_0018
    q29x10f5_part_0023 q29x10f5_part_0028)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0030 : Tree := (.leaf [o29x5436])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0031 : Tree := (.leaf [o29x5436])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0032 : Tree := (.leaf [o29x5436])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0033 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0034 : Tree := (.split [o29x5324, o29x5926, o29x9696]
    q29x10f5_part_0030 q29x10f5_part_0031 q29x10f5_part_0032 q29x10f5_part_0033)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0035 : Tree := (.leaf [o29x5926])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0037 : Tree := (.leaf [o29x5926])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0038 : Tree := (.leaf [o29x5926])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0039 : Tree := (.split [o29x5324,o29x9696]
    q29x10f5_part_0035 q29x10f5_part_0036 q29x10f5_part_0037 q29x10f5_part_0038)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0040 : Tree := (.leaf [o29x5324,o29x9696])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0041 : Tree := (.leaf [o29x5324,o29x9696])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0042 : Tree := (.leaf [o29x9440])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0043 : Tree := (.leaf [o29x9440,o29x6152])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0044 : Tree := (.split [o29x9273] q29x10f5_part_0040
    q29x10f5_part_0041 q29x10f5_part_0042 q29x10f5_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0045 : Tree := (.leaf [o29x9696])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0046 : Tree := (.leaf [o29x9696])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0049 : Tree := (.split [o29x5926,o29x6152]
    q29x10f5_part_0045 q29x10f5_part_0046 q29x10f5_part_0047 q29x10f5_part_0048)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0050 : Tree := (.split [o29x9197, o29x5203, o29x5092,
    o29x5817, o29x9340, o29x5842, o29x9077, o29x9203,
   o29x9330, o29x9412, o29x9129, o29x9388, o29x4993, o29x5878, o29x9416, o29x9105, o29x9446,
   o29x5051] q29x10f5_part_0034 q29x10f5_part_0039 q29x10f5_part_0044 q29x10f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0051 : Tree := (.leaf [o29x8986, o29x8941, o29x9327])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0052 : Tree := (.leaf [o29x5237,o29x8986,o29x8941])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0053 : Tree := (.leaf [o29x8941,o29x5843,o29x9327])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0054 : Tree := (.leaf [o29x8986,o29x6011])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0055 : Tree := (.split [o29x5203, o29x5817, o29x8946,
    o29x9098, o29x9412, o29x5459, o29x9337,
   o29x9696, o29x9280, o29x9105, o29x5051] q29x10f5_part_0051 q29x10f5_part_0052 q29x10f5_part_0053
    q29x10f5_part_0054)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0056 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0057 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0058 : Tree := (.leaf [o29x5494,o29x5781,o29x9456])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0059 : Tree := (.leaf [o29x5494])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0060 : Tree := (.split [o29x5203, o29x5817, o29x5237,
    o29x5452, o29x8986, o29x5459, o29x6011, o29x9105] q29x10f5_part_0056 q29x10f5_part_0057
    q29x10f5_part_0058 q29x10f5_part_0059)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0061 : Tree := (.leaf [o29x5092, o29x5926, o29x9696])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0062 : Tree := (.leaf [o29x6011])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0063 : Tree := (.leaf [o29x5092,o29x5820,o29x5926])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0064 : Tree := (.leaf [o29x9331,o29x5494,o29x5926])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0065 : Tree := (.split [o29x5203, o29x5817, o29x9609,
    o29x5843, o29x9098, o29x5781, o29x5459, o29x9337,
   o29x5531, o29x9456] q29x10f5_part_0061 q29x10f5_part_0062 q29x10f5_part_0063 q29x10f5_part_0064)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0066 : Tree := (.leaf [o29x5817, o29x5237, o29x5781])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0067 : Tree := (.leaf [o29x5464])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0068 : Tree := (.leaf [o29x9275,o29x9331])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0069 : Tree := (.leaf [o29x5632,o29x9275])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0070 : Tree := (.split [o29x5203, o29x5452, o29x5843,
    o29x9300, o29x5494, o29x9321, o29x9570, o29x5568,
   o29x5462, o29x5459, o29x6011, o29x9456, o29x9684] q29x10f5_part_0066 q29x10f5_part_0067
    q29x10f5_part_0068 q29x10f5_part_0069)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0071 : Tree := (.split [o29x9197, o29x9340, o29x9311,
    o29x9077, o29x9203, o29x9330, o29x9314, o29x9101,
   o29x5310, o29x5319, o29x9071, o29x5383, o29x5363, o29x9432, o29x9650, o29x9027, o29x9418,
   o29x5384, o29x9357, o29x9303, o29x5293, o29x9555, o29x9194, o29x9349, o29x5156, o29x9195,
   o29x5526, o29x5094, o29x5931, o29x5328, o29x6159, o29x9090, o29x8974, o29x6162, o29x6152,
   o29x9610] q29x10f5_part_0055 q29x10f5_part_0060 q29x10f5_part_0065 q29x10f5_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0072 : Tree := (.split [o29x5929, o29x5207, o29x5309,
    o29x9193, o29x9158, o29x9604, o29x9213,
    o29x5367, o29x5320, o29x9616, o29x9082, o29x5278, o29x5106, o29x5337, o29x5814, o29x9007,
    o29x9008, o29x9204, o29x6018, o29x9128, o29x9176, o29x5654, o29x9073, o29x9161, o29x5894,
    o29x9348, o29x9162, o29x9178, o29x6132, o29x9559, o29x9031, o29x9605, o29x9324, o29x9490,
    o29x9636, o29x5392, o29x6134, o29x5253, o29x9606, o29x5896, o29x5394, o29x5933, o29x9002,
    o29x5386, o29x9039, o29x5184, o29x6136, o29x9179, o29x9189, o29x9443, o29x6138, o29x9212,
    o29x9180, o29x5935, o29x9045, o29x5265, o29x9094, o29x9081] q29x10f5_part_0008
    q29x10f5_part_0029 q29x10f5_part_0050 q29x10f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0073 : Tree := (.leaf [o29x5976, o29x9130, o29x5217])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0074 : Tree := (.leaf [o29x5976,o29x9553,o29x5462])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0075 : Tree := (.leaf [o29x9330])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0076 : Tree := (.leaf [o29x9330,o29x9553,o29x5462,o29x9648])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0077 : Tree := (.split [o29x5203, o29x5101, o29x5367,
    o29x8945, o29x5149, o29x9023, o29x5278, o29x9651, o29x5933,
   o29x5156, o29x9045, o29x9354, o29x8977] q29x10f5_part_0073 q29x10f5_part_0074 q29x10f5_part_0075
    q29x10f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0078 : Tree := (.leaf [o29x5203,
   o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0079 : Tree := (.leaf [o29x5278,o29x9406])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0080 : Tree := (.leaf [o29x5207,o29x5184,o29x9406,o29x9354])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0081 : Tree := (.leaf [o29x5322,o29x9099])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0082 : Tree := (.split [o29x5316, o29x5302, o29x5147,
    o29x5101, o29x8945, o29x5976, o29x9119, o29x9023,
   o29x9553, o29x9651, o29x5462, o29x5166, o29x9179, o29x9045, o29x9648] q29x10f5_part_0078
    q29x10f5_part_0079 q29x10f5_part_0080 q29x10f5_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0083 : Tree := (.leaf [o29x9197, o29x5203, o29x9311])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0084 : Tree := (.leaf
    [o29x5147,o29x5101,o29x8945,o29x5149,o29x9023,o29x9651,o29x5462,o29x8977])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0085 : Tree := (.leaf [o29x9197,o29x5203,o29x9311])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0086 : Tree := (.leaf [o29x9197,o29x9311,o29x5147])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0087 : Tree := (.split [o29x5207, o29x9330, o29x5367,
    o29x5278, o29x9161, o29x5184, o29x5526, o29x9179,
   o29x9045, o29x9648, o29x9354] q29x10f5_part_0083 q29x10f5_part_0084 q29x10f5_part_0085
    q29x10f5_part_0086)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0088 : Tree := (.leaf [o29x5316, o29x5207, o29x5302,
    o29x5494])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0089 : Tree := (.leaf
    [o29x5316,o29x5302,o29x5494,o29x9099,o29x9472])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0090 : Tree := (.leaf
    [o29x5207,o29x5494,o29x9432,o29x5278,o29x9099,o29x9472])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0091 : Tree := (.leaf
    [o29x5316,o29x5302,o29x5494,o29x9099,o29x9472])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0092 : Tree := (.split [o29x9330, o29x5147, o29x5101,
    o29x5975, o29x9023, o29x9553, o29x5322, o29x5299,
   o29x9651, o29x5331, o29x5462, o29x5525, o29x5526, o29x5166, o29x9179, o29x9354]
    q29x10f5_part_0088 q29x10f5_part_0089 q29x10f5_part_0090 q29x10f5_part_0091)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0093 : Tree := (.split [o29x5235,
   o29x9017, o29x5929, o29x8939, o29x9193, o29x8985, o29x9069, o29x5237, o29x5298, o29x8986,
   o29x9158, o29x9000, o29x9101, o29x9107, o29x5187, o29x9144, o29x9616, o29x9082, o29x5106,
   o29x8990, o29x6042, o29x9650, o29x6069, o29x9103, o29x9008, o29x9027, o29x5088, o29x9204,
   o29x9029, o29x5036, o29x9543, o29x9031, o29x4988, o29x9422, o29x9729, o29x9039, o29x4992,
   o29x6149, o29x9646, o29x5932, o29x5275, o29x9044, o29x5222, o29x9094, o29x9081]
    q29x10f5_part_0077 q29x10f5_part_0082 q29x10f5_part_0087 q29x10f5_part_0092)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0094 : Tree := (.leaf [o29x9650, o29x9174, o29x9210])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0095 : Tree := (.leaf [o29x9709,o29x9174,o29x9210])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0096 : Tree := (.leaf [o29x5929,o29x9650])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0097 : Tree := (.leaf [o29x9709,o29x9210])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0098 : Tree := (.split [o29x9069, o29x5149, o29x5187,
    o29x9616, o29x9082, o29x8990, o29x9642, o29x9112,
   o29x5084, o29x9649, o29x5275] q29x10f5_part_0094 q29x10f5_part_0095 q29x10f5_part_0096
    q29x10f5_part_0097)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0099 : Tree := (.leaf [o29x5412, o29x9616, o29x9082,
    o29x9642, o29x5275])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0100 : Tree := (.leaf [o29x5632,o29x5412])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0101 : Tree := (.leaf [o29x5632])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0102 : Tree := (.leaf [o29x5632,o29x5412,o29x9522,o29x5512])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0103 : Tree := (.split [o29x9069, o29x5149, o29x8990,
    o29x5335, o29x9112, o29x5084, o29x5097, o29x9649,
   o29x9709, o29x9210] q29x10f5_part_0099 q29x10f5_part_0100 q29x10f5_part_0101 q29x10f5_part_0102)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0104 : Tree := (.leaf [o29x5929, o29x5526, o29x5275,
    o29x9354])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0105 : Tree := (.leaf [o29x5632,o29x5084])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0106 : Tree := (.leaf [o29x5632,o29x5929,o29x5647,o29x5526])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0107 : Tree := (.leaf [o29x5632,o29x5929,o29x5647])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0108 : Tree := (.split [o29x9193, o29x9069, o29x5187,
    o29x5494, o29x9616, o29x9082, o29x8990, o29x9112,
   o29x9649, o29x8970] q29x10f5_part_0104 q29x10f5_part_0105 q29x10f5_part_0106 q29x10f5_part_0107)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0109 : Tree := (.leaf [o29x9069])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0110 : Tree := (.leaf [o29x9298,o29x9069])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0111 : Tree := (.leaf [o29x9298,o29x9069])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0112 : Tree := (.leaf [o29x9298,o29x9069,o29x9100,o29x9685])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0113 : Tree := (.split [o29x5632, o29x5760, o29x5107,
    o29x5335, o29x9112, o29x5512, o29x5458, o29x9709] q29x10f5_part_0109 q29x10f5_part_0110
    q29x10f5_part_0111 q29x10f5_part_0112)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0114 : Tree := (.split [o29x5235, o29x9017, o29x5316,
    o29x5302, o29x8939, o29x8985, o29x5237, o29x9084,
   o29x5186, o29x8940, o29x9158, o29x9000, o29x9101, o29x5147, o29x9085, o29x9021, o29x5101,
   o29x5975, o29x9119, o29x9023, o29x5240, o29x9553, o29x6042, o29x5322, o29x6069, o29x5980,
   o29x9008, o29x9099, o29x5299, o29x9027, o29x5088, o29x9204, o29x6002, o29x5610, o29x9029,
   o29x5182, o29x9651, o29x5290, o29x9002, o29x5331, o29x5462, o29x9244, o29x9039, o29x5525,
   o29x4992, o29x9472, o29x6149, o29x9534, o29x9646, o29x9044, o29x5222, o29x9648, o29x5380]
    q29x10f5_part_0098 q29x10f5_part_0103 q29x10f5_part_0108 q29x10f5_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0115 : Tree := (.leaf [o29x9314])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0116 : Tree := (.leaf [o29x5222])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0117 : Tree := (.leaf [o29x9314])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0118 : Tree := (.leaf [o29x9314])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0119 : Tree := (.split [o29x9197,
   o29x8983, o29x9311, o29x9069, o29x5237, o29x8986, o29x9158, o29x5367, o29x5383, o29x5278,
   o29x9650, o29x9103, o29x9348, o29x5036, o29x5525, o29x9205, o29x9179, o29x5932]
    q29x10f5_part_0115 q29x10f5_part_0116 q29x10f5_part_0117 q29x10f5_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0120 : Tree := (.leaf [o29x9197, o29x5147,
   o29x5187, o29x9103, o29x9179])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0121 : Tree := (.leaf
    [o29x5316,o29x5302,o29x5147,o29x5187,o29x9103,o29x9244])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0122 : Tree := (.leaf [o29x9197,o29x9103,o29x9205,o29x9179])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0123 : Tree := (.leaf [o29x9197,o29x5636,o29x9205])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0124 : Tree := (.split [o29x5632, o29x8983, o29x9069,
    o29x8986, o29x9158, o29x5647, o29x5148, o29x5322,
   o29x9650, o29x5180, o29x9099, o29x9190, o29x5525, o29x5222] q29x10f5_part_0120 q29x10f5_part_0121
    q29x10f5_part_0122 q29x10f5_part_0123)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0125 : Tree := (.leaf [o29x5237, o29x5186, o29x5630,
    o29x9510])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0126 : Tree := (.leaf [o29x8983,o29x9069])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0127 : Tree := (.leaf [o29x9331,o29x5634,o29x9289,o29x5630])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0128 : Tree := (.leaf [o29x5186,o29x9331,o29x5634,o29x5630])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0129 : Tree := (.split [o29x9197, o29x5632, o29x5203,
    o29x9314, o29x5367, o29x5278, o29x9128, o29x9731,
   o29x9163, o29x9542, o29x9045] q29x10f5_part_0125 q29x10f5_part_0126 q29x10f5_part_0127
    q29x10f5_part_0128)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0130 : Tree := (.leaf [o29x8983, o29x5383, o29x5828])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0131 : Tree := (.leaf [o29x8983,o29x9298])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0132 : Tree := (.leaf [o29x5203,o29x8983])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0133 : Tree := (.leaf [o29x5203,o29x8983])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0134 : Tree := (.split [o29x9197, o29x5632, o29x9069,
    o29x5186, o29x5336, o29x9314, o29x5647, o29x5634,
   o29x5636, o29x5322, o29x5180, o29x9731, o29x9542, o29x6187, o29x9205, o29x9732, o29x9593,
   o29x5222, o29x9717] q29x10f5_part_0130 q29x10f5_part_0131 q29x10f5_part_0132 q29x10f5_part_0133)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0135 : Tree := (.split [o29x5464, o29x5929, o29x8939,
    o29x9193, o29x5452, o29x5298, o29x9330, o29x9101,
   o29x5494, o29x9144, o29x9616, o29x9082, o29x9432, o29x9025, o29x5814, o29x9007, o29x9008,
   o29x9027, o29x9357, o29x9204, o29x9303, o29x5154, o29x5293, o29x5597, o29x9150, o29x9543,
   o29x9465, o29x9031, o29x9039, o29x9730, o29x5526, o29x6011, o29x6149, o29x9212, o29x9534,
   o29x9646, o29x9684, o29x6166, o29x9446, o29x9094, o29x9081, o29x6164] q29x10f5_part_0119
    q29x10f5_part_0124 q29x10f5_part_0129 q29x10f5_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0136 : Tree := (.leaf [o29x5147, o29x9103,
   o29x5526])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0137 : Tree := (.leaf [o29x9298,o29x5147,o29x9685])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0138 : Tree := (.leaf [o29x9298,o29x5147,o29x9685])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0139 : Tree := (.leaf [o29x9298,o29x5147,o29x9685])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0140 : Tree := (.split [o29x5929, o29x8939,
   o29x9069, o29x9330, o29x9008, o29x5088, o29x9204, o29x4992] q29x10f5_part_0136 q29x10f5_part_0137
    q29x10f5_part_0138 q29x10f5_part_0139)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0141 : Tree := (.leaf [o29x5929, o29x8939, o29x5335])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0142 : Tree := (.leaf [o29x5445,o29x9100,o29x5335,o29x6000])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0143 : Tree := (.leaf [o29x5929,o29x5450])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0144 : Tree := (.leaf [o29x5445,o29x9100,o29x5335])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0145 : Tree := (.split [o29x9298, o29x5147, o29x5148,
    o29x5634, o29x5226, o29x5107, o29x9204, o29x6002,
   o29x9112, o29x9685, o29x4992, o29x9709] q29x10f5_part_0141 q29x10f5_part_0142 q29x10f5_part_0143
    q29x10f5_part_0144)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0146 : Tree := (.leaf [o29x8939, o29x9069, o29x4992])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0147 : Tree := (.leaf [o29x9069,o29x4992])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0148 : Tree := (.leaf [o29x9069,o29x5828,o29x6195])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0149 : Tree := (.leaf [o29x5148,o29x6195,o29x9734,o29x9489])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0150 : Tree := (.split [o29x5929, o29x9298, o29x9330,
    o29x5450, o29x5634, o29x9685, o29x9205, o29x9712] q29x10f5_part_0146 q29x10f5_part_0147
    q29x10f5_part_0148 q29x10f5_part_0149)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0151 : Tree := (.leaf [o29x5147, o29x4992])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0152 : Tree := (.leaf [o29x5147,o29x5107,o29x4992,o29x9489])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0153 : Tree := (.leaf [o29x4992,o29x9205,o29x9489])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0154 : Tree := (.leaf [o29x5487,o29x4992,o29x9489,o29x6032])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0155 : Tree := (.split [o29x5929, o29x9298, o29x5445,
    o29x5148, o29x5634, o29x5226, o29x6002, o29x9685,
   o29x9709, o29x9734] q29x10f5_part_0151 q29x10f5_part_0152 q29x10f5_part_0153 q29x10f5_part_0154)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0156 : Tree := (.split [o29x5632, o29x8983, o29x5316,
    o29x5302, o29x8985, o29x5452, o29x9084, o29x5186,
   o29x5336, o29x9000, o29x5647, o29x9021, o29x5636, o29x5760, o29x9119, o29x5494, o29x6021,
   o29x9048, o29x6042, o29x5322, o29x5180, o29x9716, o29x5558, o29x5299, o29x5154, o29x5610,
   o29x9556, o29x5564, o29x5909, o29x9532, o29x5458, o29x5525, o29x9448, o29x9472, o29x6011,
   o29x9122, o29x9733, o29x9646, o29x5222, o29x9446, o29x5380] q29x10f5_part_0140 q29x10f5_part_0145
    q29x10f5_part_0150 q29x10f5_part_0155)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0157 : Tree := (.split [o29x9329, o29x9338, o29x9077,
    o29x5317, o29x9096, o29x9070, o29x5310, o29x5318,
   o29x5267, o29x5319, o29x9071, o29x9022, o29x9078, o29x5843, o29x5239, o29x5103, o29x9024,
   o29x9006, o29x9087, o29x6154, o29x5306, o29x6068, o29x5369, o29x5337, o29x9127, o29x9093,
   o29x9418, o29x5384, o29x5153, o29x5880, o29x5324, o29x5456, o29x9612, o29x5915, o29x5391,
   o29x9162, o29x9178, o29x9349, o29x9570, o29x5641, o29x9088, o29x9561, o29x9485, o29x9535,
   o29x6171, o29x9605, o29x9550, o29x5621, o29x9195, o29x5328, o29x5459, o29x9506, o29x6159,
   o29x5159, o29x9090, o29x6043, o29x9091, o29x9172, o29x9105, o29x9092] q29x10f5_part_0093
    q29x10f5_part_0114 q29x10f5_part_0135 q29x10f5_part_0156)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0160 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0161 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0162 : Tree := (.split [o29x5817, o29x9158]
    q29x10f5_part_0158 q29x10f5_part_0159 q29x10f5_part_0160 q29x10f5_part_0161)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0163 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0164 : Tree := (.leaf [o29x6152])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0166 : Tree := (.leaf [o29x5630])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0167 : Tree := (.split [o29x5817,o29x9160]
    q29x10f5_part_0163 q29x10f5_part_0164 q29x10f5_part_0165 q29x10f5_part_0166)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0169 : Tree := (.leaf [o29x5630])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0170 : Tree := (.leaf [o29x5630])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0171 : Tree := (.leaf [o29x5630])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0172 : Tree := (.split [o29x5817,o29x9306]
    q29x10f5_part_0168 q29x10f5_part_0169 q29x10f5_part_0170 q29x10f5_part_0171)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0176 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0177 : Tree := (.split [o29x5630,o29x5782,o29x5501,o29x5580]
    q29x10f5_part_0173 q29x10f5_part_0174 q29x10f5_part_0175 q29x10f5_part_0176)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0178 : Tree := (.split [o29x9197, o29x5092, o29x5929,
   o29x9340, o29x5309, o29x9193, o29x9077, o29x9275, o29x9203, o29x9609, o29x8998, o29x9616,
   o29x9082, o29x5815, o29x5781, o29x6018, o29x9147, o29x5820, o29x5502, o29x5880, o29x9317,
   o29x5911, o29x5926, o29x9440] q29x10f5_part_0162 q29x10f5_part_0167 q29x10f5_part_0172
    q29x10f5_part_0177)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0179 : Tree := (.leaf [o29x5092, o29x9388])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0180 : Tree := (.leaf
    [o29x5817,o29x9098,o29x9162,o29x6159,o29x6152])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0181 : Tree := (.leaf [o29x5092,o29x5911,o29x9440])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0182 : Tree := (.leaf [o29x5092,o29x5911])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0183 : Tree := (.split [o29x5309, o29x9071, o29x9213,
   o29x9160, o29x8998, o29x9616, o29x5781, o29x9434, o29x9147, o29x9317, o29x9705, o29x8974,
   o29x5926] q29x10f5_part_0179 q29x10f5_part_0180 q29x10f5_part_0181 q29x10f5_part_0182)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0184 : Tree := (.leaf [o29x9213, o29x9434])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0185 : Tree := (.leaf [o29x5632,o29x9506])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0186 : Tree := (.leaf [o29x5365,o29x9434])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0187 : Tree := (.leaf [o29x5632,o29x9434,o29x9506])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0188 : Tree := (.split [o29x5309, o29x5452, o29x9070,
    o29x9071, o29x5634, o29x9160, o29x5324, o29x9731,
   o29x9570, o29x6159, o29x9180, o29x9705] q29x10f5_part_0184 q29x10f5_part_0185 q29x10f5_part_0186
    q29x10f5_part_0187)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0189 : Tree := (.leaf [o29x5309, o29x5781])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0190 : Tree := (.leaf [o29x5309,o29x5781])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0191 : Tree := (.leaf [o29x5543,o29x5781])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0192 : Tree := (.leaf [o29x5543,o29x9070,o29x5691,o29x9087])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0193 : Tree := (.split [o29x5092, o29x8998, o29x9536,
    o29x9616, o29x9317, o29x5930, o29x5911, o29x5926,
   o29x9356, o29x9440] q29x10f5_part_0189 q29x10f5_part_0190 q29x10f5_part_0191 q29x10f5_part_0192)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0194 : Tree := (.leaf [o29x5632, o29x8998, o29x5911,
    o29x9671])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0195 : Tree := (.leaf [o29x5632,o29x9345,o29x5636])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0196 : Tree := (.leaf
    [o29x5632,o29x5092,o29x5543,o29x9345,o29x5911])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0197 : Tree := (.leaf [o29x5632,o29x5543,o29x9345,o29x9322])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0198 : Tree := (.split [o29x5365, o29x9070, o29x5634,
    o29x9536, o29x9087, o29x9434, o29x5335, o29x9736,
   o29x9356] q29x10f5_part_0194 q29x10f5_part_0195 q29x10f5_part_0196 q29x10f5_part_0197)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0199 : Tree := (.split [o29x9197, o29x5929, o29x9340,
    o29x9193, o29x9077, o29x5317, o29x9275, o29x9203,
   o29x9609, o29x5310, o29x5494, o29x9432, o29x6154, o29x9430, o29x9027, o29x9418, o29x9128,
   o29x5630, o29x5502, o29x5880, o29x9319, o29x9612, o29x5641, o29x5156, o29x6011, o29x5580,
   o29x9212, o29x9045, o29x5312, o29x6162, o29x6164] q29x10f5_part_0183 q29x10f5_part_0188
    q29x10f5_part_0193 q29x10f5_part_0198)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0200 : Tree := (.leaf [o29x5817])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0201 : Tree := (.leaf [o29x5817])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0202 : Tree := (.leaf [o29x5817])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0203 : Tree := (.leaf [o29x9269,o29x9356])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0204 : Tree := (.split [o29x9197, o29x9077, o29x5781,
    o29x9435, o29x9612] q29x10f5_part_0200 q29x10f5_part_0201 q29x10f5_part_0202 q29x10f5_part_0203)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0205 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0207 : Tree := (.leaf [o29x5691])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0208 : Tree := (.leaf [o29x5691])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0209 : Tree := (.split
    [o29x9197,o29x5781,o29x9612,o29x9212,o29x9356] q29x10f5_part_0205 q29x10f5_part_0206
    q29x10f5_part_0207 q29x10f5_part_0208)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0210 : Tree := (.leaf [o29x5817])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0211 : Tree := (.leaf [o29x9082,o29x9612,o29x9356])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0212 : Tree := (.leaf [o29x9082,o29x9612])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0213 : Tree := (.leaf [o29x6177,o29x9356])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0214 : Tree := (.split
    [o29x9251,o29x9332,o29x5781,o29x9435,o29x9269] q29x10f5_part_0210 q29x10f5_part_0211
    q29x10f5_part_0212 q29x10f5_part_0213)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0215 : Tree := (.leaf [o29x5781,o29x9435,o29x9612])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0216 : Tree := (.leaf [o29x9087,o29x9612])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0217 : Tree := (.leaf [o29x9435])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0218 : Tree := (.leaf [o29x9087])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0219 : Tree := (.split [o29x5691,o29x9678,o29x6177,o29x9356]
    q29x10f5_part_0215 q29x10f5_part_0216 q29x10f5_part_0217 q29x10f5_part_0218)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0220 : Tree := (.split [o29x5092, o29x5929, o29x9340,
    o29x9193, o29x9069, o29x9275, o29x9302, o29x5543,
   o29x9313, o29x9609, o29x5346, o29x5363, o29x9358, o29x9315, o29x5552, o29x5670, o29x6050,
   o29x6154, o29x9430, o29x9434, o29x9147, o29x5819, o29x5630, o29x5782, o29x5501, o29x5502,
   o29x9157, o29x9319, o29x5888, o29x9673, o29x9683, o29x9427, o29x9438, o29x5358, o29x5577,
   o29x6184, o29x5930, o29x5156, o29x5876, o29x5580, o29x6052, o29x5911, o29x9718, o29x9440]
    q29x10f5_part_0204 q29x10f5_part_0209 q29x10f5_part_0214 q29x10f5_part_0219)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0221 : Tree := (.leaf [o29x5781])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0223 : Tree := (.leaf [o29x5781])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0225 : Tree := (.split [o29x5092, o29x5929,
   o29x9340, o29x9070, o29x9612, o29x5930, o29x5156, o29x5911, o29x9440] q29x10f5_part_0221
    q29x10f5_part_0222 q29x10f5_part_0223 q29x10f5_part_0224)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0226 : Tree := (.leaf [o29x5092,
   o29x5929, o29x9612])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0227 : Tree := (.leaf [o29x5929,o29x9430,o29x9612])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0228 : Tree := (.leaf [o29x5092,o29x5929,o29x9612])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0229 : Tree := (.leaf [o29x5092,o29x5324])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0230 : Tree := (.split [o29x5632, o29x9340, o29x9345,
    o29x9070, o29x5310, o29x5335, o29x9561] q29x10f5_part_0226 q29x10f5_part_0227 q29x10f5_part_0228
    q29x10f5_part_0229)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0231 : Tree := (.leaf [o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0232 : Tree := (.leaf [o29x9070,o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0233 : Tree := (.leaf [o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0234 : Tree := (.leaf [o29x9070,o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0235 : Tree := (.split
    [o29x5092,o29x5929,o29x9340,o29x5669,o29x5335,o29x5930,o29x5675] q29x10f5_part_0231
    q29x10f5_part_0232 q29x10f5_part_0233 q29x10f5_part_0234)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0236 : Tree := (.leaf [o29x5929, o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0237 : Tree := (.leaf [o29x5324])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0238 : Tree := (.leaf [o29x5929,o29x5770])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0239 : Tree := (.leaf [o29x5486,o29x5324,o29x5770])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0240 : Tree := (.split [o29x5632, o29x5092, o29x9070,
    o29x5310, o29x5669, o29x9536, o29x5335, o29x9561,
   o29x9544] q29x10f5_part_0236 q29x10f5_part_0237 q29x10f5_part_0238 q29x10f5_part_0239)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0241 : Tree := (.split [o29x9197, o29x5365, o29x9193,
    o29x5317, o29x9275, o29x5543, o29x5759, o29x5488,
   o29x9313, o29x9096, o29x9609, o29x5634, o29x9315, o29x5494, o29x5405, o29x5670, o29x9087,
   o29x6050, o29x9668, o29x9147, o29x5819, o29x5630, o29x5501, o29x5502, o29x9157, o29x5595,
   o29x9554, o29x9258, o29x9322, o29x9349, o29x5641, o29x9737, o29x5846, o29x9537, o29x6177,
   o29x5580, o29x9212, o29x6052, o29x9269, o29x9296, o29x9356] q29x10f5_part_0225 q29x10f5_part_0230
    q29x10f5_part_0235 q29x10f5_part_0240)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0242 : Tree := (.split [o29x5203, o29x9329, o29x9338,
    o29x5842, o29x9314, o29x9101, o29x9107, o29x5923,
   o29x5891, o29x9604, o29x9360, o29x5319, o29x5367, o29x9331, o29x5383, o29x5843, o29x9300,
   o29x9617, o29x9346, o29x5337, o29x9289, o29x5961, o29x9357, o29x9204, o29x9303, o29x9168,
   o29x9176, o29x9169, o29x9735, o29x9555, o29x9660, o29x9161, o29x5894, o29x9664, o29x9348,
   o29x5895, o29x6010, o29x9150, o29x9335, o29x5575, o29x6156, o29x9324, o29x5381, o29x5518,
   o29x5933, o29x5462, o29x9350, o29x5934, o29x6138, o29x5531, o29x9456, o29x9684, o29x5615,
   o29x9446, o29x9092, o29x9094, o29x9688, o29x9610] q29x10f5_part_0178 q29x10f5_part_0199
    q29x10f5_part_0220 q29x10f5_part_0241)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0243 : Tree := (.leaf [o29x8939, o29x9275, o29x5239,
   o29x5278])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0244 : Tree := (.leaf [o29x5309,o29x9345,o29x5239])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0245 : Tree := (.leaf
    [o29x9275,o29x9345,o29x5367,o29x5278,o29x9430,o29x9434,o29x9456])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0246 : Tree := (.leaf [o29x9275,o29x9345,o29x5239])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0247 : Tree := (.split [o29x9077, o29x9084, o29x9203,
    o29x9022,
   o29x9331, o29x5383, o29x5103, o29x9127, o29x9289, o29x9128, o29x9319, o29x9162, o29x9542,
   o29x5459, o29x9506, o29x6159, o29x6162, o29x9092] q29x10f5_part_0243 q29x10f5_part_0244
    q29x10f5_part_0245 q29x10f5_part_0246)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0248 : Tree := (.leaf [o29x5309, o29x5186, o29x9345,
    o29x9331])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0249 : Tree := (.leaf [o29x5186,o29x9037])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0250 : Tree := (.leaf
    [o29x5186,o29x9345,o29x9331,o29x9025,o29x9289])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0251 : Tree := (.leaf
    [o29x5186,o29x9345,o29x9331,o29x9494,o29x9037,o29x9734])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0252 : Tree := (.split [o29x9077, o29x9084, o29x5450,
    o29x9022, o29x5383, o29x5239, o29x5760, o29x5103,
   o29x9127, o29x9067, o29x6058, o29x5154, o29x9162, o29x9542, o29x6187, o29x5459, o29x9506,
   o29x9092] q29x10f5_part_0248 q29x10f5_part_0249 q29x10f5_part_0250 q29x10f5_part_0251)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0253 : Tree := (.leaf [o29x5365, o29x5103, o29x5278,
    o29x9430, o29x9127, o29x6159, o29x6162])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0254 : Tree := (.leaf
    [o29x5365,o29x5103,o29x9430,o29x9127,o29x6058,o29x9542])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0255 : Tree := (.leaf
    [o29x5365,o29x5278,o29x9430,o29x5337,o29x5895,o29x6162])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0256 : Tree := (.leaf
    [o29x5365,o29x9375,o29x5103,o29x9310,o29x6058,o29x5895,o29x9544])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0257 : Tree := (.split [o29x9275, o29x9344, o29x9345,
    o29x9331, o29x5383, o29x9067, o29x9289, o29x9204,
   o29x9434, o29x9128, o29x5335, o29x5610, o29x9319, o29x6138, o29x9456, o29x5684, o29x9092,
   o29x9610] q29x10f5_part_0253 q29x10f5_part_0254 q29x10f5_part_0255 q29x10f5_part_0256)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0258 : Tree := (.leaf [o29x5450, o29x9022,
   o29x5383, o29x5103, o29x9127, o29x9434, o29x9542, o29x5459])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0259 : Tree := (.leaf [o29x5186, o29x5450, o29x9022,
    o29x9375, o29x5103, o29x9127, o29x9494, o29x9542,
   o29x9037, o29x5459, o29x9092])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0260 : Tree := (.leaf
    [o29x5450,o29x5383,o29x9697,o29x9375,o29x5103,o29x9434])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0261 : Tree := (.leaf
    [o29x5445,o29x5487,o29x9375,o29x5637,o29x5103,o29x9434,o29x9494,o29x9542])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0262 : Tree := (.split [o29x9084, o29x5488, o29x9345,
    o29x9331, o29x5760, o29x9067, o29x9289, o29x9204,
   o29x9310, o29x6058, o29x5335, o29x5610, o29x9506, o29x5684] q29x10f5_part_0258 q29x10f5_part_0259
    q29x10f5_part_0260 q29x10f5_part_0261)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0263 : Tree := (.split [o29x5203, o29x5929, o29x5317,
    o29x5452, o29x9330, o29x9184, o29x9314, o29x9096, o29x9101,
   o29x5319, o29x9071, o29x5843, o29x9175, o29x5306, o29x5369, o29x9418, o29x9357, o29x5630,
   o29x5880, o29x9612, o29x9163, o29x9349, o29x9570, o29x9150, o29x9738, o29x5259, o29x9045,
   o29x9142, o29x9717, o29x9356, o29x9094] q29x10f5_part_0247 q29x10f5_part_0252 q29x10f5_part_0257
    q29x10f5_part_0262)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0264 : Tree := (.leaf [o29x8983])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0265 : Tree := (.leaf [o29x8983])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0266 : Tree := (.leaf [o29x9314,o29x9022])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0267 : Tree := (.leaf [o29x5487,o29x9375,o29x5637,o29x9709])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0268 : Tree := (.split [o29x5203, o29x5929, o29x9298,
    o29x9077, o29x5186, o29x5747, o29x5239, o29x5103,
   o29x5630, o29x9612, o29x9037, o29x9738, o29x9092, o29x9094] q29x10f5_part_0264 q29x10f5_part_0265
    q29x10f5_part_0266 q29x10f5_part_0267)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0269 : Tree := (.leaf [o29x5320])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0270 : Tree := (.leaf [o29x5320,o29x5148])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0271 : Tree := (.leaf [o29x5203])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0272 : Tree := (.leaf [o29x5203])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0273 : Tree := (.split [o29x8983, o29x5929, o29x9298,
    o29x9077, o29x5487, o29x5186, o29x5336, o29x5637,
   o29x5103, o29x6154, o29x5226, o29x6042, o29x5337, o29x9612, o29x9709, o29x9092, o29x5380]
    q29x10f5_part_0269 q29x10f5_part_0270 q29x10f5_part_0271 q29x10f5_part_0272)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0274 : Tree := (.leaf [o29x5929, o29x9331, o29x5239,
    o29x5103, o29x9127, o29x9289, o29x9204, o29x9612, o29x9738,
   o29x9142, o29x9092])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0275 : Tree := (.leaf
    [o29x5929,o29x9298,o29x5747,o29x9086,o29x5239,o29x5103,o29x9612,o29x9092])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0276 : Tree := (.leaf
    [o29x5929,o29x9331,o29x5103,o29x9289,o29x9204,o29x9434,o29x9612,o29x5477,o29x5684])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0277 : Tree := (.leaf
    [o29x9298,o29x5747,o29x9331,o29x9204,o29x9088,o29x5477,o29x5684,o29x9092])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0278 : Tree := (.split [o29x5203, o29x5487, o29x9314,
    o29x9175, o29x9375, o29x5637, o29x5288, o29x9310,
   o29x5630, o29x5335, o29x9554, o29x9150, o29x5531, o29x9544, o29x5681, o29x9094]
    q29x10f5_part_0274 q29x10f5_part_0275 q29x10f5_part_0276 q29x10f5_part_0277)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0279 : Tree := (.leaf [o29x5929, o29x5103, o29x9612])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0280 : Tree := (.leaf [o29x5103,o29x5561,o29x9612,o29x6098])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0281 : Tree := (.leaf [o29x9237,o29x5561])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0282 : Tree := (.leaf [o29x9237,o29x5561])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0283 : Tree := (.split [o29x5203, o29x9298, o29x5487,
    o29x5186, o29x5747, o29x9086, o29x9508, o29x9375,
   o29x5637, o29x5630, o29x9100, o29x9591, o29x5335, o29x9088, o29x9709, o29x5531, o29x9544]
    q29x10f5_part_0279 q29x10f5_part_0280 q29x10f5_part_0281 q29x10f5_part_0282)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0284 : Tree := (.split [o29x5317, o29x5452, o29x9084,
    o29x9330, o29x9344, o29x5607, o29x9096, o29x9000,
   o29x5450, o29x5843, o29x5760, o29x6021, o29x5306, o29x9067, o29x9093, o29x5180, o29x9716,
   o29x9418, o29x6058, o29x5153, o29x5610, o29x5880, o29x5456, o29x9556, o29x5697, o29x9494,
   o29x9162, o29x9378, o29x9542, o29x5458, o29x9685, o29x9198, o29x9057, o29x5259, o29x9506,
   o29x9170, o29x6052, o29x6199, o29x9734, o29x9646, o29x6032, o29x9387, o29x9717, o29x5539]
    q29x10f5_part_0268 q29x10f5_part_0273 q29x10f5_part_0278 q29x10f5_part_0283)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0285 : Tree := (.leaf [o29x5929, o29x5543, o29x5759,
    o29x5367, o29x5337, o29x9612,
   o29x9322, o29x9570])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0286 : Tree := (.leaf
    [o29x5543,o29x9175,o29x9310,o29x6058,o29x9612,o29x9322,o29x9570,o29x9738])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0287 : Tree := (.leaf
    [o29x5543,o29x5759,o29x5367,o29x5337,o29x9322])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0288 : Tree := (.leaf
    [o29x5487,o29x5543,o29x5759,o29x9175,o29x5770,o29x9322])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0289 : Tree := (.split [o29x5365, o29x9275, o29x5319,
    o29x5383, o29x9315, o29x9664, o29x5895, o29x6138,
   o29x9717, o29x9610] q29x10f5_part_0285 q29x10f5_part_0286 q29x10f5_part_0287 q29x10f5_part_0288)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0290 : Tree := (.leaf [o29x5383, o29x5760, o29x5935])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0291 : Tree := (.leaf
    [o29x5445,o29x5760,o29x5637,o29x5935,o29x9500])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0292 : Tree := (.leaf
    [o29x5543,o29x9480,o29x9315,o29x5530,o29x9500])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0293 : Tree := (.leaf
    [o29x5445,o29x5760,o29x5637,o29x5530,o29x5935,o29x9500])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0294 : Tree := (.split [o29x5487, o29x9084, o29x5319,
    o29x9175, o29x9697, o29x9254, o29x9310, o29x5770,
   o29x9570, o29x9142, o29x9717] q29x10f5_part_0290 q29x10f5_part_0291 q29x10f5_part_0292
    q29x10f5_part_0293)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0295 : Tree := (.leaf [o29x5367, o29x5383, o29x5337,
    o29x6138, o29x9610])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0296 : Tree := (.leaf
    [o29x5486,o29x5383,o29x9480,o29x9717,o29x9610])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0297 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0298 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0299 : Tree := (.split [o29x5483, o29x5365, o29x9275,
    o29x5487, o29x5543, o29x5319, o29x9315, o29x5770,
   o29x9664] q29x10f5_part_0295 q29x10f5_part_0296 q29x10f5_part_0297 q29x10f5_part_0298)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0300 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0301 : Tree := (.split [o29x5203, o29x5317, o29x9184,
    o29x5488, o29x9345, o29x9314, o29x5607, o29x9096,
   o29x9652, o29x9331, o29x5975, o29x5843, o29x5691, o29x5369, o29x9289, o29x9237, o29x9204,
   o29x9434, o29x9176, o29x9169, o29x5630, o29x5501, o29x5502, o29x5335, o29x5610, o29x5595,
   o29x9554, o29x9655, o29x9689, o29x9199, o29x5511, o29x5846, o29x9353, o29x6052, o29x5531,
   o29x9544, o29x9736, o29x5536, o29x5681, o29x6165, o29x9296, o29x5539, o29x5540, o29x9094]
    q29x10f5_part_0289 q29x10f5_part_0294 q29x10f5_part_0299 q29x10f5_part_0300)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0302 : Tree := (.leaf [o29x9542,
   o29x5477])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0303 : Tree := (.leaf
    [o29x5288,o29x5751,o29x9542,o29x9088,o29x9709,o29x9170])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0304 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0305 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0306 : Tree := (.split [o29x5203, o29x9330, o29x9314,
    o29x9331, o29x5843, o29x9175,
   o29x9289, o29x9204, o29x5501, o29x5153, o29x5259, o29x5935, o29x5681] q29x10f5_part_0302
    q29x10f5_part_0303 q29x10f5_part_0304 q29x10f5_part_0305)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0307 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0308 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0309 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0310 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0311 : Tree := (.split [o29x5203, o29x9298, o29x9330,
    o29x9000, o29x5747, o29x9508, o29x5288, o29x5561,
   o29x9542, o29x9088, o29x6199, o29x5935] q29x10f5_part_0307 q29x10f5_part_0308 q29x10f5_part_0309
    q29x10f5_part_0310)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0312 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0313 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0314 : Tree := (.split [o29x5485, o29x5317, o29x5445,
    o29x5452, o29x5487, o29x9084, o29x9345, o29x5607,
   o29x9096, o29x5691, o29x5760, o29x9375, o29x5637, o29x5306, o29x9067, o29x9237, o29x9310,
   o29x9169, o29x5630, o29x5502, o29x5335, o29x5610, o29x5595, o29x9554, o29x5770, o29x9630,
   o29x9687, o29x9631, o29x9494, o29x6016, o29x9739, o29x5511, o29x5458, o29x9198, o29x9615,
   o29x9443, o29x5709, o29x6052, o29x5531, o29x9544, o29x9387, o29x9500, o29x9514, o29x9717,
   o29x5539, o29x9094] q29x10f5_part_0306 q29x10f5_part_0311 q29x10f5_part_0312 q29x10f5_part_0313)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0315 : Tree := (.split [o29x9197, o29x5632, o29x9070,
    o29x5647, o29x5310, o29x5346, o29x5634, o29x5636,
   o29x9536, o29x9300, o29x5494, o29x9087, o29x9424, o29x6050, o29x9668, o29x9334, o29x9099,
   o29x9027, o29x5384, o29x9303, o29x5404, o29x5324, o29x6189, o29x6190, o29x9524, o29x5564,
   o29x9525, o29x5597, o29x5909, o29x9731, o29x5641, o29x9532, o29x9537, o29x9561, o29x9614,
   o29x9205, o29x9486, o29x5308, o29x6011, o29x5900, o29x5934, o29x9212, o29x9200, o29x6195,
   o29x9499, o29x6039, o29x9172, o29x9684, o29x6166, o29x9105, o29x9446, o29x6164]
    q29x10f5_part_0263 q29x10f5_part_0284 q29x10f5_part_0301 q29x10f5_part_0314)
/-- Generated certificate helper. -/
noncomputable def q29x10f5_part_0316 : Tree := (.split [] q29x10f5_part_0072
    q29x10f5_part_0157 q29x10f5_part_0242 q29x10f5_part_0315)

/-- Generated certificate tree. -/
noncomputable def q29x10f5 : Tree := q29x10f5_part_0316
theorem okq29x10f5 : (covered 29 dirs29 (5, 2, 5) (0, 0, -1) (1, 1, 0) q29x10f5 |||
  (sunMask% [
      "280000000010004z289/4z68/2z16/104018z13/8z20/1z16/4z67/402z16/804004z52/801z13",
      "/2004z17/1z94/408z37/2z174/109z12/24z16/1z86/8z96/8z54/2z780/240086z18/1002008",
      "0104z12/8z32/160008200014z18/8z23/204z32/184000002z183/80200004z262/224z18/120",
      "02z20/8008z14/8z38/4z16/2z96/90100002z172/3009z13/20004z15/8z56/100008z12/2z30",
      "8/8802z10/b008000020100000022z416/3008z11/402002z818/24z15/8z330/4z12/40040008",
      "z1279/4z111/2z236/404z11/1z71/424z12/9z17/4z69/40004910058z23/1z22/4z35/4b008z",
      "26/84000200c00000001804000403z16/8z34/c1685z13/5a0004a04z21/3428000a004000005z",
      "68/44z240/2000001z31/2z55/1z15/4z19/14z60/8008000008z12/208z16/4z10/425601z28/",
      "1581cz25/200000000050080000c0e000002z17/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
