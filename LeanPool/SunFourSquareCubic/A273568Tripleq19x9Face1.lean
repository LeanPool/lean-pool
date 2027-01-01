/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x9 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x9f1` for the tripleq19x9face1 case. -/
noncomputable def q19x9f1_part_0000 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0001 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0003 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0004 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0005 : Tree := (.split [o19x6232,o19x2103,o19x2122]
    q19x9f1_part_0001 q19x9f1_part_0002 q19x9f1_part_0003 q19x9f1_part_0004)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0006 : Tree := (.leaf [o19x6022,o19x6233,o19x2104,o19x6234])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0007 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0008 : Tree := (.split [o19x1723, o19x2083, o19x2084,
    o19x2085, o19x2087,
    o19x6226, o19x6227, o19x1966, o19x6228, o19x2090, o19x2091, o19x2092, o19x6229, o19x2487,
    o19x2095, o19x2230, o19x6230] q19x9f1_part_0000 q19x9f1_part_0005 q19x9f1_part_0006
    q19x9f1_part_0007)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0009 : Tree := (.leaf [o19x2103])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0010 : Tree := (.leaf [o19x6242,o19x6243])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0011 : Tree := (.leaf [o19x6230,o19x2406])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0012 : Tree := (.leaf [o19x6242,o19x6046])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0013 : Tree := (.split [o19x2083, o19x2085, o19x2091]
    q19x9f1_part_0009 q19x9f1_part_0010 q19x9f1_part_0011 q19x9f1_part_0012)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0014 : Tree := (.leaf [o19x6242,o19x6243,o19x2188])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0015 : Tree := (.leaf [o19x1967,o19x2406,o19x6245])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0016 : Tree := (.leaf [o19x6243,o19x6246,o19x6245])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0017 : Tree := (.leaf [o19x1967,o19x2289])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0018 : Tree := (.leaf [o19x6242,o19x6243])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0019 : Tree := (.split
    [o19x2083,o19x2091,o19x1948,o19x6244,o19x6174] q19x9f1_part_0015 q19x9f1_part_0016
    q19x9f1_part_0017 q19x9f1_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0020 : Tree := (.leaf [o19x6242,o19x6243,o19x6247])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0021 : Tree := (.split [o19x1723, o19x6235, o19x2084,
    o19x2107, o19x6236, o19x6237, o19x6238, o19x2111,
   o19x6239, o19x2163, o19x2116, o19x2117, o19x2118, o19x6240, o19x2412, o19x2169, o19x6241,
   o19x2122, o19x6234, o19x2124, o19x2125] q19x9f1_part_0013 q19x9f1_part_0014 q19x9f1_part_0019
    q19x9f1_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0022 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0025 : Tree := (.leaf [o19x2085])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0026 : Tree := (.split [o19x2156, o19x6230, o19x6249,
    o19x2496, o19x6250] q19x9f1_part_0022 q19x9f1_part_0023 q19x9f1_part_0024 q19x9f1_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0027 : Tree := (.leaf [o19x2156,o19x6230])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0028 : Tree := (.leaf [o19x2163,o19x2122])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0029 : Tree := (.leaf [o19x2156,o19x2163])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0030 : Tree := (.leaf [o19x2095,o19x2122])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0031 : Tree := (.split
    [o19x1967,o19x2216,o19x6251,o19x6249,o19x6244] q19x9f1_part_0027 q19x9f1_part_0028
    q19x9f1_part_0029 q19x9f1_part_0030)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0032 : Tree := (.leaf [o19x6230])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0033 : Tree := (.leaf [o19x2216])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0034 : Tree := (.leaf [o19x6230])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0035 : Tree := (.leaf [o19x6230,o19x2216])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0036 : Tree := (.split
    [o19x2156,o19x2092,o19x6251,o19x6249,o19x6244] q19x9f1_part_0032 q19x9f1_part_0033
    q19x9f1_part_0034 q19x9f1_part_0035)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0037 : Tree := (.leaf [o19x2085,o19x6249])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0038 : Tree := (.leaf [o19x2085,o19x2118])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0039 : Tree := (.leaf [o19x6249,o19x6244])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0040 : Tree := (.leaf [o19x2085])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0041 : Tree := (.split [o19x2095,o19x6230,o19x2496,o19x2122]
    q19x9f1_part_0037 q19x9f1_part_0038 q19x9f1_part_0039 q19x9f1_part_0040)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0042 : Tree := (.split [o19x1723, o19x6235, o19x2083,
    o19x2084, o19x6248, o19x6236, o19x6226, o19x2088,
   o19x6232, o19x1966, o19x2091, o19x6237, o19x1948, o19x2111, o19x2279, o19x6233, o19x6234,
   o19x2154] q19x9f1_part_0026 q19x9f1_part_0031 q19x9f1_part_0036 q19x9f1_part_0041)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0043 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0044 : Tree := (.split [o19x6206, o19x6207, o19x6208,
    o19x2038, o19x6209, o19x6210, o19x2039,
    o19x2040, o19x6211, o19x6212, o19x6213, o19x2043, o19x2048, o19x2346, o19x6214, o19x6215,
    o19x6216, o19x2053, o19x2054, o19x2058, o19x6217, o19x6218, o19x2061, o19x2063, o19x2064,
    o19x2065, o19x6219, o19x6220, o19x2067, o19x6221, o19x6222, o19x2070, o19x6223, o19x6224,
    o19x6225, o19x2080, o19x2081] q19x9f1_part_0008 q19x9f1_part_0021 q19x9f1_part_0042
    q19x9f1_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0045 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0046 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0047 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0048 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0049 : Tree := (.leaf [o19x1949])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0050 : Tree := (.split [o19x6235, o19x6270, o19x6271,
    o19x6161,
   o19x2156, o19x6212] q19x9f1_part_0046 q19x9f1_part_0047 q19x9f1_part_0048 q19x9f1_part_0049)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0051 : Tree := (.leaf
    [o19x6235,o19x6270,o19x6271,o19x2156,o19x6273])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0052 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0054 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0055 : Tree := (.leaf [o19x6271])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0056 : Tree := (.split
    [o19x6270,o19x6272,o19x2156,o19x6273,o19x2118] q19x9f1_part_0052 q19x9f1_part_0053
    q19x9f1_part_0054 q19x9f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0057 : Tree := (.leaf [o19x2070])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0058 : Tree := (.leaf [o19x6270,o19x6273])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0059 : Tree := (.leaf [o19x6270,o19x6273])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0060 : Tree := (.leaf [o19x2070])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0061 : Tree := (.split
    [o19x6235,o19x6271,o19x6161,o19x6212,o19x2163] q19x9f1_part_0057 q19x9f1_part_0058
    q19x9f1_part_0059 q19x9f1_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0062 : Tree := (.split [o19x1723, o19x6264, o19x6208,
    o19x6248,
   o19x6236, o19x2038, o19x6265, o19x2091, o19x2092, o19x1948, o19x1967, o19x2206, o19x2153,
   o19x2048, o19x6233, o19x6266, o19x2139, o19x2104, o19x2290, o19x2068, o19x6267, o19x6249,
   o19x6268, o19x6269, o19x6223, o19x1958] q19x9f1_part_0050 q19x9f1_part_0051 q19x9f1_part_0056
    q19x9f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0063 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0064 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0065 : Tree := (.leaf [o19x6243])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0066 : Tree := (.leaf [o19x2346])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0067 : Tree := (.leaf [o19x6286])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0068 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0069 : Tree := (.split [o19x2304, o19x6112, o19x6236,
    o19x6285, o19x6209, o19x2411, o19x2372, o19x2068,
   o19x6223] q19x9f1_part_0065 q19x9f1_part_0066 q19x9f1_part_0067 q19x9f1_part_0068)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0070 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0071 : Tree := (.split [o19x6168, o19x2267, o19x6128,
    o19x6265, o19x6274, o19x6275, o19x2092, o19x6273,
   o19x6276, o19x6229, o19x6277, o19x2403, o19x2206, o19x1916, o19x2045, o19x2247, o19x6278,
   o19x6279, o19x2163, o19x6280, o19x2392, o19x2289, o19x2118, o19x6281, o19x2186, o19x6282,
   o19x6283, o19x6284, o19x2553] q19x9f1_part_0063 q19x9f1_part_0064 q19x9f1_part_0069
    q19x9f1_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0073 : Tree := (.leaf [o19x1919])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0076 : Tree := (.split [o19x1723, o19x1948] q19x9f1_part_0072
    q19x9f1_part_0073 q19x9f1_part_0074 q19x9f1_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0077 : Tree := (.leaf [o19x2267,o19x6151,o19x6290,o19x2163])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0078 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0079 : Tree := (.leaf [o19x6151,o19x2163])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0080 : Tree := (.leaf [o19x6151])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0081 : Tree := (.leaf [o19x6151,o19x2163])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0082 : Tree := (.split [o19x1919] q19x9f1_part_0078
    q19x9f1_part_0079 q19x9f1_part_0080 q19x9f1_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0083 : Tree := (.leaf [o19x6248,o19x6290,o19x2163,o19x6291])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0084 : Tree := (.split [o19x2303, o19x2304, o19x6264,
    o19x6270, o19x6272, o19x6236, o19x6128, o19x6265,
   o19x6209, o19x6287, o19x2269, o19x2156, o19x2092, o19x6273, o19x6276, o19x6277, o19x2411,
   o19x2403, o19x2372, o19x2048, o19x6278, o19x6279, o19x6280, o19x2392, o19x6233, o19x2118,
   o19x6281, o19x6288, o19x6282, o19x2104, o19x6283, o19x2068, o19x6289, o19x2300, o19x2308]
    q19x9f1_part_0076 q19x9f1_part_0077 q19x9f1_part_0082 q19x9f1_part_0083)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0085 : Tree := (.leaf [o19x6212, o19x2070])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0086 : Tree := (.leaf [o19x6243,o19x6273])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0087 : Tree := (.leaf [o19x6212,o19x6273])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0088 : Tree := (.leaf [o19x6243,o19x2070])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0089 : Tree := (.split [o19x1723, o19x6206, o19x6208,
   o19x6265, o19x2091, o19x1967, o19x6267, o19x6245] q19x9f1_part_0085 q19x9f1_part_0086
    q19x9f1_part_0087 q19x9f1_part_0088)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0090 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0091 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0092 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0093 : Tree := (.leaf [o19x2304,o19x6243])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0094 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0095 : Tree := (.split [o19x6270, o19x6208, o19x6128,
    o19x6265, o19x6275, o19x2092, o19x6273, o19x2403,
   o19x6279, o19x2392, o19x2289, o19x1993, o19x6282, o19x6296, o19x6297, o19x1958] q19x9f1_part_0091
    q19x9f1_part_0092 q19x9f1_part_0093 q19x9f1_part_0094)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0096 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0097 : Tree := (.split [o19x6235, o19x2084, o19x6264,
    o19x6271, o19x6236, o19x2038, o19x6209, o19x2206,
   o19x2153, o19x2045, o19x2048, o19x2163, o19x6292, o19x2118, o19x2186, o19x6293, o19x6294,
   o19x6269, o19x6223, o19x2199, o19x6295, o19x2308] q19x9f1_part_0089 q19x9f1_part_0090
    q19x9f1_part_0095 q19x9f1_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0098 : Tree := (.split [o19x2083, o19x6252, o19x6253,
    o19x6226, o19x6254, o19x2278, o19x2040, o19x6232,
   o19x6227, o19x6237, o19x2111, o19x2179, o19x2279, o19x2208, o19x2280, o19x2116, o19x6255,
   o19x6216, o19x6256, o19x2054, o19x2281, o19x6257, o19x2283, o19x2065, o19x6258, o19x2216,
   o19x6259, o19x6251, o19x2067, o19x6260, o19x2159, o19x2219, o19x6261, o19x6262, o19x6244,
   o19x2122, o19x6176, o19x6263, o19x2154] q19x9f1_part_0062 q19x9f1_part_0071 q19x9f1_part_0084
    q19x9f1_part_0097)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0099 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0100 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0101 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0102 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0103 : Tree := (.split [o19x6242, o19x6206, o19x2084,
    o19x6274, o19x6298, o19x6299, o19x6300, o19x2141,
   o19x6279, o19x6239, o19x2163, o19x2164, o19x2432, o19x2315, o19x6216, o19x6293, o19x2318,
   o19x2150, o19x2130, o19x6219, o19x2128, o19x2188, o19x2168, o19x6301, o19x6302, o19x6303,
   o19x6304, o19x6305, o19x2481, o19x6306, o19x2081] q19x9f1_part_0099 q19x9f1_part_0100
    q19x9f1_part_0101 q19x9f1_part_0102)
/-- Generated certificate helper. -/
noncomputable def q19x9f1_part_0104 : Tree := (.split [] q19x9f1_part_0044 q19x9f1_part_0045
    q19x9f1_part_0098 q19x9f1_part_0103)

/-- Generated certificate tree. -/
noncomputable def q19x9f1 : Tree := q19x9f1_part_0104
theorem okq19x9f1 : (covered 19 dirs19 (4, 1, 2) (-1, 0, 0) (0, 1, 1) q19x9f1 |||
  (sunMask% [
      "2z839/8z1869/a00000005z10/40000000300008z1171/8z96/1z123/10001z131/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
