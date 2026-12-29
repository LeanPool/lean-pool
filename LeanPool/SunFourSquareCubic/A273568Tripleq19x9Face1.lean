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
noncomputable def q19x9f1 : Tree :=
  (.split [] (.split [o19x6206, o19x6207, o19x6208, o19x2038, o19x6209, o19x6210, o19x2039,
    o19x2040, o19x6211, o19x6212, o19x6213, o19x2043, o19x2048, o19x2346, o19x6214, o19x6215,
    o19x6216, o19x2053, o19x2054, o19x2058, o19x6217, o19x6218, o19x2061, o19x2063, o19x2064,
    o19x2065, o19x6219, o19x6220, o19x2067, o19x6221, o19x6222, o19x2070, o19x6223, o19x6224,
    o19x6225, o19x2080, o19x2081] (.split [o19x1723, o19x2083, o19x2084, o19x2085, o19x2087,
    o19x6226, o19x6227, o19x1966, o19x6228, o19x2090, o19x2091, o19x2092, o19x6229, o19x2487,
    o19x2095, o19x2230, o19x6230] (.leaf [o19x6231])
 (.split [o19x6232,o19x2103,o19x2122] (.leaf [o19x6231])
 (.leaf [])
 (.leaf [o19x1700])
 (.leaf [o19x6231]))
 (.leaf [o19x6022,o19x6233,o19x2104,o19x6234])
 (.leaf [o19x6231]))
 (.split [o19x1723, o19x6235, o19x2084, o19x2107, o19x6236, o19x6237, o19x6238, o19x2111,
   o19x6239, o19x2163, o19x2116, o19x2117, o19x2118, o19x6240, o19x2412, o19x2169, o19x6241,
   o19x2122, o19x6234, o19x2124, o19x2125] (.split [o19x2083, o19x2085, o19x2091] (.leaf
   [o19x2103])
 (.leaf [o19x6242,o19x6243])
 (.leaf [o19x6230,o19x2406])
 (.leaf [o19x6242,o19x6046]))
 (.leaf [o19x6242,o19x6243,o19x2188])
 (.split [o19x2083,o19x2091,o19x1948,o19x6244,o19x6174] (.leaf [o19x1967,o19x2406,o19x6245])
 (.leaf [o19x6243,o19x6246,o19x6245])
 (.leaf [o19x1967,o19x2289])
 (.leaf [o19x6242,o19x6243]))
 (.leaf [o19x6242,o19x6243,o19x6247]))
 (.split [o19x1723, o19x6235, o19x2083, o19x2084, o19x6248, o19x6236, o19x6226, o19x2088,
   o19x6232, o19x1966, o19x2091, o19x6237, o19x1948, o19x2111, o19x2279, o19x6233, o19x6234,
   o19x2154] (.split [o19x2156, o19x6230, o19x6249, o19x2496, o19x6250] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x2085]))
 (.split [o19x1967,o19x2216,o19x6251,o19x6249,o19x6244] (.leaf [o19x2156,o19x6230])
 (.leaf [o19x2163,o19x2122])
 (.leaf [o19x2156,o19x2163])
 (.leaf [o19x2095,o19x2122]))
 (.split [o19x2156,o19x2092,o19x6251,o19x6249,o19x6244] (.leaf [o19x6230])
 (.leaf [o19x2216])
 (.leaf [o19x6230])
 (.leaf [o19x6230,o19x2216]))
 (.split [o19x2095,o19x6230,o19x2496,o19x2122] (.leaf [o19x2085,o19x6249])
 (.leaf [o19x2085,o19x2118])
 (.leaf [o19x6249,o19x6244])
 (.leaf [o19x2085])))
 (.leaf [o19x6231]))
 (.leaf [o19x6231])
 (.split [o19x2083, o19x6252, o19x6253, o19x6226, o19x6254, o19x2278, o19x2040, o19x6232,
   o19x6227, o19x6237, o19x2111, o19x2179, o19x2279, o19x2208, o19x2280, o19x2116, o19x6255,
   o19x6216, o19x6256, o19x2054, o19x2281, o19x6257, o19x2283, o19x2065, o19x6258, o19x2216,
   o19x6259, o19x6251, o19x2067, o19x6260, o19x2159, o19x2219, o19x6261, o19x6262, o19x6244,
   o19x2122, o19x6176, o19x6263, o19x2154] (.split [o19x1723, o19x6264, o19x6208, o19x6248,
   o19x6236, o19x2038, o19x6265, o19x2091, o19x2092, o19x1948, o19x1967, o19x2206, o19x2153,
   o19x2048, o19x6233, o19x6266, o19x2139, o19x2104, o19x2290, o19x2068, o19x6267, o19x6249,
   o19x6268, o19x6269, o19x6223, o19x1958] (.split [o19x6235, o19x6270, o19x6271, o19x6161,
   o19x2156, o19x6212] (.leaf [o19x6272])
 (.leaf [o19x6272])
 (.leaf [o19x6272])
 (.leaf [o19x1949]))
 (.leaf [o19x6235,o19x6270,o19x6271,o19x2156,o19x6273])
 (.split [o19x6270,o19x6272,o19x2156,o19x6273,o19x2118] (.leaf [o19x6161])
 (.leaf [])
 (.leaf [o19x6161])
 (.leaf [o19x6271]))
 (.split [o19x6235,o19x6271,o19x6161,o19x6212,o19x2163] (.leaf [o19x2070])
 (.leaf [o19x6270,o19x6273])
 (.leaf [o19x6270,o19x6273])
 (.leaf [o19x2070])))
 (.split [o19x6168, o19x2267, o19x6128, o19x6265, o19x6274, o19x6275, o19x2092, o19x6273,
   o19x6276, o19x6229, o19x6277, o19x2403, o19x2206, o19x1916, o19x2045, o19x2247, o19x6278,
   o19x6279, o19x2163, o19x6280, o19x2392, o19x2289, o19x2118, o19x6281, o19x2186, o19x6282,
   o19x6283, o19x6284, o19x2553] (.leaf [o19x6231])
 (.leaf [o19x6231])
 (.split [o19x2304, o19x6112, o19x6236, o19x6285, o19x6209, o19x2411, o19x2372, o19x2068,
   o19x6223] (.leaf [o19x6243])
 (.leaf [o19x2346])
 (.leaf [o19x6286])
 (.leaf [o19x6231]))
 (.leaf [o19x6231]))
 (.split [o19x2303, o19x2304, o19x6264, o19x6270, o19x6272, o19x6236, o19x6128, o19x6265,
   o19x6209, o19x6287, o19x2269, o19x2156, o19x2092, o19x6273, o19x6276, o19x6277, o19x2411,
   o19x2403, o19x2372, o19x2048, o19x6278, o19x6279, o19x6280, o19x2392, o19x6233, o19x2118,
   o19x6281, o19x6288, o19x6282, o19x2104, o19x6283, o19x2068, o19x6289, o19x2300, o19x2308]
   (.split [o19x1723, o19x1948] (.leaf [])
 (.leaf [o19x1919])
 (.leaf [])
 (.leaf []))
 (.leaf [o19x2267,o19x6151,o19x6290,o19x2163])
 (.split [o19x1919] (.leaf [o19x1723])
 (.leaf [o19x6151,o19x2163])
 (.leaf [o19x6151])
 (.leaf [o19x6151,o19x2163]))
 (.leaf [o19x6248,o19x6290,o19x2163,o19x6291]))
 (.split [o19x6235, o19x2084, o19x6264, o19x6271, o19x6236, o19x2038, o19x6209, o19x2206,
   o19x2153, o19x2045, o19x2048, o19x2163, o19x6292, o19x2118, o19x2186, o19x6293, o19x6294,
   o19x6269, o19x6223, o19x2199, o19x6295, o19x2308] (.split [o19x1723, o19x6206, o19x6208,
   o19x6265, o19x2091, o19x1967, o19x6267, o19x6245] (.leaf [o19x6212, o19x2070])
 (.leaf [o19x6243,o19x6273])
 (.leaf [o19x6212,o19x6273])
 (.leaf [o19x6243,o19x2070]))
 (.leaf [o19x6231])
 (.split [o19x6270, o19x6208, o19x6128, o19x6265, o19x6275, o19x2092, o19x6273, o19x2403,
   o19x6279, o19x2392, o19x2289, o19x1993, o19x6282, o19x6296, o19x6297, o19x1958] (.leaf
   [o19x1723])
 (.leaf [o19x6231])
 (.leaf [o19x2304,o19x6243])
 (.leaf [o19x6231]))
 (.leaf [o19x6231])))
 (.split [o19x6242, o19x6206, o19x2084, o19x6274, o19x6298, o19x6299, o19x6300, o19x2141,
   o19x6279, o19x6239, o19x2163, o19x2164, o19x2432, o19x2315, o19x6216, o19x6293, o19x2318,
   o19x2150, o19x2130, o19x6219, o19x2128, o19x2188, o19x2168, o19x6301, o19x6302, o19x6303,
   o19x6304, o19x6305, o19x2481, o19x6306, o19x2081] (.leaf [o19x6231])
 (.leaf [o19x6231])
 (.leaf [o19x6231])
 (.leaf [o19x6231])))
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
