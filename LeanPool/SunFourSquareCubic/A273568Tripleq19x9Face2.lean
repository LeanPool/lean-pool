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


/-- Subdivision tree `q19x9f2` for the tripleq19x9face2 case. -/
noncomputable def q19x9f2 : Tree :=
  (.split [] (.split [o19x6044, o19x1724, o19x6272, o19x6161, o19x6063, o19x1704, o19x6046,
    o19x1966, o19x6228, o19x1713, o19x2091, o19x1949, o19x2355, o19x1718, o19x6278, o19x2095,
    o19x1780, o19x2357, o19x6307, o19x1781, o19x6308, o19x2170, o19x6309, o19x6250, o19x6077,
    o19x6078, o19x2360, o19x6172, o19x1987, o19x6310, o19x6311, o19x6312, o19x2361, o19x6177,
    o19x6043, o19x6313] (.leaf [o19x1700, o19x1701, o19x1728, o19x1710, o19x2090, o19x6047,
    o19x1683, o19x1688])
 (.split [o19x1728, o19x6020, o19x6151, o19x1767, o19x6208, o19x1660, o19x1710, o19x2042,
   o19x1955, o19x1752, o19x6073, o19x1989, o19x1799, o19x2509, o19x6030, o19x6157, o19x6314,
   o19x6315] (.leaf [o19x1712, o19x1683])
 (.split [o19x1700,o19x1783] (.leaf [o19x1683])
 (.leaf [o19x2288])
 (.leaf [o19x2288])
 (.leaf [o19x1683]))
 (.split [o19x2172] (.leaf [o19x1683])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x6316]))
 (.leaf [o19x6047,o19x1683]))
 (.split [o19x6208, o19x1705, o19x2039, o19x2156, o19x1948, o19x2042, o19x2043, o19x1752,
   o19x2048, o19x1719, o19x6233, o19x6215, o19x6316, o19x2291, o19x6157, o19x2172, o19x2154]
   (.leaf [o19x1701, o19x1728, o19x6151, o19x1767, o19x1660, o19x1710, o19x6047, o19x6317,
   o19x6031])
 (.split [o19x1728, o19x6151, o19x1767, o19x1660, o19x1989, o19x6142, o19x6266, o19x6031,
   o19x6318, o19x6076, o19x6134] (.leaf [o19x1700, o19x1710])
 (.leaf [o19x1700,o19x1710])
 (.leaf [o19x2107])
 (.leaf [o19x2107]))
 (.split [o19x6151, o19x1767, o19x6236, o19x6226, o19x6265, o19x6210, o19x6199, o19x6022,
   o19x6142, o19x6221] (.leaf [o19x1660, o19x6076])
 (.leaf [o19x6076,o19x1691,o19x6041])
 (.leaf [o19x6076,o19x1691])
 (.leaf [o19x2087]))
 (.split [o19x2107, o19x6151, o19x6045, o19x6226, o19x6265, o19x6210, o19x1660, o19x1710,
   o19x6266, o19x6221, o19x1783, o19x6319] (.leaf [o19x1701])
 (.leaf [o19x1728,o19x6076])
 (.leaf [o19x2087])
 (.leaf [o19x2083,o19x1728])))
 (.split [o19x1728, o19x2369, o19x6045, o19x1705, o19x2039, o19x1660, o19x1710, o19x2090,
   o19x6047, o19x2043, o19x6320, o19x1989, o19x2119, o19x6316, o19x2308, o19x6319] (.leaf
   [o19x1700])
 (.leaf [o19x1700])
 (.split [o19x2048,o19x6321,o19x6315] (.leaf [o19x1701])
 (.leaf [o19x1701])
 (.leaf [])
 (.leaf [o19x1701]))
 (.leaf [o19x1701])))
 (.split [o19x1723, o19x6063, o19x6151, o19x6098, o19x6208, o19x6052, o19x1705, o19x1966,
   o19x1948, o19x6074, o19x6142, o19x6322, o19x1722, o19x6163, o19x1810, o19x1997, o19x2246,
   o19x2378, o19x6158, o19x2364, o19x6172, o19x2172, o19x2102, o19x2382, o19x1691, o19x6174,
   o19x2383, o19x6323, o19x1958, o19x6159, o19x6041, o19x6311, o19x2154, o19x1698, o19x6160,
   o19x2080] (.split [o19x2547, o19x1703, o19x6161, o19x6141, o19x1713, o19x2091, o19x2296,
   o19x6152, o19x1734, o19x1935, o19x1989, o19x1962, o19x1726, o19x6076, o19x1781, o19x6157,
   o19x2170, o19x1687, o19x6060, o19x6077, o19x6078, o19x1987, o19x6177, o19x6134] (.split
   [o19x1724, o19x1728, o19x6020, o19x1660, o19x1968, o19x2288, o19x6056, o19x2095, o19x1809,
   o19x1815] (.leaf [o19x6053])
 (.leaf [o19x6053])
 (.leaf [o19x6053])
 (.leaf [o19x1710]))
 (.split [o19x1728, o19x1660, o19x1668, o19x1968, o19x2288, o19x6170, o19x1809, o19x1815,
   o19x1944] (.leaf [o19x6053, o19x6056])
 (.leaf [o19x6053,o19x6056])
 (.leaf [])
 (.leaf [o19x1724,o19x2042]))
 (.split [o19x1724, o19x6236, o19x2042, o19x1968, o19x2288, o19x6156, o19x2385] (.leaf [o19x1728,
   o19x1660, o19x6170, o19x1815])
 (.leaf [o19x6168,o19x1815])
 (.leaf [o19x6168,o19x2001])
 (.leaf [o19x1728,o19x2279,o19x1689,o19x2001]))
 (.split [o19x1724, o19x1728, o19x1660, o19x2042, o19x2095, o19x1815, o19x2360] (.leaf [o19x1710,
   o19x2288])
 (.leaf [o19x2288,o19x1809])
 (.leaf [o19x2288])
 (.leaf [o19x1710])))
 (.split [o19x1724, o19x1703, o19x6236, o19x6100, o19x1713, o19x2296, o19x6101, o19x1968,
   o19x1752, o19x6111, o19x2288, o19x6026, o19x1734, o19x2401, o19x6170, o19x1989, o19x6149,
   o19x1809, o19x6156, o19x1781, o19x2385, o19x6060, o19x6078, o19x1987, o19x1943] (.split
   [o19x6168, o19x1815, o19x6177] (.leaf [o19x6161])
 (.leaf [])
 (.leaf [o19x6176])
 (.leaf [o19x6161]))
 (.split [o19x6168,o19x6176,o19x2001,o19x6177] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o19x6168,o19x6176,o19x2001,o19x6177] (.leaf [])
 (.leaf [])
 (.leaf [o19x1719])
 (.leaf [o19x1719]))
 (.split [o19x6168,o19x6176,o19x2001,o19x6324,o19x6177] (.leaf [o19x6161])
 (.leaf [])
 (.leaf [o19x2042])
 (.leaf [o19x6161])))
 (.split [o19x6168, o19x1724, o19x6272, o19x6236, o19x2042, o19x2296, o19x6325, o19x1719,
   o19x6240, o19x6060, o19x2388, o19x2001, o19x1943] (.split [o19x1752, o19x6111, o19x6078,
   o19x6324, o19x6103] (.leaf [o19x6161])
 (.leaf [o19x1713])
 (.leaf [o19x2111])
 (.leaf [o19x6161]))
 (.split [o19x2111,o19x6111,o19x2406,o19x6103] (.leaf [o19x1713,o19x6177])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x6324]))
 (.split [o19x2257,o19x6275,o19x6111,o19x6233] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o19x2111,o19x6233,o19x6324] (.leaf [o19x6161])
 (.leaf [o19x6111,o19x6103])
 (.leaf [o19x2257,o19x6111])
 (.leaf [o19x6161])))
 (.split [o19x1724, o19x6272, o19x6161, o19x6236, o19x2042, o19x2279, o19x1967, o19x6025,
   o19x2048, o19x1719, o19x2095, o19x6215, o19x6076, o19x2170, o19x2408, o19x1987, o19x1943,
   o19x1699, o19x6177] (.split [o19x6228, o19x2091, o19x2296, o19x1718, o19x1989, o19x1726,
   o19x2100, o19x1781, o19x6077, o19x2360, o19x6245] (.leaf [o19x1728, o19x6316, o19x6318,
   o19x1815])
 (.leaf [o19x6325,o19x1734,o19x2001])
 (.leaf [o19x6325,o19x2118,o19x2388,o19x2001])
 (.leaf [o19x6316,o19x2001]))
 (.split [o19x6287, o19x2091, o19x2296, o19x6325, o19x1734, o19x1989, o19x1726, o19x6156,
   o19x2385, o19x6060, o19x2001] (.leaf [o19x2100])
 (.leaf [o19x6168])
 (.leaf [o19x6168])
 (.leaf [o19x6168]))
 (.leaf [o19x6168,o19x6233,o19x6266,o19x2001])
 (.split [o19x6210, o19x6287, o19x6228, o19x2091, o19x2043, o19x1718, o19x2289, o19x2118,
   o19x6266, o19x2100, o19x6221] (.leaf [o19x2107, o19x1989, o19x6077])
 (.leaf [o19x6325,o19x6240,o19x2388,o19x2001])
 (.leaf [o19x6168,o19x6226])
 (.leaf [o19x2107,o19x6226,o19x6265]))))
 (.split [o19x1723, o19x6272, o19x6208, o19x6236, o19x6226, o19x6265, o19x6287, o19x2269,
   o19x2156, o19x2092, o19x1948, o19x2042, o19x6105, o19x6165, o19x6132, o19x1980, o19x2048,
   o19x6233, o19x6260, o19x2292, o19x1997, o19x6283, o19x2068, o19x2405, o19x6244, o19x2397,
   o19x6311, o19x6326, o19x2402] (.split [o19x1724, o19x6161, o19x1705, o19x6210, o19x2039,
   o19x1966, o19x6327, o19x1719, o19x6074, o19x2118, o19x6142, o19x6220, o19x6221, o19x6268,
   o19x6114, o19x2364, o19x2408, o19x2172, o19x1943] (.split [o19x2107, o19x6151, o19x1767,
   o19x1704, o19x6079, o19x1718, o19x1691] (.leaf [o19x2083, o19x2043])
 (.leaf [o19x6168])
 (.leaf [o19x6168])
 (.leaf [o19x2083,o19x2087]))
 (.leaf [o19x6168,o19x6063,o19x6151,o19x6098,o19x6052])
 (.split [o19x2083,o19x6270,o19x6098,o19x2087,o19x6212] (.leaf [o19x1718])
 (.leaf [o19x6168])
 (.leaf [o19x6264])
 (.leaf [o19x1718]))
 (.split [o19x2083,o19x2087,o19x6052,o19x6237,o19x1718] (.leaf [])
 (.leaf [o19x6270])
 (.leaf [o19x6270])
 (.leaf [o19x6270])))
 (.split [o19x6168, o19x1724, o19x6063, o19x6098, o19x1705, o19x6064, o19x6275, o19x2118,
   o19x2364, o19x2408, o19x2172] (.split [o19x6268, o19x6114, o19x6172] (.leaf [o19x6161,
   o19x6052])
 (.leaf [o19x6052])
 (.leaf [o19x2258,o19x6328])
 (.leaf [o19x6161,o19x6052]))
 (.split [o19x6328,o19x2392,o19x6027,o19x6172] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o19x2258,o19x2392,o19x2315,o19x6268] (.leaf [o19x6328])
 (.leaf [o19x6328])
 (.leaf [o19x2083])
 (.leaf [o19x2083]))
 (.leaf [o19x2083,o19x2258,o19x6268]))
 (.split [o19x2083, o19x6264, o19x6270, o19x6252, o19x6227, o19x6275, o19x6237, o19x6238,
   o19x6273, o19x2296, o19x2111, o19x6107, o19x6277, o19x1777, o19x2118, o19x2349, o19x2415,
   o19x6329, o19x6330, o19x2159, o19x6331, o19x6268] (.split [o19x1724] (.leaf [o19x2364])
 (.leaf [o19x6063,o19x2364])
 (.leaf [o19x1916,o19x2364])
 (.leaf [o19x2280]))
 (.leaf [o19x1724,o19x6063,o19x2364])
 (.split [o19x1724,o19x1916] (.leaf [])
 (.leaf [o19x1919])
 (.leaf [o19x1919])
 (.leaf [o19x1919]))
 (.split [o19x2280,o19x2104] (.leaf [])
 (.leaf [o19x1916])
 (.leaf [o19x1916])
 (.leaf [o19x6261])))
 (.split [o19x2083, o19x6252, o19x6161, o19x6253, o19x2038, o19x6210, o19x6232, o19x6227,
   o19x2091, o19x6237, o19x6212, o19x2349, o19x2104, o19x2415, o19x2290, o19x6307, o19x2418,
   o19x2159, o19x6332, o19x6268, o19x6262, o19x6223] (.split [o19x1724, o19x6270, o19x1705]
   (.leaf [])
 (.leaf [])
 (.leaf [o19x6264])
 (.leaf []))
 (.leaf [o19x1724,o19x6264,o19x6270,o19x1705])
 (.leaf [o19x6264,o19x6270,o19x6273,o19x6107])
 (.leaf [o19x6264,o19x6270,o19x2065,o19x2122])))
 (.split [o19x2083, o19x6333, o19x6161, o19x2087, o19x6265, o19x6210, o19x6334, o19x1966,
   o19x1713, o19x2156, o19x2092, o19x6212, o19x6229, o19x6327, o19x2403, o19x1949, o19x2487,
   o19x1718, o19x6320, o19x6278, o19x1719, o19x2148, o19x6233, o19x6255, o19x6335, o19x2065,
   o19x2104, o19x6336, o19x2393, o19x6220, o19x1748, o19x6221, o19x6283, o19x6268, o19x2157,
   o19x2250, o19x2423, o19x2308] (.split [o19x1724, o19x2303, o19x2084, o19x6272, o19x6063,
   o19x6045, o19x1704, o19x1705, o19x6226, o19x2039, o19x6227, o19x6228, o19x2090, o19x2091,
   o19x2355, o19x2045, o19x6230, o19x6310, o19x6315] (.leaf [o19x6044, o19x2085, o19x1710,
   o19x6263, o19x6311])
 (.leaf [o19x1706,o19x2048,o19x6074,o19x6337,o19x6311,o19x6319])
 (.split [o19x1723,o19x2048,o19x6074,o19x2067] (.leaf [o19x2085])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x2085]))
 (.split [o19x6044,o19x2344,o19x2085,o19x2067] (.leaf [o19x6311])
 (.leaf [o19x2390])
 (.leaf [o19x6057])
 (.leaf [o19x6057])))
 (.split [o19x1723, o19x1724, o19x6272, o19x1704, o19x1705, o19x6226, o19x2039, o19x6228,
   o19x6022, o19x2247, o19x1980, o19x2048, o19x6074, o19x6266, o19x6338, o19x2405, o19x2408,
   o19x6310] (.split [o19x6063, o19x6045, o19x6046] (.leaf [o19x2084, o19x2090, o19x6311,
   o19x6319])
 (.leaf [o19x2084,o19x6151,o19x6236])
 (.leaf [o19x2084,o19x6151,o19x6236])
 (.leaf [o19x2084,o19x6236]))
 (.split [o19x6151,o19x6236,o19x6287,o19x6079,o19x6142] (.leaf [o19x6311])
 (.leaf [o19x6311])
 (.leaf [o19x2084])
 (.leaf [o19x2084]))
 (.split [o19x2084,o19x6248,o19x6236,o19x2346,o19x6142,o19x6230] (.leaf [])
 (.leaf [])
 (.leaf [o19x6237])
 (.leaf []))
 (.split [o19x2084,o19x6248,o19x6236,o19x2346,o19x6230] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [])))
 (.split [o19x1723, o19x2084, o19x6208, o19x6248, o19x6236, o19x6226, o19x2038, o19x2040,
   o19x6227, o19x2091, o19x1948, o19x2093, o19x1980, o19x2048, o19x2346, o19x6266, o19x2098,
   o19x2290, o19x6307, o19x6230, o19x6036, o19x6339, o19x2129, o19x6249, o19x6224, o19x6315]
   (.split [o19x6272, o19x1705, o19x2039, o19x6228, o19x6022, o19x2072] (.leaf [o19x1724,
   o19x6045, o19x1704])
 (.leaf [o19x1724,o19x6045,o19x1704])
 (.leaf [o19x6232,o19x6237])
 (.leaf [o19x6045,o19x6232,o19x2068]))
 (.split [o19x6272, o19x6252, o19x1705, o19x2039, o19x2269, o19x6232, o19x6237, o19x6074] (.leaf
   [o19x6228])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x6228]))
 (.split [o19x6272,o19x6252,o19x6232,o19x6237,o19x2072] (.leaf [o19x2039])
 (.leaf [o19x2269,o19x6251])
 (.leaf [o19x6206,o19x6251])
 (.leaf [o19x6206,o19x2039]))
 (.split [o19x6206,o19x6207,o19x2039,o19x6228,o19x6237,o19x6234] (.leaf [o19x6045])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x2496])))
 (.split [o19x1723, o19x2084, o19x2085, o19x6045, o19x6208, o19x6248, o19x6226, o19x2039,
   o19x6227, o19x6228, o19x2090, o19x2091, o19x1948, o19x6022, o19x2093, o19x1764, o19x2047,
   o19x1980, o19x2346, o19x6340, o19x6307, o19x6230, o19x2067, o19x2068, o19x2129, o19x6224,
   o19x2390, o19x6326] (.split [o19x2547, o19x1705] (.leaf [o19x6231])
 (.leaf [o19x6231])
 (.leaf [o19x6231])
 (.leaf [o19x6231]))
 (.split [o19x2547,o19x1705] (.leaf [o19x6272])
 (.leaf [o19x6272])
 (.leaf [o19x6272])
 (.leaf []))
 (.split [o19x6207,o19x2038] (.leaf [])
 (.leaf [])
 (.leaf [o19x6234])
 (.leaf []))
 (.leaf [o19x6231]))))
theorem okq19x9f2 : (covered 19 dirs19 (4, 1, 2) (0, 1, 0) (1, 0, 1) q19x9f2 |||
  (sunMask% [
      "50000080401z37/1z46/4400000002800000020000000002000000008d800az14/300008z22/1z",
      "46/2040000000001z262/4z114/4z44/4z240/2z287/8z119/2z114/1z10/104000020000008z2",
      "2/8040000000001z35/48z14/1000000000101z30/1z104/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
