/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x2 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x2f4` for the tripleq19x2face4 case. -/
noncomputable def q19x2f4 : Tree :=
  (.split [] (.split [o19x1727, o19x1701, o19x2369, o19x1704, o19x1706, o19x2031, o19x1771,
    o19x1708, o19x2368, o19x1711, o19x1786, o19x2090, o19x1971, o19x1769, o19x1732, o19x2355,
    o19x2487, o19x2019, o19x1956, o19x1719, o19x2331, o19x2488, o19x2374, o19x2025, o19x1721,
    o19x1884, o19x2489, o19x2490, o19x2360, o19x2491, o19x2464] (.split [o19x1700, o19x1655,
    o19x1703, o19x1707, o19x1658, o19x2354, o19x1712, o19x1663, o19x1774, o19x1715, o19x1718,
    o19x1671, o19x2492, o19x1689] (.leaf [o19x1724, o19x2082])
 (.split [o19x1657,o19x1673] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.leaf [o19x1724,o19x2082])
 (.split [o19x2082,o19x2091] (.leaf [o19x1657])
 (.leaf [o19x1657])
 (.leaf [o19x1657])
 (.leaf [])))
 (.split [o19x1700, o19x1655, o19x1753, o19x1730, o19x1658, o19x1709, o19x1712, o19x1669,
   o19x2375, o19x1718, o19x1671, o19x2011, o19x2493, o19x1688, o19x1988] (.split [o19x1657,
   o19x1841, o19x1687] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o19x1657,o19x1733,o19x1879,o19x1892] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o19x2082,o19x2341,o19x1715] (.leaf [o19x1657])
 (.leaf [o19x1657])
 (.leaf [])
 (.leaf []))
 (.split [o19x2082,o19x2341] (.leaf [o19x1686])
 (.leaf [o19x1686])
 (.leaf [o19x2226])
 (.leaf [o19x1686])))
 (.split [o19x2082, o19x2030, o19x2087, o19x2341, o19x2088, o19x1712, o19x1713, o19x2091,
   o19x2156, o19x1715, o19x1667, o19x2023, o19x2148, o19x2492, o19x2373, o19x2226, o19x2059,
   o19x2494, o19x2321, o19x2077] (.leaf [o19x1703, o19x1671, o19x1799])
 (.leaf [o19x1655,o19x2375])
 (.leaf [o19x1703,o19x2085])
 (.leaf [o19x2085,o19x2086,o19x2375]))
 (.split [o19x1700, o19x2082, o19x2341, o19x2088, o19x1707, o19x1658, o19x1669, o19x2375,
   o19x2495, o19x2148, o19x1925, o19x1720, o19x2373, o19x2496] (.leaf [o19x1655, o19x2086,
   o19x1715, o19x2321, o19x2408])
 (.leaf [o19x1655,o19x2085])
 (.leaf [o19x2085,o19x2086,o19x2326,o19x2321])
 (.leaf [o19x1857,o19x2085])))
 (.split [o19x1700, o19x1655, o19x2371, o19x1753, o19x1706, o19x2031, o19x1658, o19x2327,
   o19x1929, o19x2368, o19x1711, o19x1887, o19x2017, o19x1775, o19x2094, o19x1873, o19x2032,
   o19x1669, o19x2375, o19x2426, o19x2495, o19x2428, o19x2497, o19x2398, o19x2498, o19x2499,
   o19x1744, o19x2442, o19x1689, o19x1745, o19x2496] (.split [o19x1727, o19x1701, o19x1704,
   o19x1656, o19x1709, o19x1786, o19x1712, o19x1827, o19x1769, o19x1732, o19x1879, o19x2005,
   o19x1892, o19x1677, o19x2500] (.split [o19x1825, o19x1714, o19x1670, o19x1721] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o19x1825,o19x1714,o19x1721,o19x1842] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o19x2344,o19x2088] (.leaf [o19x2006])
 (.leaf [o19x2006])
 (.leaf [o19x2006])
 (.leaf [o19x2069]))
 (.split [o19x2344,o19x2088,o19x2034] (.leaf [o19x1825])
 (.leaf [o19x1825])
 (.leaf [])
 (.leaf [])))
 (.split [o19x1727, o19x1701, o19x1788, o19x1878, o19x1731, o19x1883, o19x2424, o19x1709,
   o19x1786, o19x1827, o19x1879, o19x2034, o19x1721, o19x2501] (.split [o19x1825, o19x1932]
   (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.leaf [o19x2344,o19x1885])
 (.split [o19x2344,o19x2338] (.leaf [o19x1825])
 (.leaf [o19x1825])
 (.leaf [])
 (.leaf [o19x1825]))
 (.leaf [o19x2344,o19x1885]))
 (.split [o19x1727, o19x2082, o19x2341, o19x2088, o19x1786, o19x2022, o19x2271, o19x1769,
   o19x1732, o19x2487, o19x1778, o19x2488, o19x2490, o19x2441] (.leaf [o19x1701, o19x2036])
 (.leaf [o19x1701,o19x2252,o19x1827,o19x2473,o19x2058])
 (.leaf [o19x2036,o19x1729])
 (.leaf [o19x2036,o19x2252,o19x2160,o19x2058]))
 (.split [o19x2082, o19x1702, o19x2221, o19x2341, o19x2088, o19x1865, o19x2338, o19x1709,
   o19x2255, o19x1717, o19x2271, o19x2034, o19x1933, o19x2058, o19x2150, o19x2069, o19x2441,
   o19x2501, o19x2323, o19x2502] (.leaf [o19x1727, o19x1701, o19x1827])
 (.leaf [o19x1788,o19x1827,o19x1785])
 (.leaf [o19x2036,o19x2252,o19x1769])
 (.leaf [o19x2036,o19x1788])))
 (.split [o19x1727, o19x2344, o19x2085, o19x2086, o19x2087, o19x2341, o19x2326, o19x2022,
   o19x2090, o19x1712, o19x2018, o19x2093, o19x1769, o19x2148, o19x2095, o19x2096, o19x2357,
   o19x2165, o19x2373, o19x2503, o19x2359, o19x2321, o19x2504, o19x2505, o19x1690, o19x2506,
   o19x2293, o19x2507, o19x2173, o19x2508] (.split [o19x2304, o19x2030, o19x2369, o19x2088,
   o19x1706, o19x2031, o19x1713, o19x2091, o19x1971, o19x1715, o19x1949, o19x2355, o19x2224,
   o19x1672, o19x2356, o19x2127, o19x2509, o19x2510, o19x2025, o19x2511, o19x2077] (.leaf
   [o19x2083, o19x1708, o19x2368])
 (.leaf [o19x1700,o19x1658,o19x2488])
 (.leaf [o19x1723,o19x2368])
 (.leaf [o19x1723,o19x1700]))
 (.split [o19x1700, o19x2221, o19x2088, o19x2031, o19x1707, o19x1732, o19x2427, o19x2127,
   o19x2488, o19x2512, o19x2513, o19x2007, o19x2441, o19x2360] (.leaf [o19x1729, o19x1771,
   o19x1873, o19x2355])
 (.leaf [o19x2036,o19x1729,o19x1771,o19x2355])
 (.leaf [o19x2083,o19x2327,o19x2297,o19x1949])
 (.split [o19x2036,o19x2252,o19x2327,o19x1709,o19x2160] (.leaf [o19x1771])
 (.leaf [o19x1771])
 (.leaf [o19x1723])
 (.leaf [o19x1723])))
 (.leaf [o19x1723,o19x1700])
 (.leaf [o19x1700, o19x2036, o19x2252, o19x1658, o19x2278, o19x2327, o19x1709, o19x2160,
   o19x2127, o19x2052, o19x2119, o19x2007, o19x2070]))
 (.split [o19x1700, o19x2082, o19x2036, o19x2252, o19x2221, o19x2088, o19x1707, o19x2327,
   o19x1709, o19x1710, o19x2160, o19x2271, o19x2375, o19x2329, o19x2427, o19x2096, o19x2332,
   o19x2165, o19x2514, o19x2058, o19x2515, o19x2007, o19x2516, o19x2230, o19x2517, o19x2518,
   o19x2169, o19x2441, o19x2431, o19x2519] (.split [o19x1727, o19x2087, o19x2341, o19x2368,
   o19x2022, o19x1669, o19x2183, o19x2357, o19x2373, o19x2428, o19x1787, o19x2496, o19x1690,
   o19x2520] (.leaf [o19x1857, o19x2085, o19x2017, o19x2426])
 (.leaf [o19x1857,o19x2017,o19x2426,o19x1956])
 (.split [o19x2085,o19x2086,o19x2326,o19x1883,o19x2090] (.leaf [o19x2017])
 (.leaf [o19x2017])
 (.leaf [o19x1913])
 (.leaf [o19x1913]))
 (.leaf [o19x2137,o19x2090,o19x1922,o19x2163]))
 (.split [o19x1702, o19x2371, o19x2253, o19x2341, o19x1865, o19x2338, o19x1929, o19x2368,
   o19x1711, o19x1921, o19x1873, o19x2425, o19x2426, o19x2182, o19x1922, o19x2034, o19x2521,
   o19x2183, o19x2522, o19x2150, o19x2440, o19x1744, o19x2523] (.leaf [o19x1727, o19x1786,
   o19x2428])
 (.leaf [o19x2137,o19x2031,o19x1887])
 (.leaf [o19x1727,o19x1913])
 (.leaf [o19x1913,o19x2031]))
 (.leaf [o19x1727, o19x2085, o19x2086, o19x2326, o19x1883, o19x1786, o19x2178, o19x2090,
   o19x2183, o19x2166, o19x2315, o19x2316, o19x1690])
 (.leaf [o19x1727,o19x1913])))
theorem okq19x2f4 : (covered 19 dirs19 (1, 0, 3) (0, 0, 1) (1, 1, 0) q19x2f4 |||
  (sunMask% [
      "8z84/1500000000200000004z181/8z3267/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
