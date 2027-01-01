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
noncomputable def q19x2f4Part0000 : Tree := (.leaf [o19x1724, o19x2082])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0004 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0005 : Tree := (.split [o19x1657,o19x1673] q19x2f4Part0001
    q19x2f4Part0002 q19x2f4Part0003 q19x2f4Part0004)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0006 : Tree := (.leaf [o19x1724,o19x2082])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0007 : Tree := (.leaf [o19x1657])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0008 : Tree := (.leaf [o19x1657])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0009 : Tree := (.leaf [o19x1657])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0011 : Tree := (.split [o19x2082,o19x2091] q19x2f4Part0007
    q19x2f4Part0008 q19x2f4Part0009 q19x2f4Part0010)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0012 : Tree := (.split [o19x1700, o19x1655,
    o19x1703, o19x1707, o19x1658, o19x2354, o19x1712, o19x1663, o19x1774, o19x1715, o19x1718,
    o19x1671, o19x2492, o19x1689] q19x2f4Part0000 q19x2f4Part0005 q19x2f4Part0006
    q19x2f4Part0011)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0014 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0016 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0017 : Tree := (.split [o19x1657,
   o19x1841, o19x1687] q19x2f4Part0013 q19x2f4Part0014 q19x2f4Part0015 q19x2f4Part0016)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0019 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0021 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0022 : Tree := (.split [o19x1657,o19x1733,o19x1879,o19x1892]
    q19x2f4Part0018 q19x2f4Part0019 q19x2f4Part0020 q19x2f4Part0021)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0023 : Tree := (.leaf [o19x1657])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0024 : Tree := (.leaf [o19x1657])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0025 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0026 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0027 : Tree := (.split [o19x2082,o19x2341,o19x1715]
    q19x2f4Part0023 q19x2f4Part0024 q19x2f4Part0025 q19x2f4Part0026)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0028 : Tree := (.leaf [o19x1686])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0029 : Tree := (.leaf [o19x1686])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0030 : Tree := (.leaf [o19x2226])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0031 : Tree := (.leaf [o19x1686])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0032 : Tree := (.split [o19x2082,o19x2341] q19x2f4Part0028
    q19x2f4Part0029 q19x2f4Part0030 q19x2f4Part0031)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0033 : Tree := (.split [o19x1700, o19x1655, o19x1753,
    o19x1730, o19x1658, o19x1709, o19x1712, o19x1669,
   o19x2375, o19x1718, o19x1671, o19x2011, o19x2493, o19x1688, o19x1988] q19x2f4Part0017
    q19x2f4Part0022 q19x2f4Part0027 q19x2f4Part0032)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0034 : Tree := (.leaf [o19x1703, o19x1671, o19x1799])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0035 : Tree := (.leaf [o19x1655,o19x2375])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0036 : Tree := (.leaf [o19x1703,o19x2085])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0037 : Tree := (.leaf [o19x2085,o19x2086,o19x2375])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0038 : Tree := (.split [o19x2082, o19x2030, o19x2087,
    o19x2341, o19x2088, o19x1712, o19x1713, o19x2091,
   o19x2156, o19x1715, o19x1667, o19x2023, o19x2148, o19x2492, o19x2373, o19x2226, o19x2059,
   o19x2494, o19x2321, o19x2077] q19x2f4Part0034 q19x2f4Part0035 q19x2f4Part0036
    q19x2f4Part0037)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0039 : Tree := (.leaf [o19x1655, o19x2086,
   o19x1715, o19x2321, o19x2408])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0040 : Tree := (.leaf [o19x1655,o19x2085])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0041 : Tree := (.leaf [o19x2085,o19x2086,o19x2326,o19x2321])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0042 : Tree := (.leaf [o19x1857,o19x2085])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0043 : Tree := (.split [o19x1700, o19x2082, o19x2341,
    o19x2088, o19x1707, o19x1658, o19x1669, o19x2375,
   o19x2495, o19x2148, o19x1925, o19x1720, o19x2373, o19x2496] q19x2f4Part0039 q19x2f4Part0040
    q19x2f4Part0041 q19x2f4Part0042)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0044 : Tree := (.split [o19x1727, o19x1701, o19x2369,
    o19x1704, o19x1706, o19x2031, o19x1771,
    o19x1708, o19x2368, o19x1711, o19x1786, o19x2090, o19x1971, o19x1769, o19x1732, o19x2355,
    o19x2487, o19x2019, o19x1956, o19x1719, o19x2331, o19x2488, o19x2374, o19x2025, o19x1721,
    o19x1884, o19x2489, o19x2490, o19x2360, o19x2491, o19x2464] q19x2f4Part0012 q19x2f4Part0033
    q19x2f4Part0038 q19x2f4Part0043)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0046 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0049 : Tree := (.split [o19x1825, o19x1714, o19x1670,
    o19x1721] q19x2f4Part0045 q19x2f4Part0046 q19x2f4Part0047 q19x2f4Part0048)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0054 : Tree := (.split [o19x1825,o19x1714,o19x1721,o19x1842]
    q19x2f4Part0050 q19x2f4Part0051 q19x2f4Part0052 q19x2f4Part0053)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0055 : Tree := (.leaf [o19x2006])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0056 : Tree := (.leaf [o19x2006])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0057 : Tree := (.leaf [o19x2006])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0058 : Tree := (.leaf [o19x2069])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0059 : Tree := (.split [o19x2344,o19x2088] q19x2f4Part0055
    q19x2f4Part0056 q19x2f4Part0057 q19x2f4Part0058)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0060 : Tree := (.leaf [o19x1825])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0061 : Tree := (.leaf [o19x1825])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0064 : Tree := (.split [o19x2344,o19x2088,o19x2034]
    q19x2f4Part0060 q19x2f4Part0061 q19x2f4Part0062 q19x2f4Part0063)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0065 : Tree := (.split [o19x1727, o19x1701, o19x1704,
   o19x1656, o19x1709, o19x1786, o19x1712, o19x1827, o19x1769, o19x1732, o19x1879, o19x2005,
   o19x1892, o19x1677, o19x2500] q19x2f4Part0049 q19x2f4Part0054 q19x2f4Part0059
    q19x2f4Part0064)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0067 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0070 : Tree := (.split [o19x1825, o19x1932] q19x2f4Part0066
    q19x2f4Part0067 q19x2f4Part0068 q19x2f4Part0069)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0071 : Tree := (.leaf [o19x2344,o19x1885])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0072 : Tree := (.leaf [o19x1825])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0073 : Tree := (.leaf [o19x1825])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0075 : Tree := (.leaf [o19x1825])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0076 : Tree := (.split [o19x2344,o19x2338] q19x2f4Part0072
    q19x2f4Part0073 q19x2f4Part0074 q19x2f4Part0075)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0077 : Tree := (.leaf [o19x2344,o19x1885])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0078 : Tree := (.split [o19x1727, o19x1701, o19x1788,
    o19x1878, o19x1731, o19x1883, o19x2424, o19x1709,
   o19x1786, o19x1827, o19x1879, o19x2034, o19x1721, o19x2501] q19x2f4Part0070 q19x2f4Part0071
    q19x2f4Part0076 q19x2f4Part0077)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0079 : Tree := (.leaf [o19x1701, o19x2036])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0080 : Tree := (.leaf
    [o19x1701,o19x2252,o19x1827,o19x2473,o19x2058])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0081 : Tree := (.leaf [o19x2036,o19x1729])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0082 : Tree := (.leaf [o19x2036,o19x2252,o19x2160,o19x2058])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0083 : Tree := (.split [o19x1727, o19x2082, o19x2341,
    o19x2088, o19x1786, o19x2022, o19x2271, o19x1769,
   o19x1732, o19x2487, o19x1778, o19x2488, o19x2490, o19x2441] q19x2f4Part0079 q19x2f4Part0080
    q19x2f4Part0081 q19x2f4Part0082)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0084 : Tree := (.leaf [o19x1727, o19x1701, o19x1827])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0085 : Tree := (.leaf [o19x1788,o19x1827,o19x1785])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0086 : Tree := (.leaf [o19x2036,o19x2252,o19x1769])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0087 : Tree := (.leaf [o19x2036,o19x1788])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0088 : Tree := (.split [o19x2082, o19x1702, o19x2221,
    o19x2341, o19x2088, o19x1865, o19x2338, o19x1709,
   o19x2255, o19x1717, o19x2271, o19x2034, o19x1933, o19x2058, o19x2150, o19x2069, o19x2441,
   o19x2501, o19x2323, o19x2502] q19x2f4Part0084 q19x2f4Part0085 q19x2f4Part0086
    q19x2f4Part0087)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0089 : Tree := (.split [o19x1700, o19x1655, o19x2371,
    o19x1753, o19x1706, o19x2031, o19x1658, o19x2327,
   o19x1929, o19x2368, o19x1711, o19x1887, o19x2017, o19x1775, o19x2094, o19x1873, o19x2032,
   o19x1669, o19x2375, o19x2426, o19x2495, o19x2428, o19x2497, o19x2398, o19x2498, o19x2499,
   o19x1744, o19x2442, o19x1689, o19x1745, o19x2496] q19x2f4Part0065 q19x2f4Part0078
    q19x2f4Part0083 q19x2f4Part0088)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0090 : Tree := (.leaf [o19x2083, o19x1708, o19x2368])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0091 : Tree := (.leaf [o19x1700,o19x1658,o19x2488])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0092 : Tree := (.leaf [o19x1723,o19x2368])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0093 : Tree := (.leaf [o19x1723,o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0094 : Tree := (.split [o19x2304, o19x2030, o19x2369,
    o19x2088,
   o19x1706, o19x2031, o19x1713, o19x2091, o19x1971, o19x1715, o19x1949, o19x2355, o19x2224,
   o19x1672, o19x2356, o19x2127, o19x2509, o19x2510, o19x2025, o19x2511, o19x2077] q19x2f4Part0090
    q19x2f4Part0091 q19x2f4Part0092 q19x2f4Part0093)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0095 : Tree := (.leaf [o19x1729, o19x1771,
   o19x1873, o19x2355])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0096 : Tree := (.leaf [o19x2036,o19x1729,o19x1771,o19x2355])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0097 : Tree := (.leaf [o19x2083,o19x2327,o19x2297,o19x1949])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0098 : Tree := (.leaf [o19x1771])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0099 : Tree := (.leaf [o19x1771])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0100 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0101 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0102 : Tree := (.split
    [o19x2036,o19x2252,o19x2327,o19x1709,o19x2160] q19x2f4Part0098 q19x2f4Part0099
    q19x2f4Part0100 q19x2f4Part0101)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0103 : Tree := (.split [o19x1700, o19x2221, o19x2088,
    o19x2031, o19x1707, o19x1732, o19x2427, o19x2127,
   o19x2488, o19x2512, o19x2513, o19x2007, o19x2441, o19x2360] q19x2f4Part0095 q19x2f4Part0096
    q19x2f4Part0097 q19x2f4Part0102)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0104 : Tree := (.leaf [o19x1723,o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0105 : Tree := (.leaf [o19x1700, o19x2036, o19x2252,
    o19x1658, o19x2278, o19x2327, o19x1709, o19x2160,
   o19x2127, o19x2052, o19x2119, o19x2007, o19x2070])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0106 : Tree := (.split [o19x1727, o19x2344, o19x2085,
    o19x2086, o19x2087, o19x2341, o19x2326, o19x2022,
   o19x2090, o19x1712, o19x2018, o19x2093, o19x1769, o19x2148, o19x2095, o19x2096, o19x2357,
   o19x2165, o19x2373, o19x2503, o19x2359, o19x2321, o19x2504, o19x2505, o19x1690, o19x2506,
   o19x2293, o19x2507, o19x2173, o19x2508] q19x2f4Part0094 q19x2f4Part0103 q19x2f4Part0104
    q19x2f4Part0105)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0107 : Tree := (.leaf [o19x1857, o19x2085, o19x2017,
    o19x2426])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0108 : Tree := (.leaf [o19x1857,o19x2017,o19x2426,o19x1956])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0109 : Tree := (.leaf [o19x2017])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0110 : Tree := (.leaf [o19x2017])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0111 : Tree := (.leaf [o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0112 : Tree := (.leaf [o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0113 : Tree := (.split
    [o19x2085,o19x2086,o19x2326,o19x1883,o19x2090] q19x2f4Part0109 q19x2f4Part0110
    q19x2f4Part0111 q19x2f4Part0112)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0114 : Tree := (.leaf [o19x2137,o19x2090,o19x1922,o19x2163])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0115 : Tree := (.split [o19x1727, o19x2087, o19x2341,
    o19x2368,
   o19x2022, o19x1669, o19x2183, o19x2357, o19x2373, o19x2428, o19x1787, o19x2496, o19x1690,
   o19x2520] q19x2f4Part0107 q19x2f4Part0108 q19x2f4Part0113 q19x2f4Part0114)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0116 : Tree := (.leaf [o19x1727, o19x1786,
   o19x2428])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0117 : Tree := (.leaf [o19x2137,o19x2031,o19x1887])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0118 : Tree := (.leaf [o19x1727,o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0119 : Tree := (.leaf [o19x1913,o19x2031])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0120 : Tree := (.split [o19x1702, o19x2371, o19x2253,
    o19x2341, o19x1865, o19x2338, o19x1929, o19x2368,
   o19x1711, o19x1921, o19x1873, o19x2425, o19x2426, o19x2182, o19x1922, o19x2034, o19x2521,
   o19x2183, o19x2522, o19x2150, o19x2440, o19x1744, o19x2523] q19x2f4Part0116 q19x2f4Part0117
    q19x2f4Part0118 q19x2f4Part0119)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0121 : Tree := (.leaf [o19x1727, o19x2085, o19x2086,
    o19x2326, o19x1883, o19x1786, o19x2178, o19x2090,
   o19x2183, o19x2166, o19x2315, o19x2316, o19x1690])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0122 : Tree := (.leaf [o19x1727,o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0123 : Tree := (.split [o19x1700, o19x2082, o19x2036,
    o19x2252, o19x2221, o19x2088, o19x1707, o19x2327,
   o19x1709, o19x1710, o19x2160, o19x2271, o19x2375, o19x2329, o19x2427, o19x2096, o19x2332,
   o19x2165, o19x2514, o19x2058, o19x2515, o19x2007, o19x2516, o19x2230, o19x2517, o19x2518,
   o19x2169, o19x2441, o19x2431, o19x2519] q19x2f4Part0115 q19x2f4Part0120 q19x2f4Part0121
    q19x2f4Part0122)
/-- Generated certificate helper. -/
noncomputable def q19x2f4Part0124 : Tree := (.split [] q19x2f4Part0044 q19x2f4Part0089
    q19x2f4Part0106 q19x2f4Part0123)

/-- Generated certificate tree. -/
noncomputable def q19x2f4 : Tree := q19x2f4Part0124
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
