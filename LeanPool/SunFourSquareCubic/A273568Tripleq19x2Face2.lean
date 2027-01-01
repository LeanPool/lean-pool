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


/-- Subdivision tree `q19x2f2` for the tripleq19x2face2 case. -/
noncomputable def q19x2f2_part_0000 : Tree := (.leaf [o19x1723, o19x1700, o19x1701,
    o19x1655, o19x1702])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0001 : Tree := (.leaf [o19x1700, o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0002 : Tree := (.leaf [o19x1700,o19x1783])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0003 : Tree := (.leaf [o19x1700,o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0004 : Tree := (.leaf [o19x1700,o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0005 : Tree := (.split [o19x1723, o19x1655, o19x1728,
    o19x1970, o19x1767, o19x1660, o19x1710, o19x1773,
   o19x1790, o19x1664, o19x1948, o19x1955, o19x1752, o19x1795, o19x1726, o19x2362, o19x1782,
   o19x1952] q19x2f2_part_0001 q19x2f2_part_0002 q19x2f2_part_0003 q19x2f2_part_0004)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0006 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0007 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0009 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0010 : Tree := (.split [o19x1701, o19x1728, o19x1660,
   o19x1710] q19x2f2_part_0006 q19x2f2_part_0007 q19x2f2_part_0008 q19x2f2_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0011 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0012 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0013 : Tree := (.leaf [o19x2086])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0014 : Tree := (.leaf [o19x1710])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0015 : Tree := (.split
    [o19x1728,o19x1660,o19x1777,o19x1736,o19x2027,o19x1691] q19x2f2_part_0011 q19x2f2_part_0012
    q19x2f2_part_0013 q19x2f2_part_0014)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0016 : Tree := (.leaf [o19x1660,
   o19x1790])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0017 : Tree := (.leaf [o19x1790,o19x2366,o19x2367,o19x1691])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0018 : Tree := (.leaf [o19x2089,o19x2366,o19x1691])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0019 : Tree := (.leaf [o19x2089,o19x2366])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0020 : Tree := (.split [o19x2082, o19x2107, o19x2086,
    o19x2161, o19x2049, o19x2148, o19x1692] q19x2f2_part_0016 q19x2f2_part_0017 q19x2f2_part_0018
    q19x2f2_part_0019)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0021 : Tree := (.leaf [o19x1702, o19x2369])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0022 : Tree := (.leaf [o19x1728])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0023 : Tree := (.leaf [o19x2083,o19x2089,o19x2370])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0024 : Tree := (.leaf [o19x2083,o19x1728])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0025 : Tree := (.split [o19x2082, o19x2107, o19x2298,
    o19x1660, o19x1710, o19x2368, o19x2161, o19x2148] q19x2f2_part_0021 q19x2f2_part_0022
    q19x2f2_part_0023 q19x2f2_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0026 : Tree := (.split [o19x1723, o19x2175, o19x1970,
    o19x1705, o19x2039, o19x2156, o19x1948, o19x2043,
   o19x1752, o19x2048, o19x1719, o19x2050, o19x1876, o19x2363, o19x2291, o19x1997, o19x2364,
   o19x2157, o19x2300, o19x2077, o19x2365, o19x2080] q19x2f2_part_0010 q19x2f2_part_0015
    q19x2f2_part_0020 q19x2f2_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0027 : Tree := (.leaf [o19x1655])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0028 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0029 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0030 : Tree := (.leaf [o19x2298,o19x2226])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0031 : Tree := (.split [o19x1700,
   o19x2375, o19x1799] q19x2f2_part_0027 q19x2f2_part_0028 q19x2f2_part_0029 q19x2f2_part_0030)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0032 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0033 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0034 : Tree := (.leaf [o19x1732,o19x1799])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0035 : Tree := (.leaf [o19x2083,o19x2048])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0036 : Tree := (.leaf [o19x2083,o19x2048])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0037 : Tree := (.leaf [o19x2083,o19x2293])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0038 : Tree := (.split [o19x2031,o19x2298,o19x2226]
    q19x2f2_part_0034 q19x2f2_part_0035 q19x2f2_part_0036 q19x2f2_part_0037)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0039 : Tree := (.split [o19x2082, o19x2304, o19x1702,
    o19x2371, o19x2369, o19x1706, o19x2326, o19x1660,
   o19x1710, o19x2368, o19x1711, o19x1712, o19x2156, o19x2043, o19x2372, o19x1719, o19x2148,
   o19x2331, o19x2050, o19x2051, o19x1876, o19x2373, o19x2374, o19x2077] q19x2f2_part_0031
    q19x2f2_part_0032 q19x2f2_part_0033 q19x2f2_part_0038)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0040 : Tree := (.split [o19x1724, o19x1703, o19x1704,
    o19x1708, o19x1966, o19x1662, o19x2354,
    o19x1713, o19x2091, o19x1663, o19x1774, o19x1971, o19x1949, o19x2355, o19x1718, o19x1776,
    o19x1991, o19x1956, o19x2356, o19x1981, o19x1778, o19x1779, o19x1780, o19x1957, o19x2357,
    o19x1992, o19x2358, o19x2359, o19x1748, o19x1781, o19x2170, o19x2360, o19x1987, o19x1846,
    o19x2105, o19x1945, o19x2361] q19x2f2_part_0000 q19x2f2_part_0005 q19x2f2_part_0026
    q19x2f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0041 : Tree := (.leaf [o19x1955])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0042 : Tree := (.leaf [o19x1955])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0044 : Tree := (.leaf [o19x1955])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0045 : Tree := (.split [o19x1655, o19x1728, o19x1659,
    o19x1791, o19x1968] q19x2f2_part_0041 q19x2f2_part_0042 q19x2f2_part_0043 q19x2f2_part_0044)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0046 : Tree := (.leaf [o19x1669])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0049 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0050 : Tree := (.split [o19x1655,o19x1728,o19x1791,o19x1968]
    q19x2f2_part_0046 q19x2f2_part_0047 q19x2f2_part_0048 q19x2f2_part_0049)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0051 : Tree := (.leaf [o19x1655,o19x1728])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0052 : Tree := (.leaf [o19x1655,o19x1728])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0053 : Tree := (.leaf [o19x2279,o19x2048,o19x2366,o19x1996])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0054 : Tree := (.leaf [o19x1655,o19x1728,o19x2291])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0055 : Tree := (.split
    [o19x1704,o19x1791,o19x1968,o19x1778,o19x2385] q19x2f2_part_0051 q19x2f2_part_0052
    q19x2f2_part_0053 q19x2f2_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0056 : Tree := (.leaf [o19x1659,o19x1710,o19x1955])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0057 : Tree := (.leaf [o19x1659,o19x1791])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0058 : Tree := (.leaf [o19x1791,o19x2291])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0059 : Tree := (.leaf [o19x1710,o19x1955,o19x1681])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0060 : Tree := (.split [o19x1655,o19x1728,o19x1778]
    q19x2f2_part_0056 q19x2f2_part_0057 q19x2f2_part_0058 q19x2f2_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0061 : Tree := (.split [o19x1750, o19x1703, o19x1974,
    o19x1730, o19x1713, o19x1663, o19x1790,
   o19x1664, o19x1971, o19x1670, o19x1752, o19x1776, o19x1991, o19x1734, o19x1785, o19x1779,
   o19x1795, o19x1935, o19x1989, o19x1962, o19x2362, o19x1781, o19x1987, o19x1978, o19x2384,
   o19x1953] q19x2f2_part_0045 q19x2f2_part_0050 q19x2f2_part_0055 q19x2f2_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0062 : Tree := (.leaf [o19x1655])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0063 : Tree := (.leaf [o19x1655,o19x1990,o19x1916,o19x1999])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0064 : Tree := (.leaf [o19x1990,o19x1916,o19x1999])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0065 : Tree := (.leaf [o19x1655,o19x1971])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0066 : Tree := (.split [o19x1728, o19x1791, o19x1936]
    q19x2f2_part_0062 q19x2f2_part_0063 q19x2f2_part_0064 q19x2f2_part_0065)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0067 : Tree := (.leaf [o19x1728])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0068 : Tree := (.leaf [o19x2002])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0069 : Tree := (.leaf [o19x2144,o19x2002])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0070 : Tree := (.leaf [o19x2144,o19x2002])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0071 : Tree := (.split [o19x1984,o19x1990,o19x1841,o19x1936]
    q19x2f2_part_0067 q19x2f2_part_0068 q19x2f2_part_0069 q19x2f2_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0072 : Tree := (.leaf [o19x1704])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0073 : Tree := (.leaf [o19x2347])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0074 : Tree := (.leaf [o19x2269,o19x2247])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0075 : Tree := (.leaf [o19x1704,o19x1971,o19x2247])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0076 : Tree := (.split
    [o19x1984,o19x1990,o19x2144,o19x1936,o19x2386,o19x2002] q19x2f2_part_0072 q19x2f2_part_0073
    q19x2f2_part_0074 q19x2f2_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0077 : Tree := (.leaf [o19x1791])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0078 : Tree := (.leaf [o19x1984,o19x1990,o19x2144])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0079 : Tree := (.leaf [o19x1984,o19x1990,o19x2247,o19x2144])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0080 : Tree := (.leaf [o19x1791,o19x2144])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0081 : Tree := (.split
    [o19x1704,o19x1971,o19x2279,o19x1936,o19x2366,o19x2170] q19x2f2_part_0077 q19x2f2_part_0078
    q19x2f2_part_0079 q19x2f2_part_0080)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0082 : Tree := (.split [o19x1724, o19x1703, o19x1974,
    o19x1730, o19x1713, o19x1790, o19x1664, o19x1967,
   o19x1670, o19x1968, o19x1752, o19x1776, o19x1991, o19x1734, o19x1975, o19x1779, o19x1735,
   o19x1935, o19x1989, o19x2362, o19x1809, o19x1781, o19x2385, o19x1996, o19x1988, o19x1969,
   o19x1987, o19x1978, o19x1953] q19x2f2_part_0066 q19x2f2_part_0071 q19x2f2_part_0076
    q19x2f2_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0083 : Tree := (.leaf [o19x1713, o19x2048])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0084 : Tree := (.leaf [o19x1713,o19x2386])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0085 : Tree := (.leaf [o19x2048])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0086 : Tree := (.leaf [o19x1713,o19x2048])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0087 : Tree := (.split [o19x1990,
   o19x1664, o19x1991, o19x2391, o19x1781] q19x2f2_part_0083 q19x2f2_part_0084 q19x2f2_part_0085
    q19x2f2_part_0086)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0088 : Tree := (.leaf [o19x1991])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0092 : Tree := (.split
    [o19x2177,o19x1990,o19x1664,o19x2305,o19x2386,o19x1761] q19x2f2_part_0088 q19x2f2_part_0089
    q19x2f2_part_0090 q19x2f2_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0093 : Tree := (.leaf [o19x1664,o19x2386,o19x1761])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0094 : Tree := (.leaf [o19x1886,o19x1761])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0095 : Tree := (.leaf [o19x2392,o19x1761])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0096 : Tree := (.leaf [o19x2048])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0097 : Tree := (.split [o19x2177,o19x1990,o19x2092,o19x2305]
    q19x2f2_part_0093 q19x2f2_part_0094 q19x2f2_part_0095 q19x2f2_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0098 : Tree := (.leaf [o19x2177,o19x1664])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0099 : Tree := (.leaf [o19x2177,o19x1664])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0100 : Tree := (.leaf [o19x2177])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0101 : Tree := (.leaf [o19x2177])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0102 : Tree := (.split
    [o19x1990,o19x2092,o19x2048,o19x2305,o19x2391] q19x2f2_part_0098 q19x2f2_part_0099
    q19x2f2_part_0100 q19x2f2_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0103 : Tree := (.split [o19x1724, o19x1984, o19x1974,
    o19x2126, o19x2269, o19x2042, o19x2296, o19x2247,
   o19x1776, o19x2144, o19x1719, o19x1735, o19x2347, o19x2387, o19x2000, o19x2362, o19x1977,
   o19x1996, o19x2170, o19x1988, o19x2388, o19x2389, o19x1987, o19x2390] q19x2f2_part_0087
    q19x2f2_part_0092 q19x2f2_part_0097 q19x2f2_part_0102)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0104 : Tree := (.leaf [o19x1728])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0105 : Tree := (.leaf [o19x1734,o19x2362])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0106 : Tree := (.leaf [o19x2388])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0107 : Tree := (.leaf [o19x2175,o19x2356])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0108 : Tree := (.split [o19x1703, o19x1974,
   o19x2086, o19x1730, o19x1713, o19x1663, o19x1790, o19x1664, o19x1718, o19x1989, o19x1726,
   o19x2366, o19x2009, o19x1748, o19x2398, o19x2100, o19x1781, o19x2399, o19x2389, o19x2360,
   o19x2400] q19x2f2_part_0104 q19x2f2_part_0105 q19x2f2_part_0106 q19x2f2_part_0107)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0109 : Tree := (.leaf [o19x1718, o19x2362])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0110 : Tree := (.leaf [o19x2144,o19x2362,o19x1996])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0111 : Tree := (.leaf [o19x2144,o19x2000,o19x2362,o19x1996])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0112 : Tree := (.leaf [o19x1703,o19x2086,o19x1718,o19x1748])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0113 : Tree := (.split [o19x1974, o19x1730, o19x1713,
    o19x1790, o19x1664, o19x1828, o19x2247, o19x1991,
   o19x1734, o19x1989, o19x2347, o19x1726, o19x2366, o19x1781, o19x2385, o19x1988, o19x1969,
   o19x2389, o19x1978] q19x2f2_part_0109 q19x2f2_part_0110 q19x2f2_part_0111 q19x2f2_part_0112)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0114 : Tree := (.leaf [o19x1713, o19x1790, o19x1664,
    o19x2043, o19x1781])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0115 : Tree := (.leaf
    [o19x1984,o19x1664,o19x2305,o19x2362,o19x1781])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0116 : Tree := (.leaf [o19x1984,o19x2305,o19x2362])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0117 : Tree := (.leaf
    [o19x1790,o19x2111,o19x2043,o19x2305,o19x1781,o19x2400])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0118 : Tree := (.split [o19x1974, o19x2086, o19x2126,
    o19x2092, o19x1828, o19x2247, o19x2144, o19x2401,
   o19x2347, o19x2370, o19x2366, o19x2000, o19x2100, o19x1996, o19x1988, o19x2388, o19x2389]
    q19x2f2_part_0114 q19x2f2_part_0115 q19x2f2_part_0116 q19x2f2_part_0117)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0119 : Tree := (.leaf [o19x2107, o19x2175, o19x1713,
    o19x1663, o19x2356])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0120 : Tree := (.leaf
    [o19x1974,o19x2126,o19x1713,o19x1663,o19x1989,o19x2388])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0121 : Tree := (.leaf
    [o19x2126,o19x2148,o19x1988,o19x2388,o19x2389,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0122 : Tree := (.leaf [o19x2082,o19x2107,o19x2049,o19x2356])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0123 : Tree := (.split [o19x1703, o19x2086, o19x1790,
    o19x2156, o19x2043, o19x1718, o19x2247, o19x2347,
   o19x2357, o19x1992, o19x2366, o19x2009, o19x1748, o19x2100, o19x1781, o19x2385, o19x2400,
   o19x2105, o19x2402] q19x2f2_part_0119 q19x2f2_part_0120 q19x2f2_part_0121 q19x2f2_part_0122)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0124 : Tree := (.split [o19x1724, o19x1704, o19x1971,
    o19x2279, o19x1967, o19x1752, o19x1776, o19x2048,
   o19x1719, o19x2095, o19x1779, o19x1795, o19x1876, o19x2393, o19x2291, o19x2394, o19x2170,
   o19x2395, o19x2396, o19x2397, o19x1987, o19x1943, o19x2365] q19x2f2_part_0108 q19x2f2_part_0113
    q19x2f2_part_0118 q19x2f2_part_0123)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0125 : Tree := (.split [o19x1723, o19x2294, o19x1970,
    o19x1767, o19x1705, o19x1966, o19x1773, o19x1662,
   o19x2354, o19x2299, o19x1948, o19x1950, o19x1980, o19x1981, o19x1957, o19x1722, o19x1765,
   o19x2367, o19x2376, o19x1997, o19x2377, o19x2246, o19x2378, o19x2379, o19x2364, o19x1986,
   o19x2380, o19x2102, o19x2381, o19x2382, o19x1691, o19x1692, o19x2383, o19x1958, o19x1952,
   o19x2080] q19x2f2_part_0061 q19x2f2_part_0082 q19x2f2_part_0103 q19x2f2_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0126 : Tree := (.leaf [o19x2082, o19x2083, o19x1703,
    o19x2043, o19x2356])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0127 : Tree := (.leaf [o19x1703,o19x2043,o19x2388])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0128 : Tree := (.leaf [o19x2083,o19x2087,o19x1713])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0129 : Tree := (.leaf
    [o19x2082,o19x2083,o19x1703,o19x2087,o19x2356])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0130 : Tree := (.split [o19x2107, o19x1767, o19x2089,
    o19x1662, o19x1774,
   o19x1752, o19x2272, o19x2049, o19x2170, o19x2379, o19x1692, o19x1952, o19x2400] q19x2f2_part_0126
    q19x2f2_part_0127 q19x2f2_part_0128 q19x2f2_part_0129)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0131 : Tree := (.leaf [o19x1974,
   o19x2111, o19x1752, o19x2401, o19x1748, o19x2388, o19x2400])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0132 : Tree := (.leaf
    [o19x1984,o19x1974,o19x2177,o19x2275,o19x2388])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0133 : Tree := (.leaf
    [o19x1984,o19x2083,o19x2177,o19x2275,o19x2400])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0134 : Tree := (.leaf
    [o19x1984,o19x2083,o19x2177,o19x2275,o19x2049])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0135 : Tree := (.split [o19x1767, o19x1662, o19x2299,
    o19x2411, o19x2208, o19x2144, o19x1981, o19x1777,
   o19x2000, o19x2412, o19x2170, o19x2379, o19x1691, o19x1952, o19x2413] q19x2f2_part_0131
    q19x2f2_part_0132 q19x2f2_part_0133 q19x2f2_part_0134)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0136 : Tree := (.leaf [o19x1662])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0137 : Tree := (.leaf [o19x1662])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0138 : Tree := (.leaf [o19x2067])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0139 : Tree := (.leaf [o19x2038,o19x2067])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0140 : Tree := (.split [o19x1984, o19x2083, o19x1767,
    o19x2087, o19x2177, o19x2208, o19x2275, o19x2144,
   o19x2049, o19x1777, o19x2322, o19x2400] q19x2f2_part_0136 q19x2f2_part_0137 q19x2f2_part_0138
    q19x2f2_part_0139)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0141 : Tree := (.leaf [o19x2082, o19x1766])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0142 : Tree := (.leaf [o19x2082,o19x2177])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0143 : Tree := (.leaf [o19x2082,o19x2177])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0144 : Tree := (.leaf [o19x2082,o19x1766])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0145 : Tree := (.split [o19x2083, o19x2414, o19x2087,
    o19x2089, o19x1713, o19x1774, o19x2272, o19x2049,
   o19x2415, o19x2067, o19x2322, o19x2400] q19x2f2_part_0141 q19x2f2_part_0142 q19x2f2_part_0143
    q19x2f2_part_0144)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0146 : Tree := (.split [o19x1970, o19x2086, o19x1705,
    o19x2039, o19x1966, o19x2354, o19x2372,
   o19x1876, o19x2366, o19x1765, o19x2394, o19x2100, o19x2396, o19x2408, o19x2157, o19x2409,
   o19x1943, o19x2410, o19x2383] q19x2f2_part_0130 q19x2f2_part_0135 q19x2f2_part_0140
    q19x2f2_part_0145)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0147 : Tree := (.leaf [o19x2208, o19x2100])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0148 : Tree := (.leaf [o19x2387,o19x1977])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0149 : Tree := (.leaf [o19x2208,o19x2387,o19x1977])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0150 : Tree := (.leaf [o19x2208,o19x2148])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0151 : Tree := (.split [o19x1974, o19x1767, o19x1990,
    o19x1662,
   o19x1735, o19x2394] q19x2f2_part_0147 q19x2f2_part_0148 q19x2f2_part_0149 q19x2f2_part_0150)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0152 : Tree := (.leaf [o19x1767])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0153 : Tree := (.leaf [o19x1767,o19x1761])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0154 : Tree := (.leaf [o19x2208])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0155 : Tree := (.leaf [o19x1767,o19x2208])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0156 : Tree := (.split [o19x1974, o19x1990, o19x1662,
    o19x1849, o19x1934, o19x1735, o19x2387, o19x1977,
   o19x1986] q19x2f2_part_0152 q19x2f2_part_0153 q19x2f2_part_0154 q19x2f2_part_0155)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0158 : Tree := (.leaf [o19x2416])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0159 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0160 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0161 : Tree := (.split [o19x1974, o19x1990, o19x1662,
    o19x1849, o19x2208, o19x1934, o19x1735, o19x2387,
   o19x2306, o19x1986] q19x2f2_part_0157 q19x2f2_part_0158 q19x2f2_part_0159 q19x2f2_part_0160)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0162 : Tree := (.leaf [o19x1662,o19x2148,o19x1735])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0163 : Tree := (.leaf [o19x1990,o19x1662,o19x1735,o19x2306])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0164 : Tree := (.leaf [o19x1990,o19x1662,o19x2148,o19x1735])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0165 : Tree := (.leaf [o19x2087,o19x2148,o19x1735,o19x2067])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0166 : Tree := (.split
    [o19x2083,o19x2208,o19x2290,o19x2417,o19x2400] q19x2f2_part_0162 q19x2f2_part_0163
    q19x2f2_part_0164 q19x2f2_part_0165)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0167 : Tree := (.split [o19x1984, o19x1970, o19x1705,
    o19x2177, o19x1966, o19x1754, o19x2354, o19x2299,
   o19x2111, o19x2288, o19x2275, o19x2144, o19x1975, o19x1777, o19x1876, o19x2000, o19x2362,
   o19x2412, o19x1688, o19x1952, o19x2413] q19x2f2_part_0151 q19x2f2_part_0156 q19x2f2_part_0161
    q19x2f2_part_0166)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0168 : Tree := (.leaf [o19x2322])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0169 : Tree := (.leaf [o19x2280,o19x2392])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0170 : Tree := (.leaf [o19x2040,o19x2280])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0171 : Tree := (.leaf [o19x2040,o19x2280])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0172 : Tree := (.split [o19x2087, o19x2418] q19x2f2_part_0168
    q19x2f2_part_0169 q19x2f2_part_0170 q19x2f2_part_0171)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0173 : Tree := (.leaf [o19x2087,o19x1735,o19x2418])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0174 : Tree := (.leaf [o19x1735])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0175 : Tree := (.leaf [o19x2418])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0176 : Tree := (.leaf [o19x2087,o19x2418])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0177 : Tree := (.split [o19x2280,o19x2392] q19x2f2_part_0173
    q19x2f2_part_0174 q19x2f2_part_0175 q19x2f2_part_0176)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0178 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0182 : Tree := (.split [o19x2087,o19x2040,o19x2280,o19x2116]
    q19x2f2_part_0178 q19x2f2_part_0179 q19x2f2_part_0180 q19x2f2_part_0181)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0187 : Tree := (.split [o19x2087,o19x2040,o19x2280,o19x2116]
    q19x2f2_part_0183 q19x2f2_part_0184 q19x2f2_part_0185 q19x2f2_part_0186)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0188 : Tree := (.split [o19x1984, o19x2083, o19x1970,
    o19x2086, o19x2108, o19x2177, o19x2354, o19x2299,
   o19x2258, o19x2296, o19x2111, o19x2208, o19x2288, o19x2144, o19x1777, o19x2127, o19x2000,
   o19x2290, o19x2067, o19x2306, o19x2400] q19x2f2_part_0172 q19x2f2_part_0177 q19x2f2_part_0182
    q19x2f2_part_0187)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0189 : Tree := (.leaf [o19x1970, o19x2177])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0190 : Tree := (.leaf [o19x1970,o19x2177])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0191 : Tree := (.leaf [o19x1970,o19x2177])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0192 : Tree := (.leaf [o19x1984,o19x1774])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0193 : Tree := (.split [o19x2082, o19x1705, o19x2096,
    o19x2366, o19x2157] q19x2f2_part_0189 q19x2f2_part_0190 q19x2f2_part_0191 q19x2f2_part_0192)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0194 : Tree := (.leaf [o19x2157])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0195 : Tree := (.leaf [o19x2111,o19x2157])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0196 : Tree := (.leaf [o19x2111])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0197 : Tree := (.leaf [o19x2116,o19x2157])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0198 : Tree := (.split [o19x1984,o19x1970,o19x2177]
    q19x2f2_part_0194 q19x2f2_part_0195 q19x2f2_part_0196 q19x2f2_part_0197)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0199 : Tree := (.leaf [o19x2157])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0203 : Tree := (.split [o19x1984,o19x1970,o19x2177,o19x2116]
    q19x2f2_part_0199 q19x2f2_part_0200 q19x2f2_part_0201 q19x2f2_part_0202)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0205 : Tree := (.leaf [o19x2177])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0208 : Tree := (.split
    [o19x1984,o19x2082,o19x2108,o19x2116,o19x2096,o19x2157] q19x2f2_part_0204 q19x2f2_part_0205
    q19x2f2_part_0206 q19x2f2_part_0207)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0209 : Tree := (.split [o19x2083, o19x2414, o19x2086,
    o19x2087, o19x2038, o19x2089, o19x2178, o19x2091,
   o19x2224, o19x2208, o19x2288, o19x1991, o19x2049, o19x1719, o19x2148, o19x2127, o19x2289,
   o19x2415, o19x2290, o19x2067, o19x2418, o19x2158, o19x2322, o19x1784, o19x2410, o19x2105]
    q19x2f2_part_0193 q19x2f2_part_0198 q19x2f2_part_0203 q19x2f2_part_0208)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0210 : Tree := (.split [o19x1723, o19x1750, o19x2126,
    o19x2269, o19x2257, o19x2156, o19x2092, o19x1948,
   o19x2042, o19x1967, o19x2403, o19x1950, o19x2247, o19x1980, o19x2048, o19x1957, o19x2347,
   o19x1992, o19x2370, o19x2149, o19x2312, o19x1985, o19x2292, o19x1997, o19x2395, o19x2404,
   o19x2313, o19x2405, o19x1998, o19x2389, o19x2406, o19x2397, o19x2380, o19x2407, o19x2301,
   o19x2402] q19x2f2_part_0146 q19x2f2_part_0167 q19x2f2_part_0188 q19x2f2_part_0209)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0211 : Tree := (.leaf [o19x1702, o19x1703, o19x1708])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0212 : Tree := (.leaf [o19x2371,o19x1703,o19x1708])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0213 : Tree := (.leaf [o19x1723,o19x2086,o19x2048,o19x1766])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0214 : Tree := (.leaf [o19x1723,o19x2085])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0215 : Tree := (.split [o19x1724, o19x2084, o19x1704,
    o19x1705, o19x2088, o19x2031, o19x2089, o19x2039, o19x2368,
   o19x1712, o19x2091, o19x2372, o19x2050, o19x2127, o19x1779, o19x2320, o19x2293] q19x2f2_part_0211
    q19x2f2_part_0212 q19x2f2_part_0213 q19x2f2_part_0214)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0216 : Tree := (.leaf [o19x1703])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0217 : Tree := (.leaf [o19x1703])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0218 : Tree := (.leaf [o19x2084])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0219 : Tree := (.leaf [o19x2084])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0220 : Tree := (.split [o19x1723, o19x1724, o19x1970,
    o19x2086, o19x1704, o19x1705, o19x2089, o19x2039,
   o19x2355, o19x2048, o19x2049, o19x1779, o19x1766, o19x2395, o19x2408] q19x2f2_part_0216
    q19x2f2_part_0217 q19x2f2_part_0218 q19x2f2_part_0219)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0221 : Tree := (.leaf [o19x1766])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0222 : Tree := (.leaf [o19x1766])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0225 : Tree := (.split [o19x2395] q19x2f2_part_0221
    q19x2f2_part_0222 q19x2f2_part_0223 q19x2f2_part_0224)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0226 : Tree := (.leaf [o19x1766])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0227 : Tree := (.leaf [o19x1766])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0228 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0229 : Tree := (.leaf [o19x1766])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0230 : Tree := (.split [o19x2414] q19x2f2_part_0226
    q19x2f2_part_0227 q19x2f2_part_0228 q19x2f2_part_0229)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0231 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0232 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0233 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0235 : Tree := (.split [o19x2414] q19x2f2_part_0231
    q19x2f2_part_0232 q19x2f2_part_0233 q19x2f2_part_0234)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0236 : Tree := (.leaf [o19x2395])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0237 : Tree := (.leaf [o19x2395])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0238 : Tree := (.leaf [o19x2037])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0239 : Tree := (.leaf [o19x2037])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0240 : Tree := (.split [] q19x2f2_part_0236 q19x2f2_part_0237
    q19x2f2_part_0238 q19x2f2_part_0239)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0241 : Tree := (.split [o19x1723, o19x1750, o19x2084,
    o19x2086, o19x2038, o19x2089, o19x2110, o19x2091,
   o19x2042, o19x2144, o19x2049, o19x2127, o19x2289, o19x2096, o19x2052, o19x2407] q19x2f2_part_0225
    q19x2f2_part_0230 q19x2f2_part_0235 q19x2f2_part_0240)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0242 : Tree := (.leaf [o19x1750])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0243 : Tree := (.leaf [o19x1750])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0244 : Tree := (.leaf [o19x1750])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0245 : Tree := (.leaf [o19x2341])
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0246 : Tree := (.split [o19x1723, o19x2084, o19x2085,
    o19x2086, o19x2088, o19x2089, o19x2110, o19x2090,
   o19x2091, o19x1948, o19x2042, o19x1972, o19x2093, o19x2106, o19x2297, o19x2049, o19x2127,
   o19x2289, o19x2096, o19x2052, o19x2098, o19x2320, o19x2101] q19x2f2_part_0242 q19x2f2_part_0243
    q19x2f2_part_0244 q19x2f2_part_0245)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0247 : Tree := (.split [o19x2082, o19x2083, o19x2304,
    o19x2087, o19x2326, o19x2298, o19x1966, o19x1713,
   o19x1774, o19x2156, o19x2092, o19x2161, o19x1715, o19x1716, o19x2403, o19x1949, o19x2224,
   o19x1991, o19x1719, o19x2356, o19x2148, o19x2095, o19x2051, o19x1720, o19x2222, o19x2419,
   o19x2373, o19x2358, o19x2065, o19x2104, o19x2099, o19x2370, o19x2393, o19x2312, o19x2420,
   o19x2157, o19x2421, o19x2422, o19x2077, o19x2423, o19x2308, o19x2105, o19x2155] q19x2f2_part_0215
    q19x2f2_part_0220 q19x2f2_part_0241 q19x2f2_part_0246)
/-- Generated certificate helper. -/
noncomputable def q19x2f2_part_0248 : Tree := (.split [] q19x2f2_part_0040 q19x2f2_part_0125
    q19x2f2_part_0210 q19x2f2_part_0247)

/-- Generated certificate tree. -/
noncomputable def q19x2f2 : Tree := q19x2f2_part_0248
theorem okq19x2f2 : (covered 19 dirs19 (1, 0, 3) (0, 1, 0) (1, 0, 1) q19x2f2 |||
  (sunMask% [
      "80800001z163/110068z16/a08c12048az31/2z30/9z47/1z21/1000004002z23/2z56/8z263/1",
      "34z21/1080000000028000052z28/82800005z11/8z51/802z17/40a004z15/2z29/4028028000",
      "000200000281z74/1z605/400000080000002280000008z247/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
