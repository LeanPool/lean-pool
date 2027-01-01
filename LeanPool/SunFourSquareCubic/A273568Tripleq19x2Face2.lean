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
noncomputable def q19x2f2Part0000 : Tree := (.leaf [o19x1723, o19x1700, o19x1701,
    o19x1655, o19x1702])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0001 : Tree := (.leaf [o19x1700, o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0002 : Tree := (.leaf [o19x1700,o19x1783])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0003 : Tree := (.leaf [o19x1700,o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0004 : Tree := (.leaf [o19x1700,o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0005 : Tree := (.split [o19x1723, o19x1655, o19x1728,
    o19x1970, o19x1767, o19x1660, o19x1710, o19x1773,
   o19x1790, o19x1664, o19x1948, o19x1955, o19x1752, o19x1795, o19x1726, o19x2362, o19x1782,
   o19x1952] q19x2f2Part0001 q19x2f2Part0002 q19x2f2Part0003 q19x2f2Part0004)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0006 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0007 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0009 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0010 : Tree := (.split [o19x1701, o19x1728, o19x1660,
   o19x1710] q19x2f2Part0006 q19x2f2Part0007 q19x2f2Part0008 q19x2f2Part0009)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0011 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0012 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0013 : Tree := (.leaf [o19x2086])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0014 : Tree := (.leaf [o19x1710])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0015 : Tree := (.split
    [o19x1728,o19x1660,o19x1777,o19x1736,o19x2027,o19x1691] q19x2f2Part0011 q19x2f2Part0012
    q19x2f2Part0013 q19x2f2Part0014)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0016 : Tree := (.leaf [o19x1660,
   o19x1790])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0017 : Tree := (.leaf [o19x1790,o19x2366,o19x2367,o19x1691])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0018 : Tree := (.leaf [o19x2089,o19x2366,o19x1691])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0019 : Tree := (.leaf [o19x2089,o19x2366])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0020 : Tree := (.split [o19x2082, o19x2107, o19x2086,
    o19x2161, o19x2049, o19x2148, o19x1692] q19x2f2Part0016 q19x2f2Part0017 q19x2f2Part0018
    q19x2f2Part0019)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0021 : Tree := (.leaf [o19x1702, o19x2369])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0022 : Tree := (.leaf [o19x1728])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0023 : Tree := (.leaf [o19x2083,o19x2089,o19x2370])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0024 : Tree := (.leaf [o19x2083,o19x1728])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0025 : Tree := (.split [o19x2082, o19x2107, o19x2298,
    o19x1660, o19x1710, o19x2368, o19x2161, o19x2148] q19x2f2Part0021 q19x2f2Part0022
    q19x2f2Part0023 q19x2f2Part0024)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0026 : Tree := (.split [o19x1723, o19x2175, o19x1970,
    o19x1705, o19x2039, o19x2156, o19x1948, o19x2043,
   o19x1752, o19x2048, o19x1719, o19x2050, o19x1876, o19x2363, o19x2291, o19x1997, o19x2364,
   o19x2157, o19x2300, o19x2077, o19x2365, o19x2080] q19x2f2Part0010 q19x2f2Part0015
    q19x2f2Part0020 q19x2f2Part0025)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0027 : Tree := (.leaf [o19x1655])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0028 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0029 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0030 : Tree := (.leaf [o19x2298,o19x2226])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0031 : Tree := (.split [o19x1700,
   o19x2375, o19x1799] q19x2f2Part0027 q19x2f2Part0028 q19x2f2Part0029 q19x2f2Part0030)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0032 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0033 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0034 : Tree := (.leaf [o19x1732,o19x1799])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0035 : Tree := (.leaf [o19x2083,o19x2048])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0036 : Tree := (.leaf [o19x2083,o19x2048])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0037 : Tree := (.leaf [o19x2083,o19x2293])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0038 : Tree := (.split [o19x2031,o19x2298,o19x2226]
    q19x2f2Part0034 q19x2f2Part0035 q19x2f2Part0036 q19x2f2Part0037)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0039 : Tree := (.split [o19x2082, o19x2304, o19x1702,
    o19x2371, o19x2369, o19x1706, o19x2326, o19x1660,
   o19x1710, o19x2368, o19x1711, o19x1712, o19x2156, o19x2043, o19x2372, o19x1719, o19x2148,
   o19x2331, o19x2050, o19x2051, o19x1876, o19x2373, o19x2374, o19x2077] q19x2f2Part0031
    q19x2f2Part0032 q19x2f2Part0033 q19x2f2Part0038)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0040 : Tree := (.split [o19x1724, o19x1703, o19x1704,
    o19x1708, o19x1966, o19x1662, o19x2354,
    o19x1713, o19x2091, o19x1663, o19x1774, o19x1971, o19x1949, o19x2355, o19x1718, o19x1776,
    o19x1991, o19x1956, o19x2356, o19x1981, o19x1778, o19x1779, o19x1780, o19x1957, o19x2357,
    o19x1992, o19x2358, o19x2359, o19x1748, o19x1781, o19x2170, o19x2360, o19x1987, o19x1846,
    o19x2105, o19x1945, o19x2361] q19x2f2Part0000 q19x2f2Part0005 q19x2f2Part0026
    q19x2f2Part0039)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0041 : Tree := (.leaf [o19x1955])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0042 : Tree := (.leaf [o19x1955])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0044 : Tree := (.leaf [o19x1955])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0045 : Tree := (.split [o19x1655, o19x1728, o19x1659,
    o19x1791, o19x1968] q19x2f2Part0041 q19x2f2Part0042 q19x2f2Part0043 q19x2f2Part0044)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0046 : Tree := (.leaf [o19x1669])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0049 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0050 : Tree := (.split [o19x1655,o19x1728,o19x1791,o19x1968]
    q19x2f2Part0046 q19x2f2Part0047 q19x2f2Part0048 q19x2f2Part0049)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0051 : Tree := (.leaf [o19x1655,o19x1728])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0052 : Tree := (.leaf [o19x1655,o19x1728])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0053 : Tree := (.leaf [o19x2279,o19x2048,o19x2366,o19x1996])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0054 : Tree := (.leaf [o19x1655,o19x1728,o19x2291])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0055 : Tree := (.split
    [o19x1704,o19x1791,o19x1968,o19x1778,o19x2385] q19x2f2Part0051 q19x2f2Part0052
    q19x2f2Part0053 q19x2f2Part0054)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0056 : Tree := (.leaf [o19x1659,o19x1710,o19x1955])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0057 : Tree := (.leaf [o19x1659,o19x1791])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0058 : Tree := (.leaf [o19x1791,o19x2291])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0059 : Tree := (.leaf [o19x1710,o19x1955,o19x1681])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0060 : Tree := (.split [o19x1655,o19x1728,o19x1778]
    q19x2f2Part0056 q19x2f2Part0057 q19x2f2Part0058 q19x2f2Part0059)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0061 : Tree := (.split [o19x1750, o19x1703, o19x1974,
    o19x1730, o19x1713, o19x1663, o19x1790,
   o19x1664, o19x1971, o19x1670, o19x1752, o19x1776, o19x1991, o19x1734, o19x1785, o19x1779,
   o19x1795, o19x1935, o19x1989, o19x1962, o19x2362, o19x1781, o19x1987, o19x1978, o19x2384,
   o19x1953] q19x2f2Part0045 q19x2f2Part0050 q19x2f2Part0055 q19x2f2Part0060)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0062 : Tree := (.leaf [o19x1655])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0063 : Tree := (.leaf [o19x1655,o19x1990,o19x1916,o19x1999])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0064 : Tree := (.leaf [o19x1990,o19x1916,o19x1999])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0065 : Tree := (.leaf [o19x1655,o19x1971])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0066 : Tree := (.split [o19x1728, o19x1791, o19x1936]
    q19x2f2Part0062 q19x2f2Part0063 q19x2f2Part0064 q19x2f2Part0065)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0067 : Tree := (.leaf [o19x1728])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0068 : Tree := (.leaf [o19x2002])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0069 : Tree := (.leaf [o19x2144,o19x2002])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0070 : Tree := (.leaf [o19x2144,o19x2002])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0071 : Tree := (.split [o19x1984,o19x1990,o19x1841,o19x1936]
    q19x2f2Part0067 q19x2f2Part0068 q19x2f2Part0069 q19x2f2Part0070)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0072 : Tree := (.leaf [o19x1704])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0073 : Tree := (.leaf [o19x2347])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0074 : Tree := (.leaf [o19x2269,o19x2247])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0075 : Tree := (.leaf [o19x1704,o19x1971,o19x2247])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0076 : Tree := (.split
    [o19x1984,o19x1990,o19x2144,o19x1936,o19x2386,o19x2002] q19x2f2Part0072 q19x2f2Part0073
    q19x2f2Part0074 q19x2f2Part0075)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0077 : Tree := (.leaf [o19x1791])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0078 : Tree := (.leaf [o19x1984,o19x1990,o19x2144])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0079 : Tree := (.leaf [o19x1984,o19x1990,o19x2247,o19x2144])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0080 : Tree := (.leaf [o19x1791,o19x2144])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0081 : Tree := (.split
    [o19x1704,o19x1971,o19x2279,o19x1936,o19x2366,o19x2170] q19x2f2Part0077 q19x2f2Part0078
    q19x2f2Part0079 q19x2f2Part0080)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0082 : Tree := (.split [o19x1724, o19x1703, o19x1974,
    o19x1730, o19x1713, o19x1790, o19x1664, o19x1967,
   o19x1670, o19x1968, o19x1752, o19x1776, o19x1991, o19x1734, o19x1975, o19x1779, o19x1735,
   o19x1935, o19x1989, o19x2362, o19x1809, o19x1781, o19x2385, o19x1996, o19x1988, o19x1969,
   o19x1987, o19x1978, o19x1953] q19x2f2Part0066 q19x2f2Part0071 q19x2f2Part0076
    q19x2f2Part0081)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0083 : Tree := (.leaf [o19x1713, o19x2048])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0084 : Tree := (.leaf [o19x1713,o19x2386])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0085 : Tree := (.leaf [o19x2048])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0086 : Tree := (.leaf [o19x1713,o19x2048])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0087 : Tree := (.split [o19x1990,
   o19x1664, o19x1991, o19x2391, o19x1781] q19x2f2Part0083 q19x2f2Part0084 q19x2f2Part0085
    q19x2f2Part0086)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0088 : Tree := (.leaf [o19x1991])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0092 : Tree := (.split
    [o19x2177,o19x1990,o19x1664,o19x2305,o19x2386,o19x1761] q19x2f2Part0088 q19x2f2Part0089
    q19x2f2Part0090 q19x2f2Part0091)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0093 : Tree := (.leaf [o19x1664,o19x2386,o19x1761])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0094 : Tree := (.leaf [o19x1886,o19x1761])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0095 : Tree := (.leaf [o19x2392,o19x1761])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0096 : Tree := (.leaf [o19x2048])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0097 : Tree := (.split [o19x2177,o19x1990,o19x2092,o19x2305]
    q19x2f2Part0093 q19x2f2Part0094 q19x2f2Part0095 q19x2f2Part0096)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0098 : Tree := (.leaf [o19x2177,o19x1664])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0099 : Tree := (.leaf [o19x2177,o19x1664])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0100 : Tree := (.leaf [o19x2177])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0101 : Tree := (.leaf [o19x2177])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0102 : Tree := (.split
    [o19x1990,o19x2092,o19x2048,o19x2305,o19x2391] q19x2f2Part0098 q19x2f2Part0099
    q19x2f2Part0100 q19x2f2Part0101)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0103 : Tree := (.split [o19x1724, o19x1984, o19x1974,
    o19x2126, o19x2269, o19x2042, o19x2296, o19x2247,
   o19x1776, o19x2144, o19x1719, o19x1735, o19x2347, o19x2387, o19x2000, o19x2362, o19x1977,
   o19x1996, o19x2170, o19x1988, o19x2388, o19x2389, o19x1987, o19x2390] q19x2f2Part0087
    q19x2f2Part0092 q19x2f2Part0097 q19x2f2Part0102)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0104 : Tree := (.leaf [o19x1728])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0105 : Tree := (.leaf [o19x1734,o19x2362])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0106 : Tree := (.leaf [o19x2388])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0107 : Tree := (.leaf [o19x2175,o19x2356])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0108 : Tree := (.split [o19x1703, o19x1974,
   o19x2086, o19x1730, o19x1713, o19x1663, o19x1790, o19x1664, o19x1718, o19x1989, o19x1726,
   o19x2366, o19x2009, o19x1748, o19x2398, o19x2100, o19x1781, o19x2399, o19x2389, o19x2360,
   o19x2400] q19x2f2Part0104 q19x2f2Part0105 q19x2f2Part0106 q19x2f2Part0107)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0109 : Tree := (.leaf [o19x1718, o19x2362])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0110 : Tree := (.leaf [o19x2144,o19x2362,o19x1996])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0111 : Tree := (.leaf [o19x2144,o19x2000,o19x2362,o19x1996])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0112 : Tree := (.leaf [o19x1703,o19x2086,o19x1718,o19x1748])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0113 : Tree := (.split [o19x1974, o19x1730, o19x1713,
    o19x1790, o19x1664, o19x1828, o19x2247, o19x1991,
   o19x1734, o19x1989, o19x2347, o19x1726, o19x2366, o19x1781, o19x2385, o19x1988, o19x1969,
   o19x2389, o19x1978] q19x2f2Part0109 q19x2f2Part0110 q19x2f2Part0111 q19x2f2Part0112)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0114 : Tree := (.leaf [o19x1713, o19x1790, o19x1664,
    o19x2043, o19x1781])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0115 : Tree := (.leaf
    [o19x1984,o19x1664,o19x2305,o19x2362,o19x1781])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0116 : Tree := (.leaf [o19x1984,o19x2305,o19x2362])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0117 : Tree := (.leaf
    [o19x1790,o19x2111,o19x2043,o19x2305,o19x1781,o19x2400])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0118 : Tree := (.split [o19x1974, o19x2086, o19x2126,
    o19x2092, o19x1828, o19x2247, o19x2144, o19x2401,
   o19x2347, o19x2370, o19x2366, o19x2000, o19x2100, o19x1996, o19x1988, o19x2388, o19x2389]
    q19x2f2Part0114 q19x2f2Part0115 q19x2f2Part0116 q19x2f2Part0117)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0119 : Tree := (.leaf [o19x2107, o19x2175, o19x1713,
    o19x1663, o19x2356])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0120 : Tree := (.leaf
    [o19x1974,o19x2126,o19x1713,o19x1663,o19x1989,o19x2388])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0121 : Tree := (.leaf
    [o19x2126,o19x2148,o19x1988,o19x2388,o19x2389,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0122 : Tree := (.leaf [o19x2082,o19x2107,o19x2049,o19x2356])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0123 : Tree := (.split [o19x1703, o19x2086, o19x1790,
    o19x2156, o19x2043, o19x1718, o19x2247, o19x2347,
   o19x2357, o19x1992, o19x2366, o19x2009, o19x1748, o19x2100, o19x1781, o19x2385, o19x2400,
   o19x2105, o19x2402] q19x2f2Part0119 q19x2f2Part0120 q19x2f2Part0121 q19x2f2Part0122)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0124 : Tree := (.split [o19x1724, o19x1704, o19x1971,
    o19x2279, o19x1967, o19x1752, o19x1776, o19x2048,
   o19x1719, o19x2095, o19x1779, o19x1795, o19x1876, o19x2393, o19x2291, o19x2394, o19x2170,
   o19x2395, o19x2396, o19x2397, o19x1987, o19x1943, o19x2365] q19x2f2Part0108 q19x2f2Part0113
    q19x2f2Part0118 q19x2f2Part0123)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0125 : Tree := (.split [o19x1723, o19x2294, o19x1970,
    o19x1767, o19x1705, o19x1966, o19x1773, o19x1662,
   o19x2354, o19x2299, o19x1948, o19x1950, o19x1980, o19x1981, o19x1957, o19x1722, o19x1765,
   o19x2367, o19x2376, o19x1997, o19x2377, o19x2246, o19x2378, o19x2379, o19x2364, o19x1986,
   o19x2380, o19x2102, o19x2381, o19x2382, o19x1691, o19x1692, o19x2383, o19x1958, o19x1952,
   o19x2080] q19x2f2Part0061 q19x2f2Part0082 q19x2f2Part0103 q19x2f2Part0124)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0126 : Tree := (.leaf [o19x2082, o19x2083, o19x1703,
    o19x2043, o19x2356])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0127 : Tree := (.leaf [o19x1703,o19x2043,o19x2388])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0128 : Tree := (.leaf [o19x2083,o19x2087,o19x1713])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0129 : Tree := (.leaf
    [o19x2082,o19x2083,o19x1703,o19x2087,o19x2356])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0130 : Tree := (.split [o19x2107, o19x1767, o19x2089,
    o19x1662, o19x1774,
   o19x1752, o19x2272, o19x2049, o19x2170, o19x2379, o19x1692, o19x1952, o19x2400] q19x2f2Part0126
    q19x2f2Part0127 q19x2f2Part0128 q19x2f2Part0129)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0131 : Tree := (.leaf [o19x1974,
   o19x2111, o19x1752, o19x2401, o19x1748, o19x2388, o19x2400])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0132 : Tree := (.leaf
    [o19x1984,o19x1974,o19x2177,o19x2275,o19x2388])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0133 : Tree := (.leaf
    [o19x1984,o19x2083,o19x2177,o19x2275,o19x2400])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0134 : Tree := (.leaf
    [o19x1984,o19x2083,o19x2177,o19x2275,o19x2049])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0135 : Tree := (.split [o19x1767, o19x1662, o19x2299,
    o19x2411, o19x2208, o19x2144, o19x1981, o19x1777,
   o19x2000, o19x2412, o19x2170, o19x2379, o19x1691, o19x1952, o19x2413] q19x2f2Part0131
    q19x2f2Part0132 q19x2f2Part0133 q19x2f2Part0134)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0136 : Tree := (.leaf [o19x1662])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0137 : Tree := (.leaf [o19x1662])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0138 : Tree := (.leaf [o19x2067])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0139 : Tree := (.leaf [o19x2038,o19x2067])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0140 : Tree := (.split [o19x1984, o19x2083, o19x1767,
    o19x2087, o19x2177, o19x2208, o19x2275, o19x2144,
   o19x2049, o19x1777, o19x2322, o19x2400] q19x2f2Part0136 q19x2f2Part0137 q19x2f2Part0138
    q19x2f2Part0139)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0141 : Tree := (.leaf [o19x2082, o19x1766])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0142 : Tree := (.leaf [o19x2082,o19x2177])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0143 : Tree := (.leaf [o19x2082,o19x2177])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0144 : Tree := (.leaf [o19x2082,o19x1766])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0145 : Tree := (.split [o19x2083, o19x2414, o19x2087,
    o19x2089, o19x1713, o19x1774, o19x2272, o19x2049,
   o19x2415, o19x2067, o19x2322, o19x2400] q19x2f2Part0141 q19x2f2Part0142 q19x2f2Part0143
    q19x2f2Part0144)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0146 : Tree := (.split [o19x1970, o19x2086, o19x1705,
    o19x2039, o19x1966, o19x2354, o19x2372,
   o19x1876, o19x2366, o19x1765, o19x2394, o19x2100, o19x2396, o19x2408, o19x2157, o19x2409,
   o19x1943, o19x2410, o19x2383] q19x2f2Part0130 q19x2f2Part0135 q19x2f2Part0140
    q19x2f2Part0145)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0147 : Tree := (.leaf [o19x2208, o19x2100])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0148 : Tree := (.leaf [o19x2387,o19x1977])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0149 : Tree := (.leaf [o19x2208,o19x2387,o19x1977])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0150 : Tree := (.leaf [o19x2208,o19x2148])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0151 : Tree := (.split [o19x1974, o19x1767, o19x1990,
    o19x1662,
   o19x1735, o19x2394] q19x2f2Part0147 q19x2f2Part0148 q19x2f2Part0149 q19x2f2Part0150)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0152 : Tree := (.leaf [o19x1767])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0153 : Tree := (.leaf [o19x1767,o19x1761])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0154 : Tree := (.leaf [o19x2208])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0155 : Tree := (.leaf [o19x1767,o19x2208])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0156 : Tree := (.split [o19x1974, o19x1990, o19x1662,
    o19x1849, o19x1934, o19x1735, o19x2387, o19x1977,
   o19x1986] q19x2f2Part0152 q19x2f2Part0153 q19x2f2Part0154 q19x2f2Part0155)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0158 : Tree := (.leaf [o19x2416])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0159 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0160 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0161 : Tree := (.split [o19x1974, o19x1990, o19x1662,
    o19x1849, o19x2208, o19x1934, o19x1735, o19x2387,
   o19x2306, o19x1986] q19x2f2Part0157 q19x2f2Part0158 q19x2f2Part0159 q19x2f2Part0160)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0162 : Tree := (.leaf [o19x1662,o19x2148,o19x1735])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0163 : Tree := (.leaf [o19x1990,o19x1662,o19x1735,o19x2306])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0164 : Tree := (.leaf [o19x1990,o19x1662,o19x2148,o19x1735])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0165 : Tree := (.leaf [o19x2087,o19x2148,o19x1735,o19x2067])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0166 : Tree := (.split
    [o19x2083,o19x2208,o19x2290,o19x2417,o19x2400] q19x2f2Part0162 q19x2f2Part0163
    q19x2f2Part0164 q19x2f2Part0165)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0167 : Tree := (.split [o19x1984, o19x1970, o19x1705,
    o19x2177, o19x1966, o19x1754, o19x2354, o19x2299,
   o19x2111, o19x2288, o19x2275, o19x2144, o19x1975, o19x1777, o19x1876, o19x2000, o19x2362,
   o19x2412, o19x1688, o19x1952, o19x2413] q19x2f2Part0151 q19x2f2Part0156 q19x2f2Part0161
    q19x2f2Part0166)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0168 : Tree := (.leaf [o19x2322])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0169 : Tree := (.leaf [o19x2280,o19x2392])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0170 : Tree := (.leaf [o19x2040,o19x2280])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0171 : Tree := (.leaf [o19x2040,o19x2280])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0172 : Tree := (.split [o19x2087, o19x2418] q19x2f2Part0168
    q19x2f2Part0169 q19x2f2Part0170 q19x2f2Part0171)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0173 : Tree := (.leaf [o19x2087,o19x1735,o19x2418])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0174 : Tree := (.leaf [o19x1735])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0175 : Tree := (.leaf [o19x2418])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0176 : Tree := (.leaf [o19x2087,o19x2418])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0177 : Tree := (.split [o19x2280,o19x2392] q19x2f2Part0173
    q19x2f2Part0174 q19x2f2Part0175 q19x2f2Part0176)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0178 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0182 : Tree := (.split [o19x2087,o19x2040,o19x2280,o19x2116]
    q19x2f2Part0178 q19x2f2Part0179 q19x2f2Part0180 q19x2f2Part0181)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0187 : Tree := (.split [o19x2087,o19x2040,o19x2280,o19x2116]
    q19x2f2Part0183 q19x2f2Part0184 q19x2f2Part0185 q19x2f2Part0186)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0188 : Tree := (.split [o19x1984, o19x2083, o19x1970,
    o19x2086, o19x2108, o19x2177, o19x2354, o19x2299,
   o19x2258, o19x2296, o19x2111, o19x2208, o19x2288, o19x2144, o19x1777, o19x2127, o19x2000,
   o19x2290, o19x2067, o19x2306, o19x2400] q19x2f2Part0172 q19x2f2Part0177 q19x2f2Part0182
    q19x2f2Part0187)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0189 : Tree := (.leaf [o19x1970, o19x2177])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0190 : Tree := (.leaf [o19x1970,o19x2177])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0191 : Tree := (.leaf [o19x1970,o19x2177])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0192 : Tree := (.leaf [o19x1984,o19x1774])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0193 : Tree := (.split [o19x2082, o19x1705, o19x2096,
    o19x2366, o19x2157] q19x2f2Part0189 q19x2f2Part0190 q19x2f2Part0191 q19x2f2Part0192)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0194 : Tree := (.leaf [o19x2157])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0195 : Tree := (.leaf [o19x2111,o19x2157])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0196 : Tree := (.leaf [o19x2111])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0197 : Tree := (.leaf [o19x2116,o19x2157])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0198 : Tree := (.split [o19x1984,o19x1970,o19x2177]
    q19x2f2Part0194 q19x2f2Part0195 q19x2f2Part0196 q19x2f2Part0197)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0199 : Tree := (.leaf [o19x2157])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0203 : Tree := (.split [o19x1984,o19x1970,o19x2177,o19x2116]
    q19x2f2Part0199 q19x2f2Part0200 q19x2f2Part0201 q19x2f2Part0202)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0205 : Tree := (.leaf [o19x2177])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0208 : Tree := (.split
    [o19x1984,o19x2082,o19x2108,o19x2116,o19x2096,o19x2157] q19x2f2Part0204 q19x2f2Part0205
    q19x2f2Part0206 q19x2f2Part0207)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0209 : Tree := (.split [o19x2083, o19x2414, o19x2086,
    o19x2087, o19x2038, o19x2089, o19x2178, o19x2091,
   o19x2224, o19x2208, o19x2288, o19x1991, o19x2049, o19x1719, o19x2148, o19x2127, o19x2289,
   o19x2415, o19x2290, o19x2067, o19x2418, o19x2158, o19x2322, o19x1784, o19x2410, o19x2105]
    q19x2f2Part0193 q19x2f2Part0198 q19x2f2Part0203 q19x2f2Part0208)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0210 : Tree := (.split [o19x1723, o19x1750, o19x2126,
    o19x2269, o19x2257, o19x2156, o19x2092, o19x1948,
   o19x2042, o19x1967, o19x2403, o19x1950, o19x2247, o19x1980, o19x2048, o19x1957, o19x2347,
   o19x1992, o19x2370, o19x2149, o19x2312, o19x1985, o19x2292, o19x1997, o19x2395, o19x2404,
   o19x2313, o19x2405, o19x1998, o19x2389, o19x2406, o19x2397, o19x2380, o19x2407, o19x2301,
   o19x2402] q19x2f2Part0146 q19x2f2Part0167 q19x2f2Part0188 q19x2f2Part0209)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0211 : Tree := (.leaf [o19x1702, o19x1703, o19x1708])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0212 : Tree := (.leaf [o19x2371,o19x1703,o19x1708])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0213 : Tree := (.leaf [o19x1723,o19x2086,o19x2048,o19x1766])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0214 : Tree := (.leaf [o19x1723,o19x2085])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0215 : Tree := (.split [o19x1724, o19x2084, o19x1704,
    o19x1705, o19x2088, o19x2031, o19x2089, o19x2039, o19x2368,
   o19x1712, o19x2091, o19x2372, o19x2050, o19x2127, o19x1779, o19x2320, o19x2293] q19x2f2Part0211
    q19x2f2Part0212 q19x2f2Part0213 q19x2f2Part0214)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0216 : Tree := (.leaf [o19x1703])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0217 : Tree := (.leaf [o19x1703])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0218 : Tree := (.leaf [o19x2084])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0219 : Tree := (.leaf [o19x2084])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0220 : Tree := (.split [o19x1723, o19x1724, o19x1970,
    o19x2086, o19x1704, o19x1705, o19x2089, o19x2039,
   o19x2355, o19x2048, o19x2049, o19x1779, o19x1766, o19x2395, o19x2408] q19x2f2Part0216
    q19x2f2Part0217 q19x2f2Part0218 q19x2f2Part0219)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0221 : Tree := (.leaf [o19x1766])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0222 : Tree := (.leaf [o19x1766])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0225 : Tree := (.split [o19x2395] q19x2f2Part0221
    q19x2f2Part0222 q19x2f2Part0223 q19x2f2Part0224)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0226 : Tree := (.leaf [o19x1766])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0227 : Tree := (.leaf [o19x1766])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0228 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0229 : Tree := (.leaf [o19x1766])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0230 : Tree := (.split [o19x2414] q19x2f2Part0226
    q19x2f2Part0227 q19x2f2Part0228 q19x2f2Part0229)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0231 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0232 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0233 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0235 : Tree := (.split [o19x2414] q19x2f2Part0231
    q19x2f2Part0232 q19x2f2Part0233 q19x2f2Part0234)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0236 : Tree := (.leaf [o19x2395])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0237 : Tree := (.leaf [o19x2395])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0238 : Tree := (.leaf [o19x2037])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0239 : Tree := (.leaf [o19x2037])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0240 : Tree := (.split [] q19x2f2Part0236 q19x2f2Part0237
    q19x2f2Part0238 q19x2f2Part0239)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0241 : Tree := (.split [o19x1723, o19x1750, o19x2084,
    o19x2086, o19x2038, o19x2089, o19x2110, o19x2091,
   o19x2042, o19x2144, o19x2049, o19x2127, o19x2289, o19x2096, o19x2052, o19x2407] q19x2f2Part0225
    q19x2f2Part0230 q19x2f2Part0235 q19x2f2Part0240)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0242 : Tree := (.leaf [o19x1750])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0243 : Tree := (.leaf [o19x1750])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0244 : Tree := (.leaf [o19x1750])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0245 : Tree := (.leaf [o19x2341])
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0246 : Tree := (.split [o19x1723, o19x2084, o19x2085,
    o19x2086, o19x2088, o19x2089, o19x2110, o19x2090,
   o19x2091, o19x1948, o19x2042, o19x1972, o19x2093, o19x2106, o19x2297, o19x2049, o19x2127,
   o19x2289, o19x2096, o19x2052, o19x2098, o19x2320, o19x2101] q19x2f2Part0242 q19x2f2Part0243
    q19x2f2Part0244 q19x2f2Part0245)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0247 : Tree := (.split [o19x2082, o19x2083, o19x2304,
    o19x2087, o19x2326, o19x2298, o19x1966, o19x1713,
   o19x1774, o19x2156, o19x2092, o19x2161, o19x1715, o19x1716, o19x2403, o19x1949, o19x2224,
   o19x1991, o19x1719, o19x2356, o19x2148, o19x2095, o19x2051, o19x1720, o19x2222, o19x2419,
   o19x2373, o19x2358, o19x2065, o19x2104, o19x2099, o19x2370, o19x2393, o19x2312, o19x2420,
   o19x2157, o19x2421, o19x2422, o19x2077, o19x2423, o19x2308, o19x2105, o19x2155] q19x2f2Part0215
    q19x2f2Part0220 q19x2f2Part0241 q19x2f2Part0246)
/-- Generated certificate helper. -/
noncomputable def q19x2f2Part0248 : Tree := (.split [] q19x2f2Part0040 q19x2f2Part0125
    q19x2f2Part0210 q19x2f2Part0247)

/-- Generated certificate tree. -/
noncomputable def q19x2f2 : Tree := q19x2f2Part0248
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
