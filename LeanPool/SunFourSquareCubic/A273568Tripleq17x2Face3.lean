/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x2 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x2f3` for the tripleq17x2face3 case. -/
noncomputable def q17x2f3Part0000 : Tree := (.leaf [o17x1596, o17x1768, o17x1568,
    o17x1537, o17x1875])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0001 : Tree := (.leaf [o17x1596, o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0002 : Tree := (.leaf [o17x1596,o17x1720,o17x1751])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0003 : Tree := (.leaf [o17x1596,o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0004 : Tree := (.leaf [o17x1596,o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0005 : Tree := (.split [o17x1768, o17x1568, o17x1792,
    o17x1661, o17x1829, o17x2037, o17x1762, o17x1717,
   o17x2114, o17x1659, o17x1547, o17x1669, o17x1743, o17x2133, o17x1657, o17x2220, o17x1612,
   o17x1613, o17x1856, o17x1556, o17x1733, o17x1769, o17x1750] q17x2f3Part0001 q17x2f3Part0002
    q17x2f3Part0003 q17x2f3Part0004)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0006 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0007 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0009 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0010 : Tree := (.split [o17x1537, o17x1661, o17x1669,
    o17x1650, o17x1694, o17x1678, o17x2230] q17x2f3Part0006 q17x2f3Part0007 q17x2f3Part0008
    q17x2f3Part0009)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0011 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0012 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0014 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0015 : Tree := (.split [o17x1661, o17x1829, o17x1594,
    o17x1638, o17x1762, o17x1627, o17x1669, o17x1613,
   o17x1556, o17x1678, o17x2230] q17x2f3Part0011 q17x2f3Part0012 q17x2f3Part0013
    q17x2f3Part0014)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0016 : Tree := (.leaf [o17x1992, o17x2231,
   o17x2230])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0017 : Tree := (.leaf [o17x2049,o17x1742])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0018 : Tree := (.leaf [o17x1970,o17x2049,o17x1742])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0019 : Tree := (.leaf [o17x1767,o17x2049,o17x2232])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0020 : Tree := (.split [o17x2074, o17x2122, o17x1627,
    o17x1669, o17x1650, o17x1721] q17x2f3Part0016 q17x2f3Part0017 q17x2f3Part0018
    q17x2f3Part0019)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0021 : Tree := (.leaf [o17x2161])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0022 : Tree := (.leaf [o17x2230])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0023 : Tree := (.leaf [o17x1968])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0024 : Tree := (.leaf [o17x1968])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0025 : Tree := (.split
    [o17x2074,o17x2122,o17x1924,o17x2232,o17x1650,o17x1992,o17x1975] q17x2f3Part0021
    q17x2f3Part0022 q17x2f3Part0023 q17x2f3Part0024)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0026 : Tree := (.split [o17x1768, o17x2117, o17x1792,
    o17x1999, o17x2037, o17x1876, o17x2221, o17x1853,
   o17x1717, o17x1572, o17x1709, o17x2114, o17x2038, o17x1622, o17x1666, o17x1667, o17x1547,
   o17x1764, o17x2222, o17x2223, o17x2133, o17x1726, o17x2220, o17x2115, o17x2011, o17x2224,
   o17x1695, o17x1775, o17x2225, o17x2226, o17x2127, o17x2227, o17x2228, o17x2229] q17x2f3Part0010
    q17x2f3Part0015 q17x2f3Part0020 q17x2f3Part0025)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0027 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0028 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0029 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0030 : Tree := (.leaf [o17x2128,o17x2225])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0031 : Tree := (.split [o17x1596, o17x1642] q17x2f3Part0027
    q17x2f3Part0028 q17x2f3Part0029 q17x2f3Part0030)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0032 : Tree := (.leaf [o17x1596,o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0033 : Tree := (.leaf [o17x1768,o17x1792])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0034 : Tree := (.leaf [o17x1717])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0035 : Tree := (.leaf [o17x1968,o17x1717])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0036 : Tree := (.leaf [o17x1968,o17x1717])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0037 : Tree := (.leaf [o17x1968,o17x2130])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0038 : Tree := (.split
    [o17x1537,o17x2236,o17x1927,o17x1642,o17x1722] q17x2f3Part0034 q17x2f3Part0035
    q17x2f3Part0036 q17x2f3Part0037)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0039 : Tree := (.split [o17x2074, o17x2161, o17x2047,
    o17x1875, o17x2160, o17x1876, o17x1572, o17x1737,
   o17x2233, o17x1599, o17x1629, o17x1609, o17x2232, o17x1650, o17x2223, o17x2234, o17x1738,
   o17x1694, o17x2235, o17x1736, o17x1640] q17x2f3Part0031 q17x2f3Part0032 q17x2f3Part0033
    q17x2f3Part0038)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0040 : Tree := (.split [o17x1739, o17x1660, o17x1786,
    o17x1664, o17x1712, o17x1862, o17x1859,
    o17x2206, o17x1611, o17x1724, o17x2207, o17x1782, o17x2208, o17x2209, o17x1787, o17x1763,
    o17x2210, o17x2211, o17x2212, o17x2213, o17x1652, o17x2214, o17x2215, o17x2120, o17x1788,
    o17x1656, o17x1696, o17x1877, o17x2216, o17x2059, o17x1725, o17x2217, o17x1869, o17x2218,
    o17x2219, o17x1870] q17x2f3Part0000 q17x2f3Part0005 q17x2f3Part0026 q17x2f3Part0039)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0041 : Tree := (.leaf [o17x1686, o17x1546, o17x1687,
    o17x1612])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0042 : Tree := (.leaf [o17x1686,o17x1546,o17x1687,o17x1704])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0043 : Tree := (.leaf [o17x1546])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0044 : Tree := (.leaf [o17x1681])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0046 : Tree := (.leaf [o17x2226])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0047 : Tree := (.split [o17x1687,o17x2244,o17x2245]
    q17x2f3Part0043 q17x2f3Part0044 q17x2f3Part0045 q17x2f3Part0046)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0048 : Tree := (.leaf [o17x1686,o17x1546])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0049 : Tree := (.leaf [o17x1686,o17x1546])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0050 : Tree := (.leaf [o17x2244,o17x2226])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0051 : Tree := (.leaf [o17x1546,o17x1556])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0052 : Tree := (.split [o17x1568,o17x1764,o17x2246]
    q17x2f3Part0048 q17x2f3Part0049 q17x2f3Part0050 q17x2f3Part0051)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0053 : Tree := (.split [o17x1710, o17x1660, o17x1740,
    o17x1594, o17x1638, o17x1665, o17x1712,
   o17x2242, o17x2243, o17x1790, o17x1669, o17x1672, o17x2223, o17x1726, o17x1615, o17x1763,
   o17x2011, o17x1694, o17x1769, o17x1725, o17x1750, o17x1785, o17x1751, o17x2219] q17x2f3Part0041
    q17x2f3Part0042 q17x2f3Part0047 q17x2f3Part0052)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0054 : Tree := (.leaf [o17x1638, o17x2223, o17x1763,
    o17x1681])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0055 : Tree := (.leaf [o17x1638])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0057 : Tree := (.leaf [o17x2219])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0058 : Tree := (.leaf [o17x2219])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0059 : Tree := (.split [o17x1754,o17x2223,o17x1728,o17x1763]
    q17x2f3Part0055 q17x2f3Part0056 q17x2f3Part0057 q17x2f3Part0058)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0060 : Tree := (.leaf [o17x2223])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0061 : Tree := (.leaf [o17x2223])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0063 : Tree := (.leaf [o17x2223])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0064 : Tree := (.split [o17x1754,o17x2038,o17x1763,o17x2219]
    q17x2f3Part0060 q17x2f3Part0061 q17x2f3Part0062 q17x2f3Part0063)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0065 : Tree := (.leaf [o17x1681])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0066 : Tree := (.leaf [o17x1754])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0067 : Tree := (.leaf [o17x1754])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0069 : Tree := (.split [o17x2223,o17x1728,o17x1763,o17x2219]
    q17x2f3Part0065 q17x2f3Part0066 q17x2f3Part0067 q17x2f3Part0068)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0070 : Tree := (.split [o17x1739, o17x1660, o17x1740,
    o17x1686, o17x1594, o17x1723, o17x1606, o17x1702,
   o17x1712, o17x1755, o17x1758, o17x1704, o17x1726, o17x1615, o17x1759, o17x1695, o17x1756,
   o17x2247, o17x2127, o17x1751] q17x2f3Part0054 q17x2f3Part0059 q17x2f3Part0064
    q17x2f3Part0069)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0071 : Tree := (.leaf [o17x1999, o17x1702, o17x1726,
    o17x2011])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0072 : Tree := (.leaf [o17x2011])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0075 : Tree := (.leaf [o17x2011])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0076 : Tree := (.split [o17x1702,o17x1728,o17x1726]
    q17x2f3Part0072 q17x2f3Part0073 q17x2f3Part0074 q17x2f3Part0075)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0077 : Tree := (.leaf [o17x1999])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0078 : Tree := (.leaf [o17x1824,o17x1728])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0079 : Tree := (.leaf [o17x1615])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0080 : Tree := (.leaf [o17x1999])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0081 : Tree := (.split [o17x1702,o17x1765] q17x2f3Part0077
    q17x2f3Part0078 q17x2f3Part0079 q17x2f3Part0080)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0082 : Tree := (.leaf [o17x1702])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0083 : Tree := (.leaf [o17x1702])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0084 : Tree := (.leaf [o17x1702])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0086 : Tree := (.split [o17x1999,o17x1726,o17x2011]
    q17x2f3Part0082 q17x2f3Part0083 q17x2f3Part0084 q17x2f3Part0085)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0087 : Tree := (.split [o17x1754, o17x1739, o17x1740,
    o17x1594, o17x1818, o17x1723, o17x1976, o17x1939,
   o17x2038, o17x2242, o17x1755, o17x1758, o17x2245, o17x1695, o17x2226, o17x1785, o17x1751,
   o17x2219] q17x2f3Part0071 q17x2f3Part0076 q17x2f3Part0081 q17x2f3Part0086)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0088 : Tree := (.leaf [o17x1661, o17x1556])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0089 : Tree := (.leaf [o17x1723,o17x2244])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0090 : Tree := (.leaf [o17x1723,o17x2244])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0091 : Tree := (.leaf [o17x2117])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0092 : Tree := (.split [o17x1660, o17x1740, o17x1638,
    o17x1976, o17x1669, o17x2223, o17x1631, o17x1725, o17x1785] q17x2f3Part0088 q17x2f3Part0089
    q17x2f3Part0090 q17x2f3Part0091)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0093 : Tree := (.leaf [o17x1660, o17x1672])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0094 : Tree := (.leaf [o17x1818])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0095 : Tree := (.leaf [o17x1818])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0096 : Tree := (.leaf [o17x1660])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0097 : Tree := (.split [o17x1740, o17x1594, o17x1638,
    o17x1723, o17x1976, o17x1669, o17x2244, o17x2223,
   o17x1785] q17x2f3Part0093 q17x2f3Part0094 q17x2f3Part0095 q17x2f3Part0096)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0098 : Tree := (.leaf [o17x1660,
   o17x1876])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0099 : Tree := (.leaf [o17x1754,o17x1818])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0100 : Tree := (.leaf [o17x1754])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0101 : Tree := (.leaf [o17x1876,o17x1669,o17x1725])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0102 : Tree := (.split [o17x1740, o17x1976, o17x1939,
    o17x2244, o17x2248, o17x1785, o17x1751] q17x2f3Part0098 q17x2f3Part0099 q17x2f3Part0100
    q17x2f3Part0101)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0103 : Tree := (.leaf [o17x2117, o17x1650])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0104 : Tree := (.leaf [o17x1740,o17x2248])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0105 : Tree := (.leaf
    [o17x1939,o17x1738,o17x2248,o17x2249,o17x2250])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0106 : Tree := (.leaf [o17x2074,o17x1650])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0107 : Tree := (.split [o17x1660, o17x1876, o17x2049,
    o17x1976, o17x1669, o17x2244, o17x2007, o17x2209,
   o17x1725] q17x2f3Part0103 q17x2f3Part0104 q17x2f3Part0105 q17x2f3Part0106)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0108 : Tree := (.split [o17x1739, o17x1999, o17x1717,
    o17x2038, o17x1712, o17x2242, o17x1755, o17x1667,
   o17x1742, o17x2243, o17x1790, o17x1764, o17x1611, o17x2222, o17x1758, o17x2245, o17x1726,
   o17x1763, o17x2011, o17x1695, o17x1769, o17x2226, o17x2127, o17x2227, o17x2219] q17x2f3Part0092
    q17x2f3Part0097 q17x2f3Part0102 q17x2f3Part0107)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0109 : Tree := (.split [o17x1768, o17x1792, o17x2048,
    o17x1829, o17x1711, o17x2019, o17x1741, o17x2037,
   o17x1762, o17x1627, o17x1713, o17x1622, o17x1666, o17x1859, o17x1743, o17x1744, o17x2237,
   o17x1745, o17x2133, o17x1720, o17x1729, o17x1613, o17x2238, o17x1721, o17x1791, o17x1676,
   o17x1733, o17x2239, o17x2240, o17x2241, o17x2216, o17x2059, o17x2231, o17x1749, o17x1834,
   o17x1870] q17x2f3Part0053 q17x2f3Part0070 q17x2f3Part0087 q17x2f3Part0108)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0110 : Tree := (.leaf [o17x2074, o17x1968, o17x1660])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0111 : Tree := (.leaf [o17x1660,o17x1829,o17x1669,o17x2237])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0112 : Tree := (.leaf [o17x1968,o17x2260,o17x2023])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0113 : Tree := (.leaf [o17x2074,o17x1968,o17x1660])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0114 : Tree := (.split [o17x2122, o17x1627, o17x1876,
   o17x1924, o17x1622, o17x1667, o17x1859, o17x2004, o17x1611, o17x1721, o17x2248, o17x2259,
   o17x2249] q17x2f3Part0110 q17x2f3Part0111 q17x2f3Part0112 q17x2f3Part0113)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0115 : Tree := (.leaf [o17x1740,
   o17x1829, o17x1876])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0116 : Tree := (.leaf [o17x1754,o17x1829,o17x1785,o17x1751])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0117 : Tree := (.leaf [o17x1754,o17x1968])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0118 : Tree := (.leaf [o17x1754,o17x1968])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0119 : Tree := (.split [o17x1627, o17x2051, o17x2242,
    o17x1622, o17x1667, o17x1689, o17x1743, o17x1726,
   o17x2077, o17x1721, o17x2261, o17x2248, o17x2023, o17x1733, o17x2059] q17x2f3Part0115
    q17x2f3Part0116 q17x2f3Part0117 q17x2f3Part0118)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0120 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0121 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0124 : Tree := (.split
    [o17x1754,o17x1968,o17x1627,o17x1859,o17x2077,o17x2059,o17x2107] q17x2f3Part0120
    q17x2f3Part0121 q17x2f3Part0122 q17x2f3Part0123)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0125 : Tree := (.leaf [o17x2074, o17x1627])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0126 : Tree := (.leaf [o17x2074,o17x1627])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0127 : Tree := (.leaf [o17x2074,o17x2039])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0128 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0129 : Tree := (.split [o17x1968, o17x2260, o17x1883,
    o17x1876, o17x2051, o17x1967, o17x2077, o17x2248,
   o17x2023] q17x2f3Part0125 q17x2f3Part0126 q17x2f3Part0127 q17x2f3Part0128)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0130 : Tree := (.split [o17x1792,
   o17x1711, o17x2019, o17x1999, o17x1666, o17x1742, o17x1790, o17x2222, o17x1745, o17x1738,
   o17x2256, o17x2257, o17x2011, o17x2258, o17x2127] q17x2f3Part0114 q17x2f3Part0119
    q17x2f3Part0124 q17x2f3Part0129)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0131 : Tree := (.leaf [o17x1829, o17x1738,
   o17x1726, o17x2011, o17x1785, o17x1751])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0132 : Tree := (.leaf [o17x1829,o17x1702,o17x2011,o17x1751])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0133 : Tree := (.leaf [o17x1702,o17x2107])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0134 : Tree := (.leaf [o17x1667,o17x1738,o17x2011])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0135 : Tree := (.split [o17x1740, o17x1818, o17x1743]
    q17x2f3Part0131 q17x2f3Part0132 q17x2f3Part0133 q17x2f3Part0134)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0136 : Tree := (.leaf [o17x1829,o17x1751])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0137 : Tree := (.leaf [o17x1829,o17x1751])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0138 : Tree := (.leaf [o17x1776,o17x2094])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0140 : Tree := (.split
    [o17x1740,o17x1686,o17x1702,o17x1743,o17x1765] q17x2f3Part0136 q17x2f3Part0137
    q17x2f3Part0138 q17x2f3Part0139)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0141 : Tree := (.leaf [o17x1765])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0142 : Tree := (.leaf [o17x1776,o17x1765])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0143 : Tree := (.leaf [o17x1968,o17x1776])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0144 : Tree := (.leaf [o17x1968,o17x1776])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0145 : Tree := (.split
    [o17x1740,o17x1686,o17x1702,o17x1743,o17x2107] q17x2f3Part0141 q17x2f3Part0142
    q17x2f3Part0143 q17x2f3Part0144)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0146 : Tree := (.leaf [o17x1743])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0147 : Tree := (.leaf [o17x1743])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0148 : Tree := (.leaf [o17x1743])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0149 : Tree := (.leaf [o17x2011])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0150 : Tree := (.split [o17x1968,o17x2056,o17x2107]
    q17x2f3Part0146 q17x2f3Part0147 q17x2f3Part0148 q17x2f3Part0149)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0151 : Tree := (.split [o17x1754, o17x1792, o17x1711,
    o17x2019, o17x1627, o17x2051, o17x1859, o17x2222,
   o17x2237, o17x1745, o17x2262, o17x2263, o17x2257, o17x2077, o17x1721, o17x2248, o17x2058,
   o17x2059, o17x2127] q17x2f3Part0135 q17x2f3Part0140 q17x2f3Part0145 q17x2f3Part0150)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0152 : Tree := (.leaf [o17x1859, o17x2263])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0153 : Tree := (.leaf [o17x1859,o17x2263])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0154 : Tree := (.leaf [o17x2263])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0155 : Tree := (.leaf [o17x1885,o17x2060])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0156 : Tree := (.split [o17x2264] q17x2f3Part0152
    q17x2f3Part0153 q17x2f3Part0154 q17x2f3Part0155)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0160 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0161 : Tree := (.split [o17x1776,o17x1859,o17x2263]
    q17x2f3Part0157 q17x2f3Part0158 q17x2f3Part0159 q17x2f3Part0160)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0162 : Tree := (.leaf [o17x1882])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0163 : Tree := (.leaf [o17x1776])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0164 : Tree := (.leaf [o17x1882])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0165 : Tree := (.leaf [o17x1882])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0166 : Tree := (.split [o17x2263,o17x2265,o17x2264]
    q17x2f3Part0162 q17x2f3Part0163 q17x2f3Part0164 q17x2f3Part0165)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0171 : Tree := (.split [o17x1882,o17x1885,o17x2060]
    q17x2f3Part0167 q17x2f3Part0168 q17x2f3Part0169 q17x2f3Part0170)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0172 : Tree := (.split [o17x1754, o17x1968, o17x1792,
    o17x1711, o17x1686, o17x2019, o17x2051, o17x2004,
   o17x2006, o17x2039, o17x2116, o17x2011, o17x2077, o17x2059, o17x1750] q17x2f3Part0156
    q17x2f3Part0161 q17x2f3Part0166 q17x2f3Part0171)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0173 : Tree := (.leaf [o17x1792, o17x1876,
   o17x1745])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0174 : Tree := (.leaf [o17x1745,o17x2039,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0175 : Tree := (.leaf [o17x1792,o17x2039,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0176 : Tree := (.leaf [o17x1754,o17x1978,o17x2111])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0177 : Tree := (.split [o17x2074, o17x1981] q17x2f3Part0173
    q17x2f3Part0174 q17x2f3Part0175 q17x2f3Part0176)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0178 : Tree := (.leaf [o17x1745])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0179 : Tree := (.leaf [o17x1745])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0182 : Tree := (.split
    [o17x1754,o17x1792,o17x1711,o17x1883,o17x2039,o17x2059] q17x2f3Part0178 q17x2f3Part0179
    q17x2f3Part0180 q17x2f3Part0181)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0185 : Tree := (.leaf [o17x1882])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0186 : Tree := (.leaf [o17x1978])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0187 : Tree := (.split
    [o17x1754,o17x1792,o17x1885,o17x2039,o17x1981,o17x2059] q17x2f3Part0183 q17x2f3Part0184
    q17x2f3Part0185 q17x2f3Part0186)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0188 : Tree := (.leaf [o17x2111])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0189 : Tree := (.leaf [o17x2039])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0190 : Tree := (.leaf [o17x2039,o17x2062])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0191 : Tree := (.leaf [o17x2062,o17x2111])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0192 : Tree := (.split
    [o17x1754,o17x2074,o17x1978,o17x1932,o17x2057] q17x2f3Part0188 q17x2f3Part0189
    q17x2f3Part0190 q17x2f3Part0191)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0193 : Tree := (.split [o17x1968, o17x2260, o17x2019,
    o17x1999, o17x2075, o17x2051, o17x1924, o17x1892,
   o17x1790, o17x2004, o17x1967, o17x1738, o17x2006, o17x2256, o17x2011, o17x2077, o17x2261,
   o17x2023, o17x2266, o17x2127] q17x2f3Part0177 q17x2f3Part0182 q17x2f3Part0187
    q17x2f3Part0192)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0194 : Tree := (.split [o17x1768, o17x1710, o17x1741,
    o17x2033, o17x2037, o17x1762, o17x2221, o17x2049,
   o17x1757, o17x1972, o17x1976, o17x1939, o17x2038, o17x1755, o17x2243, o17x2003, o17x1758,
   o17x2251, o17x2245, o17x1770, o17x2252, o17x2076, o17x2253, o17x2055, o17x1695, o17x1906,
   o17x1835, o17x2250, o17x2226, o17x2254, o17x1834, o17x1870, o17x2255] q17x2f3Part0130
    q17x2f3Part0151 q17x2f3Part0172 q17x2f3Part0193)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0195 : Tree := (.leaf [o17x1660, o17x1882, o17x2130,
    o17x1893])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0196 : Tree := (.leaf [o17x1882,o17x1717,o17x1893])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0197 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0198 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0199 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0200 : Tree := (.split [o17x1660,o17x1792] q17x2f3Part0196
    q17x2f3Part0197 q17x2f3Part0198 q17x2f3Part0199)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0201 : Tree := (.leaf [o17x1660])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0202 : Tree := (.leaf [o17x1660])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0203 : Tree := (.leaf [o17x1792])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0204 : Tree := (.leaf [o17x1880,o17x2014])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0205 : Tree := (.split [o17x1768,o17x2130] q17x2f3Part0201
    q17x2f3Part0202 q17x2f3Part0203 q17x2f3Part0204)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0206 : Tree := (.leaf [o17x1792])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0207 : Tree := (.leaf [o17x1792])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0210 : Tree := (.split [o17x1768,o17x1880,o17x1607]
    q17x2f3Part0206 q17x2f3Part0207 q17x2f3Part0208 q17x2f3Part0209)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0211 : Tree := (.split [o17x1739, o17x1881, o17x1883,
    o17x1876, o17x1572, o17x1923,
   o17x1932, o17x1994, o17x1933, o17x2243, o17x1579, o17x2274, o17x2111, o17x2235, o17x2205,
   o17x1943, o17x2215] q17x2f3Part0195 q17x2f3Part0200 q17x2f3Part0205 q17x2f3Part0210)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0212 : Tree := (.leaf [o17x1881])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0213 : Tree := (.leaf [o17x1881])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0214 : Tree := (.leaf [o17x1881])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0215 : Tree := (.leaf [o17x1881])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0216 : Tree := (.split [o17x1660, o17x1883, o17x1923,
    o17x2111, o17x1992, o17x2216, o17x1725] q17x2f3Part0212 q17x2f3Part0213 q17x2f3Part0214
    q17x2f3Part0215)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0217 : Tree := (.leaf [o17x1627,o17x1713,o17x1725])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0218 : Tree := (.leaf [o17x1829,o17x1972,o17x1742,o17x1721])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0219 : Tree := (.leaf [o17x1881,o17x1627])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0220 : Tree := (.leaf [o17x1881,o17x1923])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0221 : Tree := (.split [o17x1660,o17x2049,o17x1667,o17x2228]
    q17x2f3Part0217 q17x2f3Part0218 q17x2f3Part0219 q17x2f3Part0220)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0222 : Tree := (.leaf [o17x1923])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0223 : Tree := (.leaf [o17x1745])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0224 : Tree := (.leaf [o17x1923])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0225 : Tree := (.leaf [o17x1923])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0226 : Tree := (.split [o17x1660,o17x1881,o17x1883,o17x2111]
    q17x2f3Part0222 q17x2f3Part0223 q17x2f3Part0224 q17x2f3Part0225)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0227 : Tree := (.leaf [o17x1660])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0228 : Tree := (.leaf [o17x1660])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0229 : Tree := (.leaf [o17x1660])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0230 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0231 : Tree := (.split
    [o17x1881,o17x1883,o17x1923,o17x1622,o17x1579,o17x2111] q17x2f3Part0227 q17x2f3Part0228
    q17x2f3Part0229 q17x2f3Part0230)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0232 : Tree := (.split [o17x1768, o17x1739, o17x1792,
    o17x1767, o17x2019, o17x1999, o17x1741, o17x1876,
   o17x2221, o17x1853, o17x2038, o17x1994, o17x1755, o17x1790, o17x2059, o17x2266] q17x2f3Part0216
    q17x2f3Part0221 q17x2f3Part0226 q17x2f3Part0231)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0233 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0235 : Tree := (.leaf [o17x1770])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0236 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0237 : Tree := (.split [o17x1978, o17x1923, o17x2130]
    q17x2f3Part0233 q17x2f3Part0234 q17x2f3Part0235 q17x2f3Part0236)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0238 : Tree := (.leaf [o17x1923,o17x2215])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0239 : Tree := (.leaf [o17x1792,o17x1923])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0240 : Tree := (.leaf [o17x2057])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0241 : Tree := (.leaf [o17x1923,o17x2057])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0242 : Tree := (.split [o17x2260,o17x1876] q17x2f3Part0238
    q17x2f3Part0239 q17x2f3Part0240 q17x2f3Part0241)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0244 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0246 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0247 : Tree := (.split [o17x2260,o17x1978,o17x2062,o17x2057]
    q17x2f3Part0243 q17x2f3Part0244 q17x2f3Part0245 q17x2f3Part0246)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0248 : Tree := (.leaf [o17x2130])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0249 : Tree := (.leaf [o17x2130,o17x1770])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0250 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0251 : Tree := (.leaf [o17x1919,o17x2130])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0252 : Tree := (.split [o17x1978,o17x1923,o17x2057]
    q17x2f3Part0248 q17x2f3Part0249 q17x2f3Part0250 q17x2f3Part0251)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0253 : Tree := (.split [o17x1768, o17x1710, o17x1881,
    o17x1767, o17x2019, o17x1883, o17x1999, o17x1741,
   o17x2000, o17x1757, o17x1939, o17x1932, o17x2038, o17x1994, o17x1940, o17x2080, o17x2111,
   o17x2014] q17x2f3Part0237 q17x2f3Part0242 q17x2f3Part0247 q17x2f3Part0252)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0254 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0255 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0257 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0258 : Tree := (.split [o17x1710, o17x1882, o17x1572,
    o17x2275] q17x2f3Part0254 q17x2f3Part0255 q17x2f3Part0256 q17x2f3Part0257)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0259 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0260 : Tree := (.leaf [o17x2019])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0261 : Tree := (.leaf [o17x2019])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0262 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0263 : Tree := (.split [o17x1710,o17x2108,o17x2275,o17x2215]
    q17x2f3Part0259 q17x2f3Part0260 q17x2f3Part0261 q17x2f3Part0262)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0264 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0265 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0266 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0267 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0268 : Tree := (.split
    [o17x1710,o17x2019,o17x1741,o17x2079,o17x1940] q17x2f3Part0264 q17x2f3Part0265
    q17x2f3Part0266 q17x2f3Part0267)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0269 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0270 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0271 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0272 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0273 : Tree := (.split
    [o17x1882,o17x1940,o17x2108,o17x2275,o17x1945,o17x2203] q17x2f3Part0269 q17x2f3Part0270
    q17x2f3Part0271 q17x2f3Part0272)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0274 : Tree := (.split [o17x1768, o17x1880, o17x1881,
    o17x1978, o17x1883, o17x1999, o17x1970, o17x1938,
   o17x1972, o17x1923, o17x1890, o17x1932, o17x2038, o17x1994, o17x2080, o17x2243, o17x2034,
   o17x2071, o17x2046, o17x2134, o17x2054, o17x2123, o17x2111, o17x2112, o17x2014, o17x1992,
   o17x2113] q17x2f3Part0258 q17x2f3Part0263 q17x2f3Part0268 q17x2f3Part0273)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0275 : Tree := (.split [o17x2074, o17x1968, o17x2047,
    o17x2075, o17x2267, o17x2233, o17x2268, o17x1924,
   o17x1666, o17x2269, o17x2133, o17x1963, o17x2234, o17x1738, o17x2065, o17x2128, o17x2270,
   o17x2271, o17x2272, o17x2040, o17x2011, o17x2124, o17x2043, o17x1736, o17x2273, o17x1872,
   o17x2225, o17x1708] q17x2f3Part0211 q17x2f3Part0232 q17x2f3Part0253 q17x2f3Part0274)
/-- Generated certificate helper. -/
noncomputable def q17x2f3Part0276 : Tree := (.split [] q17x2f3Part0040 q17x2f3Part0109
    q17x2f3Part0194 q17x2f3Part0275)

/-- Generated certificate tree. -/
noncomputable def q17x2f3 : Tree := q17x2f3Part0276
theorem okq17x2f3 : (covered 17 dirs17 (1, 0, 3) (0, -1, 0) (1, 0, 1) q17x2f3 |||
  (sunMask% [
      "2z149/8z158/21cz11/7000000000308z366/210000000004z466/2z114/4z10/9z29/1z74/204",
      "z24/4z38/8z46/2004c000cz29/8800200000004z123/10000000c000000008z578/8z48/8z60/",
      "4z40/1z56/2z54/1000104000000az572/2110000000110000000001z272/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
