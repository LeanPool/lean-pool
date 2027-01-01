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


/-- Subdivision tree `q17x2f4` for the tripleq17x2face4 case. -/
noncomputable def q17x2f4Part0000 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0001 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0003 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0004 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0005 : Tree := (.split [o17x1585] q17x2f4Part0001
    q17x2f4Part0002 q17x2f4Part0003 q17x2f4Part0004)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0006 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0007 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0008 : Tree := (.split [o17x1567,
    o17x1537, o17x1570, o17x1539, o17x1598, o17x2130, o17x1545, o17x1574, o17x1549, o17x1575,
    o17x1576, o17x2278, o17x1586, o17x1588] q17x2f4Part0000 q17x2f4Part0005 q17x2f4Part0006
    q17x2f4Part0007)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0009 : Tree := (.leaf [o17x1585])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0011 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0012 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0013 : Tree := (.split [o17x1654, o17x1630,
   o17x1580, o17x1592, o17x1588] q17x2f4Part0009 q17x2f4Part0010 q17x2f4Part0011
    q17x2f4Part0012)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0014 : Tree := (.leaf [o17x1654])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0015 : Tree := (.leaf [o17x1659])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0016 : Tree := (.leaf [o17x1884,o17x1654,o17x2279])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0017 : Tree := (.leaf [o17x1659,o17x1654,o17x2279])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0018 : Tree := (.split
    [o17x1609,o17x1630,o17x1592,o17x1653,o17x1588] q17x2f4Part0014 q17x2f4Part0015
    q17x2f4Part0016 q17x2f4Part0017)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0019 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0021 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0022 : Tree := (.leaf [o17x1986])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0023 : Tree := (.split [o17x1917,o17x1812] q17x2f4Part0019
    q17x2f4Part0020 q17x2f4Part0021 q17x2f4Part0022)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0024 : Tree := (.leaf [o17x1609,o17x1592])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0025 : Tree := (.leaf [o17x1986,o17x1659,o17x1592])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0026 : Tree := (.leaf [o17x1986])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0027 : Tree := (.leaf [o17x1986])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0028 : Tree := (.split [o17x1917,o17x1654] q17x2f4Part0024
    q17x2f4Part0025 q17x2f4Part0026 q17x2f4Part0027)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0029 : Tree := (.split [o17x1567, o17x1537, o17x1638,
    o17x1876, o17x2267, o17x2130, o17x1545, o17x1795,
   o17x1546, o17x1547, o17x1549, o17x1575, o17x1655, o17x1656] q17x2f4Part0013 q17x2f4Part0018
    q17x2f4Part0023 q17x2f4Part0028)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0030 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0031 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0032 : Tree := (.leaf [o17x1888,o17x2108])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0033 : Tree := (.leaf [o17x1888,o17x2108])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0034 : Tree := (.split [o17x1567, o17x1590, o17x1570]
    q17x2f4Part0030 q17x2f4Part0031 q17x2f4Part0032 q17x2f4Part0033)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0035 : Tree := (.leaf [o17x1570,o17x1549])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0036 : Tree := (.leaf [o17x1986,o17x2267,o17x1549])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0037 : Tree := (.leaf [o17x1570,o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0038 : Tree := (.leaf [o17x1920,o17x1986,o17x1888,o17x2282])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0039 : Tree := (.split [o17x1567,o17x1537,o17x1795,o17x1576]
    q17x2f4Part0035 q17x2f4Part0036 q17x2f4Part0037 q17x2f4Part0038)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0040 : Tree := (.leaf [o17x1590, o17x1823,
   o17x2162])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0041 : Tree := (.leaf [o17x1567,o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0042 : Tree := (.leaf [o17x1590,o17x1978,o17x2284])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0043 : Tree := (.leaf [o17x1978,o17x2079,o17x1545])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0044 : Tree := (.split [o17x1570, o17x1920, o17x1888,
    o17x1984, o17x1576, o17x2283] q17x2f4Part0040 q17x2f4Part0041 q17x2f4Part0042
    q17x2f4Part0043)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0045 : Tree := (.leaf [o17x1567, o17x1570,
   o17x1779, o17x1576])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0046 : Tree := (.leaf
    [o17x1567,o17x1795,o17x1779,o17x1977,o17x1956])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0047 : Tree := (.leaf
    [o17x2079,o17x1923,o17x1576,o17x1874,o17x1956])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0048 : Tree := (.leaf [o17x1567,o17x1923,o17x1977,o17x1956])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0049 : Tree := (.split [o17x1920, o17x1986, o17x1888,
    o17x1545, o17x2171, o17x1984] q17x2f4Part0045 q17x2f4Part0046 q17x2f4Part0047
    q17x2f4Part0048)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0050 : Tree := (.split [o17x1917, o17x1875, o17x1598,
    o17x1933, o17x1546, o17x1654, o17x2046, o17x1575,
   o17x1595, o17x1578, o17x1580, o17x2280, o17x2202, o17x2281, o17x1588, o17x2203, o17x1964]
    q17x2f4Part0034 q17x2f4Part0039 q17x2f4Part0044 q17x2f4Part0049)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0055 : Tree := (.split [o17x1537, o17x1876,
   o17x1795, o17x2046, o17x1579, o17x1580] q17x2f4Part0051 q17x2f4Part0052 q17x2f4Part0053
    q17x2f4Part0054)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0056 : Tree := (.leaf [o17x1795])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0057 : Tree := (.leaf [o17x1795,o17x1862])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0058 : Tree := (.leaf [o17x1795])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0059 : Tree := (.leaf [o17x1880])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0060 : Tree := (.split [o17x1537,o17x1920,o17x1876]
    q17x2f4Part0056 q17x2f4Part0057 q17x2f4Part0058 q17x2f4Part0059)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0061 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0062 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0063 : Tree := (.leaf [o17x1580])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0065 : Tree := (.split
    [o17x1920,o17x1923,o17x1894,o17x2285,o17x2202] q17x2f4Part0061 q17x2f4Part0062
    q17x2f4Part0063 q17x2f4Part0064)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0067 : Tree := (.leaf [o17x1880])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0068 : Tree := (.leaf [o17x1880])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0069 : Tree := (.leaf [o17x1880])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0070 : Tree := (.split [o17x1716,o17x1920,o17x1876,o17x1923]
    q17x2f4Part0066 q17x2f4Part0067 q17x2f4Part0068 q17x2f4Part0069)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0071 : Tree := (.split [o17x1567, o17x1917, o17x1884,
    o17x1986, o17x2267, o17x1598, o17x1933, o17x2130,
   o17x1654, o17x1893, o17x1595, o17x1855, o17x2280, o17x1656] q17x2f4Part0055 q17x2f4Part0060
    q17x2f4Part0065 q17x2f4Part0070)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0072 : Tree := (.split [o17x1596, o17x1568, o17x2160,
    o17x2195, o17x1571, o17x1541, o17x1573,
    o17x1871, o17x1543, o17x1599, o17x1548, o17x2034, o17x1550, o17x1732, o17x1577, o17x1771,
    o17x1581, o17x1637, o17x1787, o17x1601, o17x1583, o17x1867, o17x1878, o17x1857, o17x1868,
    o17x2276, o17x1849, o17x2277, o17x1564, o17x1814, o17x1850, o17x2164] q17x2f4Part0008
    q17x2f4Part0029 q17x2f4Part0050 q17x2f4Part0071)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0073 : Tree := (.leaf [o17x1549])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0074 : Tree := (.leaf [o17x1862])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0075 : Tree := (.leaf [o17x1862,o17x1549,o17x2289])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0076 : Tree := (.leaf [o17x1986,o17x1862,o17x2289])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0077 : Tree := (.split [o17x1545, o17x1546, o17x1657,
    o17x1592, o17x1653] q17x2f4Part0073 q17x2f4Part0074 q17x2f4Part0075 q17x2f4Part0076)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0079 : Tree := (.leaf [o17x1866])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0080 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0081 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0082 : Tree := (.split
    [o17x1545,o17x1862,o17x1657,o17x1592,o17x1653] q17x2f4Part0078 q17x2f4Part0079
    q17x2f4Part0080 q17x2f4Part0081)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0083 : Tree := (.leaf [o17x1884,o17x1549,o17x1653])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0084 : Tree := (.leaf [o17x1546,o17x1653])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0085 : Tree := (.leaf [o17x1884])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0086 : Tree := (.leaf [o17x1884])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0087 : Tree := (.split [o17x2074,o17x1862] q17x2f4Part0083
    q17x2f4Part0084 q17x2f4Part0085 q17x2f4Part0086)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0090 : Tree := (.leaf [o17x1884])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0092 : Tree := (.split [o17x2074,o17x1862] q17x2f4Part0088
    q17x2f4Part0089 q17x2f4Part0090 q17x2f4Part0091)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0093 : Tree := (.split [o17x1596, o17x1568,
   o17x2195, o17x1541, o17x1573, o17x1659, o17x1599, o17x1658, o17x1668, o17x1609, o17x1688,
   o17x1984, o17x1601, o17x1861] q17x2f4Part0077 q17x2f4Part0082 q17x2f4Part0087
    q17x2f4Part0092)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0094 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0095 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0096 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0097 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0098 : Tree := (.split [o17x1866] q17x2f4Part0094
    q17x2f4Part0095 q17x2f4Part0096 q17x2f4Part0097)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0099 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0100 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0101 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0102 : Tree := (.split [o17x1596, o17x1568, o17x1660,
    o17x1594, o17x1659, o17x1599, o17x1658, o17x1859,
   o17x2290, o17x1984, o17x2207, o17x1657, o17x1787, o17x1865] q17x2f4Part0098 q17x2f4Part0099
    q17x2f4Part0100 q17x2f4Part0101)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0103 : Tree := (.leaf [o17x1795, o17x1654])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0104 : Tree := (.leaf [o17x1668])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0105 : Tree := (.leaf [o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0106 : Tree := (.leaf [o17x1668])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0107 : Tree := (.split [o17x1568, o17x1880,
   o17x1573] q17x2f4Part0103 q17x2f4Part0104 q17x2f4Part0105 q17x2f4Part0106)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0110 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0112 : Tree := (.split
    [o17x1568,o17x1573,o17x1923,o17x1668,o17x1657,o17x2274] q17x2f4Part0108 q17x2f4Part0109
    q17x2f4Part0110 q17x2f4Part0111)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0113 : Tree := (.leaf [o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0115 : Tree := (.leaf [o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0116 : Tree := (.leaf [o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0117 : Tree := (.split [o17x1880,o17x1603,o17x1573,o17x2046]
    q17x2f4Part0113 q17x2f4Part0114 q17x2f4Part0115 q17x2f4Part0116)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0118 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0119 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0120 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0121 : Tree := (.leaf [o17x1877])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0122 : Tree := (.split
    [o17x1880,o17x2021,o17x2046,o17x2274,o17x2292] q17x2f4Part0118 q17x2f4Part0119
    q17x2f4Part0120 q17x2f4Part0121)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0123 : Tree := (.split [o17x1596, o17x1917, o17x2195,
    o17x1884, o17x1986, o17x1658, o17x1862, o17x2034,
   o17x2290, o17x2134, o17x1984, o17x1601, o17x1560, o17x2291] q17x2f4Part0107 q17x2f4Part0112
    q17x2f4Part0117 q17x2f4Part0122)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0124 : Tree := (.leaf [o17x2195, o17x1884,
   o17x1659])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0125 : Tree := (.leaf [o17x1660,o17x1659])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0126 : Tree := (.leaf [o17x1880,o17x1884,o17x2030,o17x2294])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0127 : Tree := (.leaf [o17x1880,o17x1660])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0128 : Tree := (.split [o17x1596, o17x1568, o17x1668,
    o17x1865] q17x2f4Part0124 q17x2f4Part0125 q17x2f4Part0126 q17x2f4Part0127)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0129 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0130 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0131 : Tree := (.leaf [o17x2030,o17x1927])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0132 : Tree := (.leaf [o17x2030,o17x1927])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0133 : Tree := (.split [o17x1596,o17x1739,o17x1660]
    q17x2f4Part0129 q17x2f4Part0130 q17x2f4Part0131 q17x2f4Part0132)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0134 : Tree := (.leaf [o17x1596, o17x1668,
   o17x1670, o17x2119, o17x2054])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0135 : Tree := (.leaf [o17x1596,o17x1660,o17x1670,o17x1865])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0136 : Tree := (.leaf [o17x1596,o17x2046,o17x2119,o17x2054])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0137 : Tree := (.leaf
    [o17x1885,o17x2046,o17x2119,o17x2054,o17x1620])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0138 : Tree := (.split [o17x1880, o17x1884, o17x2030,
    o17x2130, o17x2243, o17x1630] q17x2f4Part0134 q17x2f4Part0135 q17x2f4Part0136
    q17x2f4Part0137)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0139 : Tree := (.leaf [o17x1596,o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0140 : Tree := (.leaf [o17x1739,o17x1663,o17x1786])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0141 : Tree := (.leaf [o17x1883,o17x1885,o17x1630])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0142 : Tree := (.leaf [o17x1739,o17x1883,o17x1736])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0143 : Tree := (.split
    [o17x1880,o17x1660,o17x2030,o17x2130,o17x2278,o17x1865] q17x2f4Part0139 q17x2f4Part0140
    q17x2f4Part0141 q17x2f4Part0142)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0144 : Tree := (.split [o17x1917, o17x1569, o17x1923,
    o17x1599, o17x1658, o17x1609, o17x1862, o17x2290,
   o17x2134, o17x1657, o17x2274, o17x2293, o17x2205, o17x1582, o17x1955, o17x1877, o17x1872,
   o17x2291] q17x2f4Part0128 q17x2f4Part0133 q17x2f4Part0138 q17x2f4Part0143)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0145 : Tree := (.split [o17x1567, o17x1537, o17x2161,
    o17x1638, o17x1876, o17x1607, o17x1572, o17x2267,
   o17x1737, o17x1629, o17x1893, o17x1687, o17x1575, o17x1650, o17x2286, o17x1726, o17x1581,
   o17x1642, o17x1555, o17x1763, o17x2287, o17x1694, o17x2235, o17x2288, o17x1722, o17x1793,
   o17x1656, o17x1826, o17x1867, o17x1586, o17x1587, o17x1864] q17x2f4Part0093 q17x2f4Part0102
    q17x2f4Part0123 q17x2f4Part0144)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0146 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0147 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0148 : Tree := (.leaf [o17x1821])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0149 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0150 : Tree := (.split [o17x1918, o17x1805] q17x2f4Part0146
    q17x2f4Part0147 q17x2f4Part0148 q17x2f4Part0149)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0151 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0152 : Tree := (.leaf [o17x1580,o17x2276])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0153 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0154 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0155 : Tree := (.split [o17x1567,o17x1977] q17x2f4Part0151
    q17x2f4Part0152 q17x2f4Part0153 q17x2f4Part0154)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0156 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0157 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0159 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0160 : Tree := (.split [o17x1589] q17x2f4Part0156
    q17x2f4Part0157 q17x2f4Part0158 q17x2f4Part0159)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0161 : Tree := (.leaf [o17x1589,o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0162 : Tree := (.split [o17x2099, o17x1875, o17x2160,
    o17x1978, o17x1543, o17x1598, o17x1933, o17x1925, o17x2163,
   o17x1732, o17x1578, o17x2284, o17x2097, o17x2085, o17x1849, o17x2277, o17x1879] q17x2f4Part0150
    q17x2f4Part0155 q17x2f4Part0160 q17x2f4Part0161)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0163 : Tree := (.leaf [o17x2097, o17x1956])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0164 : Tree := (.leaf [o17x1891])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0165 : Tree := (.leaf [o17x1918,o17x1891,o17x2284])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0166 : Tree := (.leaf [o17x1880,o17x2110])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0167 : Tree := (.split [o17x1603, o17x1888, o17x1849]
    q17x2f4Part0163 q17x2f4Part0164 q17x2f4Part0165 q17x2f4Part0166)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0168 : Tree := (.leaf [o17x1849])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0169 : Tree := (.leaf [o17x1716])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0170 : Tree := (.leaf [o17x2110,o17x1849])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0171 : Tree := (.leaf [o17x1716])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0172 : Tree := (.split [o17x1880,o17x1603] q17x2f4Part0168
    q17x2f4Part0169 q17x2f4Part0170 q17x2f4Part0171)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0173 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0174 : Tree := (.leaf [o17x1603])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0175 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0176 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0177 : Tree := (.split [o17x1918,o17x1891,o17x2284,o17x1956]
    q17x2f4Part0173 q17x2f4Part0174 q17x2f4Part0175 q17x2f4Part0176)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0178 : Tree := (.leaf [o17x1603])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0179 : Tree := (.leaf [o17x1603])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0180 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0181 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0182 : Tree := (.split
    [o17x1880,o17x1882,o17x2267,o17x1862,o17x2110] q17x2f4Part0178 q17x2f4Part0179
    q17x2f4Part0180 q17x2f4Part0181)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0183 : Tree := (.split [o17x1567, o17x1884, o17x1737,
    o17x1598, o17x2130, o17x1894, o17x2082, o17x1977,
   o17x2297] q17x2f4Part0167 q17x2f4Part0172 q17x2f4Part0177 q17x2f4Part0182)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0184 : Tree := (.leaf [o17x1589,o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0185 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0186 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0187 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0188 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0189 : Tree := (.split [o17x1567, o17x1880, o17x1882,
    o17x1978, o17x1884, o17x1737, o17x1862, o17x2062,
   o17x2110, o17x1949] q17x2f4Part0185 q17x2f4Part0186 q17x2f4Part0187 q17x2f4Part0188)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0190 : Tree := (.split [o17x1596, o17x2074, o17x1920,
    o17x1935, o17x2195, o17x1571, o17x1986, o17x2079,
   o17x1923, o17x1994, o17x2020, o17x2236, o17x1654, o17x1893, o17x2046, o17x1984, o17x1926,
   o17x1927, o17x2108, o17x2275, o17x2282, o17x2295, o17x2022, o17x2280, o17x2285, o17x2202,
   o17x2296, o17x1861, o17x1620, o17x2292, o17x2143, o17x1993, o17x1964, o17x1952] q17x2f4Part0162
    q17x2f4Part0183 q17x2f4Part0184 q17x2f4Part0189)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0191 : Tree := (.leaf [o17x1603])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0192 : Tree := (.leaf [o17x1763])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0193 : Tree := (.leaf [o17x1603])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0194 : Tree := (.leaf [o17x1763,o17x1959])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0195 : Tree := (.split [o17x1716, o17x1920] q17x2f4Part0191
    q17x2f4Part0192 q17x2f4Part0193 q17x2f4Part0194)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0196 : Tree := (.leaf [o17x1973])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0197 : Tree := (.leaf [o17x2054,o17x2040])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0198 : Tree := (.leaf [o17x1920,o17x1959])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0199 : Tree := (.leaf [o17x1968,o17x1973,o17x2054])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0200 : Tree := (.split [o17x1716,o17x2030,o17x1763]
    q17x2f4Part0196 q17x2f4Part0197 q17x2f4Part0198 q17x2f4Part0199)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0201 : Tree := (.leaf [o17x1716])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0202 : Tree := (.leaf [o17x1716])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0203 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0204 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0205 : Tree := (.split
    [o17x1920,o17x1935,o17x2195,o17x1654,o17x1959] q17x2f4Part0201 q17x2f4Part0202
    q17x2f4Part0203 q17x2f4Part0204)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0206 : Tree := (.leaf [o17x1716])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0207 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0208 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0209 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0210 : Tree := (.split [o17x1968,o17x1973,o17x2054]
    q17x2f4Part0206 q17x2f4Part0207 q17x2f4Part0208 q17x2f4Part0209)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0211 : Tree := (.split [o17x1596, o17x1571, o17x1986,
    o17x2021, o17x2290, o17x1984, o17x2006, o17x2119, o17x2300] q17x2f4Part0195 q17x2f4Part0200
    q17x2f4Part0205 q17x2f4Part0210)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0212 : Tree := (.leaf [o17x2287, o17x1877])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0213 : Tree := (.leaf [o17x1968])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0214 : Tree := (.leaf [o17x1968])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0215 : Tree := (.leaf [o17x1968])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0216 : Tree := (.split [o17x1596, o17x2119] q17x2f4Part0212
    q17x2f4Part0213 q17x2f4Part0214 q17x2f4Part0215)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0217 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0218 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0219 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0220 : Tree := (.leaf [o17x1792])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0221 : Tree := (.split [o17x1968,o17x1724] q17x2f4Part0217
    q17x2f4Part0218 q17x2f4Part0219 q17x2f4Part0220)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0222 : Tree := (.leaf [o17x1596,o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0223 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0225 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0226 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0227 : Tree := (.split [o17x1768] q17x2f4Part0223
    q17x2f4Part0224 q17x2f4Part0225 q17x2f4Part0226)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0228 : Tree := (.split [o17x1569, o17x2161, o17x2047,
    o17x1883, o17x1607, o17x1994, o17x2290, o17x2134,
   o17x1650, o17x2234, o17x2008, o17x2054, o17x2040, o17x1763, o17x1582, o17x2288, o17x2273,
   o17x1872] q17x2f4Part0216 q17x2f4Part0221 q17x2f4Part0222 q17x2f4Part0227)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0229 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0230 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0231 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0232 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0233 : Tree := (.split [o17x1596, o17x1920, o17x1935,
    o17x1883, o17x1571, o17x1986, o17x1654, o17x2111,
   o17x1913, o17x1959] q17x2f4Part0229 q17x2f4Part0230 q17x2f4Part0231 q17x2f4Part0232)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0234 : Tree := (.leaf [o17x1596,o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0235 : Tree := (.split [o17x1567, o17x1917, o17x1880,
    o17x1882, o17x1884, o17x1885, o17x2267, o17x1737,
   o17x1923, o17x2130, o17x2165, o17x1862, o17x2034, o17x2046, o17x1925, o17x1899, o17x1927,
   o17x2133, o17x2108, o17x2274, o17x2298, o17x1655, o17x1874, o17x2211, o17x2285, o17x1955,
   o17x2112, o17x2131, o17x2025, o17x2204, o17x2294, o17x2299, o17x2291, o17x2292] q17x2f4Part0211
    q17x2f4Part0228 q17x2f4Part0233 q17x2f4Part0234)
/-- Generated certificate helper. -/
noncomputable def q17x2f4Part0236 : Tree := (.split [] q17x2f4Part0072 q17x2f4Part0145
    q17x2f4Part0190 q17x2f4Part0235)

/-- Generated certificate tree. -/
noncomputable def q17x2f4 : Tree := q17x2f4Part0236
theorem okq17x2f4 : (covered 17 dirs17 (1, 0, 3) (0, 0, 1) (1, 1, 0) q17x2f4 |||
  (sunMask% [
      "308z237/80680000000018z17/a4z18/cz17/4z23/400004z23/402000001z73/40002000001z1",
      "5/a41z13/12000041000008z13/5z37/28z48/2400008z126/cz22/8z2071/504z272/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
