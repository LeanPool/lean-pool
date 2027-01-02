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
noncomputable def q19x9f2Part0000 : Tree := (.leaf [o19x1700, o19x1701, o19x1728,
    o19x1710, o19x2090, o19x6047,
    o19x1683, o19x1688])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0001 : Tree := (.leaf [o19x1712, o19x1683])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0002 : Tree := (.leaf [o19x1683])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0003 : Tree := (.leaf [o19x2288])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0004 : Tree := (.leaf [o19x2288])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0005 : Tree := (.leaf [o19x1683])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0006 : Tree := (.split [o19x1700,o19x1783] q19x9f2Part0002
    q19x9f2Part0003 q19x9f2Part0004 q19x9f2Part0005)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0007 : Tree := (.leaf [o19x1683])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0009 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0010 : Tree := (.leaf [o19x6316])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0011 : Tree := (.split [o19x2172] q19x9f2Part0007
    q19x9f2Part0008 q19x9f2Part0009 q19x9f2Part0010)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0012 : Tree := (.leaf [o19x6047,o19x1683])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0013 : Tree := (.split [o19x1728, o19x6020, o19x6151,
    o19x1767, o19x6208, o19x1660, o19x1710, o19x2042,
   o19x1955, o19x1752, o19x6073, o19x1989, o19x1799, o19x2509, o19x6030, o19x6157, o19x6314,
   o19x6315] q19x9f2Part0001 q19x9f2Part0006 q19x9f2Part0011 q19x9f2Part0012)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0014 : Tree := (.leaf [o19x1701, o19x1728, o19x6151,
    o19x1767, o19x1660, o19x1710, o19x6047, o19x6317,
   o19x6031])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0015 : Tree := (.leaf [o19x1700, o19x1710])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0016 : Tree := (.leaf [o19x1700,o19x1710])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0017 : Tree := (.leaf [o19x2107])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0018 : Tree := (.leaf [o19x2107])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0019 : Tree := (.split [o19x1728, o19x6151, o19x1767,
    o19x1660, o19x1989, o19x6142, o19x6266, o19x6031,
   o19x6318, o19x6076, o19x6134] q19x9f2Part0015 q19x9f2Part0016 q19x9f2Part0017
    q19x9f2Part0018)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0020 : Tree := (.leaf [o19x1660, o19x6076])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0021 : Tree := (.leaf [o19x6076,o19x1691,o19x6041])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0022 : Tree := (.leaf [o19x6076,o19x1691])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0023 : Tree := (.leaf [o19x2087])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0024 : Tree := (.split [o19x6151, o19x1767, o19x6236,
    o19x6226, o19x6265, o19x6210, o19x6199, o19x6022,
   o19x6142, o19x6221] q19x9f2Part0020 q19x9f2Part0021 q19x9f2Part0022 q19x9f2Part0023)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0025 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0026 : Tree := (.leaf [o19x1728,o19x6076])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0027 : Tree := (.leaf [o19x2087])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0028 : Tree := (.leaf [o19x2083,o19x1728])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0029 : Tree := (.split [o19x2107, o19x6151, o19x6045,
    o19x6226, o19x6265, o19x6210, o19x1660, o19x1710,
   o19x6266, o19x6221, o19x1783, o19x6319] q19x9f2Part0025 q19x9f2Part0026 q19x9f2Part0027
    q19x9f2Part0028)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0030 : Tree := (.split [o19x6208, o19x1705, o19x2039,
    o19x2156, o19x1948, o19x2042, o19x2043, o19x1752,
   o19x2048, o19x1719, o19x6233, o19x6215, o19x6316, o19x2291, o19x6157, o19x2172, o19x2154]
    q19x9f2Part0014 q19x9f2Part0019 q19x9f2Part0024 q19x9f2Part0029)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0031 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0032 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0033 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0034 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0036 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0037 : Tree := (.split [o19x2048,o19x6321,o19x6315]
    q19x9f2Part0033 q19x9f2Part0034 q19x9f2Part0035 q19x9f2Part0036)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0038 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0039 : Tree := (.split [o19x1728, o19x2369, o19x6045,
    o19x1705, o19x2039, o19x1660, o19x1710, o19x2090,
   o19x6047, o19x2043, o19x6320, o19x1989, o19x2119, o19x6316, o19x2308, o19x6319] q19x9f2Part0031
    q19x9f2Part0032 q19x9f2Part0037 q19x9f2Part0038)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0040 : Tree := (.split [o19x6044, o19x1724, o19x6272,
    o19x6161, o19x6063, o19x1704, o19x6046,
    o19x1966, o19x6228, o19x1713, o19x2091, o19x1949, o19x2355, o19x1718, o19x6278, o19x2095,
    o19x1780, o19x2357, o19x6307, o19x1781, o19x6308, o19x2170, o19x6309, o19x6250, o19x6077,
    o19x6078, o19x2360, o19x6172, o19x1987, o19x6310, o19x6311, o19x6312, o19x2361, o19x6177,
    o19x6043, o19x6313] q19x9f2Part0000 q19x9f2Part0013 q19x9f2Part0030 q19x9f2Part0039)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0041 : Tree := (.leaf [o19x6053])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0042 : Tree := (.leaf [o19x6053])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0043 : Tree := (.leaf [o19x6053])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0044 : Tree := (.leaf [o19x1710])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0045 : Tree := (.split [o19x1724, o19x1728, o19x6020,
    o19x1660, o19x1968, o19x2288, o19x6056, o19x2095, o19x1809,
   o19x1815] q19x9f2Part0041 q19x9f2Part0042 q19x9f2Part0043 q19x9f2Part0044)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0046 : Tree := (.leaf [o19x6053, o19x6056])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0047 : Tree := (.leaf [o19x6053,o19x6056])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0049 : Tree := (.leaf [o19x1724,o19x2042])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0050 : Tree := (.split [o19x1728, o19x1660, o19x1668,
    o19x1968, o19x2288, o19x6170, o19x1809, o19x1815,
   o19x1944] q19x9f2Part0046 q19x9f2Part0047 q19x9f2Part0048 q19x9f2Part0049)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0051 : Tree := (.leaf [o19x1728,
   o19x1660, o19x6170, o19x1815])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0052 : Tree := (.leaf [o19x6168,o19x1815])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0053 : Tree := (.leaf [o19x6168,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0054 : Tree := (.leaf [o19x1728,o19x2279,o19x1689,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0055 : Tree := (.split [o19x1724, o19x6236, o19x2042,
    o19x1968, o19x2288, o19x6156, o19x2385] q19x9f2Part0051 q19x9f2Part0052 q19x9f2Part0053
    q19x9f2Part0054)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0056 : Tree := (.leaf [o19x1710,
   o19x2288])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0057 : Tree := (.leaf [o19x2288,o19x1809])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0058 : Tree := (.leaf [o19x2288])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0059 : Tree := (.leaf [o19x1710])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0060 : Tree := (.split [o19x1724, o19x1728, o19x1660,
    o19x2042, o19x2095, o19x1815, o19x2360] q19x9f2Part0056 q19x9f2Part0057 q19x9f2Part0058
    q19x9f2Part0059)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0061 : Tree := (.split [o19x2547, o19x1703, o19x6161,
    o19x6141, o19x1713, o19x2091, o19x2296,
   o19x6152, o19x1734, o19x1935, o19x1989, o19x1962, o19x1726, o19x6076, o19x1781, o19x6157,
   o19x2170, o19x1687, o19x6060, o19x6077, o19x6078, o19x1987, o19x6177, o19x6134] q19x9f2Part0045
    q19x9f2Part0050 q19x9f2Part0055 q19x9f2Part0060)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0062 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0064 : Tree := (.leaf [o19x6176])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0065 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0066 : Tree := (.split [o19x6168, o19x1815, o19x6177]
    q19x9f2Part0062 q19x9f2Part0063 q19x9f2Part0064 q19x9f2Part0065)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0067 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0071 : Tree := (.split [o19x6168,o19x6176,o19x2001,o19x6177]
    q19x9f2Part0067 q19x9f2Part0068 q19x9f2Part0069 q19x9f2Part0070)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0074 : Tree := (.leaf [o19x1719])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0075 : Tree := (.leaf [o19x1719])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0076 : Tree := (.split [o19x6168,o19x6176,o19x2001,o19x6177]
    q19x9f2Part0072 q19x9f2Part0073 q19x9f2Part0074 q19x9f2Part0075)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0077 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0079 : Tree := (.leaf [o19x2042])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0080 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0081 : Tree := (.split
    [o19x6168,o19x6176,o19x2001,o19x6324,o19x6177] q19x9f2Part0077 q19x9f2Part0078
    q19x9f2Part0079 q19x9f2Part0080)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0082 : Tree := (.split [o19x1724, o19x1703, o19x6236,
    o19x6100, o19x1713, o19x2296, o19x6101, o19x1968,
   o19x1752, o19x6111, o19x2288, o19x6026, o19x1734, o19x2401, o19x6170, o19x1989, o19x6149,
   o19x1809, o19x6156, o19x1781, o19x2385, o19x6060, o19x6078, o19x1987, o19x1943] q19x9f2Part0066
    q19x9f2Part0071 q19x9f2Part0076 q19x9f2Part0081)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0083 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0084 : Tree := (.leaf [o19x1713])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0085 : Tree := (.leaf [o19x2111])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0086 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0087 : Tree := (.split [o19x1752, o19x6111, o19x6078,
   o19x6324, o19x6103] q19x9f2Part0083 q19x9f2Part0084 q19x9f2Part0085 q19x9f2Part0086)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0088 : Tree := (.leaf [o19x1713,o19x6177])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0091 : Tree := (.leaf [o19x6324])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0092 : Tree := (.split [o19x2111,o19x6111,o19x2406,o19x6103]
    q19x9f2Part0088 q19x9f2Part0089 q19x9f2Part0090 q19x9f2Part0091)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0094 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0097 : Tree := (.split [o19x2257,o19x6275,o19x6111,o19x6233]
    q19x9f2Part0093 q19x9f2Part0094 q19x9f2Part0095 q19x9f2Part0096)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0098 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0099 : Tree := (.leaf [o19x6111,o19x6103])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0100 : Tree := (.leaf [o19x2257,o19x6111])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0101 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0102 : Tree := (.split [o19x2111,o19x6233,o19x6324]
    q19x9f2Part0098 q19x9f2Part0099 q19x9f2Part0100 q19x9f2Part0101)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0103 : Tree := (.split [o19x6168, o19x1724, o19x6272,
    o19x6236, o19x2042, o19x2296, o19x6325, o19x1719,
   o19x6240, o19x6060, o19x2388, o19x2001, o19x1943] q19x9f2Part0087 q19x9f2Part0092
    q19x9f2Part0097 q19x9f2Part0102)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0104 : Tree := (.leaf [o19x1728, o19x6316, o19x6318,
   o19x1815])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0105 : Tree := (.leaf [o19x6325,o19x1734,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0106 : Tree := (.leaf [o19x6325,o19x2118,o19x2388,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0107 : Tree := (.leaf [o19x6316,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0108 : Tree := (.split [o19x6228, o19x2091, o19x2296,
    o19x1718, o19x1989, o19x1726,
   o19x2100, o19x1781, o19x6077, o19x2360, o19x6245] q19x9f2Part0104 q19x9f2Part0105
    q19x9f2Part0106 q19x9f2Part0107)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0109 : Tree := (.leaf [o19x2100])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0110 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0111 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0112 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0113 : Tree := (.split [o19x6287, o19x2091, o19x2296,
    o19x6325, o19x1734, o19x1989, o19x1726, o19x6156,
   o19x2385, o19x6060, o19x2001] q19x9f2Part0109 q19x9f2Part0110 q19x9f2Part0111
    q19x9f2Part0112)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0114 : Tree := (.leaf [o19x6168,o19x6233,o19x6266,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0115 : Tree := (.leaf [o19x2107, o19x1989, o19x6077])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0116 : Tree := (.leaf [o19x6325,o19x6240,o19x2388,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0117 : Tree := (.leaf [o19x6168,o19x6226])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0118 : Tree := (.leaf [o19x2107,o19x6226,o19x6265])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0119 : Tree := (.split [o19x6210, o19x6287, o19x6228,
    o19x2091, o19x2043, o19x1718, o19x2289, o19x2118,
   o19x6266, o19x2100, o19x6221] q19x9f2Part0115 q19x9f2Part0116 q19x9f2Part0117
    q19x9f2Part0118)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0120 : Tree := (.split [o19x1724, o19x6272, o19x6161,
    o19x6236, o19x2042, o19x2279, o19x1967, o19x6025,
   o19x2048, o19x1719, o19x2095, o19x6215, o19x6076, o19x2170, o19x2408, o19x1987, o19x1943,
   o19x1699, o19x6177] q19x9f2Part0108 q19x9f2Part0113 q19x9f2Part0114 q19x9f2Part0119)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0121 : Tree := (.split [o19x1723, o19x6063, o19x6151,
    o19x6098, o19x6208, o19x6052, o19x1705, o19x1966,
   o19x1948, o19x6074, o19x6142, o19x6322, o19x1722, o19x6163, o19x1810, o19x1997, o19x2246,
   o19x2378, o19x6158, o19x2364, o19x6172, o19x2172, o19x2102, o19x2382, o19x1691, o19x6174,
   o19x2383, o19x6323, o19x1958, o19x6159, o19x6041, o19x6311, o19x2154, o19x1698, o19x6160,
   o19x2080] q19x9f2Part0061 q19x9f2Part0082 q19x9f2Part0103 q19x9f2Part0120)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0122 : Tree := (.leaf [o19x2083, o19x2043])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0123 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0124 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0125 : Tree := (.leaf [o19x2083,o19x2087])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0126 : Tree := (.split [o19x2107, o19x6151, o19x1767,
   o19x1704, o19x6079, o19x1718, o19x1691] q19x9f2Part0122 q19x9f2Part0123 q19x9f2Part0124
    q19x9f2Part0125)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0127 : Tree := (.leaf
    [o19x6168,o19x6063,o19x6151,o19x6098,o19x6052])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0128 : Tree := (.leaf [o19x1718])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0129 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0130 : Tree := (.leaf [o19x6264])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0131 : Tree := (.leaf [o19x1718])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0132 : Tree := (.split
    [o19x2083,o19x6270,o19x6098,o19x2087,o19x6212] q19x9f2Part0128 q19x9f2Part0129
    q19x9f2Part0130 q19x9f2Part0131)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0134 : Tree := (.leaf [o19x6270])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0135 : Tree := (.leaf [o19x6270])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0136 : Tree := (.leaf [o19x6270])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0137 : Tree := (.split
    [o19x2083,o19x2087,o19x6052,o19x6237,o19x1718] q19x9f2Part0133 q19x9f2Part0134
    q19x9f2Part0135 q19x9f2Part0136)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0138 : Tree := (.split [o19x1724, o19x6161, o19x1705,
    o19x6210, o19x2039,
   o19x1966, o19x6327, o19x1719, o19x6074, o19x2118, o19x6142, o19x6220, o19x6221, o19x6268,
   o19x6114, o19x2364, o19x2408, o19x2172, o19x1943] q19x9f2Part0126 q19x9f2Part0127
    q19x9f2Part0132 q19x9f2Part0137)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0139 : Tree := (.leaf [o19x6161,
   o19x6052])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0140 : Tree := (.leaf [o19x6052])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0141 : Tree := (.leaf [o19x2258,o19x6328])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0142 : Tree := (.leaf [o19x6161,o19x6052])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0143 : Tree := (.split [o19x6268, o19x6114, o19x6172]
    q19x9f2Part0139 q19x9f2Part0140 q19x9f2Part0141 q19x9f2Part0142)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0145 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0147 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0148 : Tree := (.split [o19x6328,o19x2392,o19x6027,o19x6172]
    q19x9f2Part0144 q19x9f2Part0145 q19x9f2Part0146 q19x9f2Part0147)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0149 : Tree := (.leaf [o19x6328])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0150 : Tree := (.leaf [o19x6328])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0151 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0152 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0153 : Tree := (.split [o19x2258,o19x2392,o19x2315,o19x6268]
    q19x9f2Part0149 q19x9f2Part0150 q19x9f2Part0151 q19x9f2Part0152)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0154 : Tree := (.leaf [o19x2083,o19x2258,o19x6268])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0155 : Tree := (.split [o19x6168, o19x1724, o19x6063,
    o19x6098, o19x1705, o19x6064, o19x6275, o19x2118,
   o19x2364, o19x2408, o19x2172] q19x9f2Part0143 q19x9f2Part0148 q19x9f2Part0153
    q19x9f2Part0154)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0156 : Tree := (.leaf [o19x2364])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0157 : Tree := (.leaf [o19x6063,o19x2364])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0158 : Tree := (.leaf [o19x1916,o19x2364])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0159 : Tree := (.leaf [o19x2280])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0160 : Tree := (.split [o19x1724] q19x9f2Part0156
    q19x9f2Part0157 q19x9f2Part0158 q19x9f2Part0159)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0161 : Tree := (.leaf [o19x1724,o19x6063,o19x2364])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0162 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0163 : Tree := (.leaf [o19x1919])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0164 : Tree := (.leaf [o19x1919])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0165 : Tree := (.leaf [o19x1919])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0166 : Tree := (.split [o19x1724,o19x1916] q19x9f2Part0162
    q19x9f2Part0163 q19x9f2Part0164 q19x9f2Part0165)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0168 : Tree := (.leaf [o19x1916])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0169 : Tree := (.leaf [o19x1916])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0170 : Tree := (.leaf [o19x6261])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0171 : Tree := (.split [o19x2280,o19x2104] q19x9f2Part0167
    q19x9f2Part0168 q19x9f2Part0169 q19x9f2Part0170)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0172 : Tree := (.split [o19x2083, o19x6264, o19x6270,
    o19x6252, o19x6227, o19x6275, o19x6237, o19x6238,
   o19x6273, o19x2296, o19x2111, o19x6107, o19x6277, o19x1777, o19x2118, o19x2349, o19x2415,
   o19x6329, o19x6330, o19x2159, o19x6331, o19x6268] q19x9f2Part0160 q19x9f2Part0161
    q19x9f2Part0166 q19x9f2Part0171)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0175 : Tree := (.leaf [o19x6264])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0176 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0177 : Tree := (.split [o19x1724, o19x6270, o19x1705]
    q19x9f2Part0173 q19x9f2Part0174 q19x9f2Part0175 q19x9f2Part0176)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0178 : Tree := (.leaf [o19x1724,o19x6264,o19x6270,o19x1705])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0179 : Tree := (.leaf [o19x6264,o19x6270,o19x6273,o19x6107])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0180 : Tree := (.leaf [o19x6264,o19x6270,o19x2065,o19x2122])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0181 : Tree := (.split [o19x2083, o19x6252, o19x6161,
    o19x6253, o19x2038, o19x6210, o19x6232, o19x6227,
   o19x2091, o19x6237, o19x6212, o19x2349, o19x2104, o19x2415, o19x2290, o19x6307, o19x2418,
   o19x2159, o19x6332, o19x6268, o19x6262, o19x6223] q19x9f2Part0177 q19x9f2Part0178
    q19x9f2Part0179 q19x9f2Part0180)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0182 : Tree := (.split [o19x1723, o19x6272, o19x6208,
    o19x6236, o19x6226, o19x6265, o19x6287, o19x2269,
   o19x2156, o19x2092, o19x1948, o19x2042, o19x6105, o19x6165, o19x6132, o19x1980, o19x2048,
   o19x6233, o19x6260, o19x2292, o19x1997, o19x6283, o19x2068, o19x2405, o19x6244, o19x2397,
   o19x6311, o19x6326, o19x2402] q19x9f2Part0138 q19x9f2Part0155 q19x9f2Part0172
    q19x9f2Part0181)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0183 : Tree := (.leaf [o19x6044, o19x2085, o19x1710,
   o19x6263, o19x6311])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0184 : Tree := (.leaf
    [o19x1706,o19x2048,o19x6074,o19x6337,o19x6311,o19x6319])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0185 : Tree := (.leaf [o19x2085])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0188 : Tree := (.leaf [o19x2085])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0189 : Tree := (.split [o19x1723,o19x2048,o19x6074,o19x2067]
    q19x9f2Part0185 q19x9f2Part0186 q19x9f2Part0187 q19x9f2Part0188)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0190 : Tree := (.leaf [o19x6311])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0191 : Tree := (.leaf [o19x2390])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0192 : Tree := (.leaf [o19x6057])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0193 : Tree := (.leaf [o19x6057])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0194 : Tree := (.split [o19x6044,o19x2344,o19x2085,o19x2067]
    q19x9f2Part0190 q19x9f2Part0191 q19x9f2Part0192 q19x9f2Part0193)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0195 : Tree := (.split [o19x1724, o19x2303, o19x2084,
    o19x6272, o19x6063,
   o19x6045, o19x1704, o19x1705, o19x6226, o19x2039, o19x6227, o19x6228, o19x2090, o19x2091,
   o19x2355, o19x2045, o19x6230, o19x6310, o19x6315] q19x9f2Part0183 q19x9f2Part0184
    q19x9f2Part0189 q19x9f2Part0194)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0196 : Tree := (.leaf [o19x2084, o19x2090, o19x6311,
   o19x6319])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0197 : Tree := (.leaf [o19x2084,o19x6151,o19x6236])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0198 : Tree := (.leaf [o19x2084,o19x6151,o19x6236])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0199 : Tree := (.leaf [o19x2084,o19x6236])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0200 : Tree := (.split [o19x6063, o19x6045, o19x6046]
    q19x9f2Part0196 q19x9f2Part0197 q19x9f2Part0198 q19x9f2Part0199)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0201 : Tree := (.leaf [o19x6311])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0202 : Tree := (.leaf [o19x6311])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0203 : Tree := (.leaf [o19x2084])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0204 : Tree := (.leaf [o19x2084])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0205 : Tree := (.split
    [o19x6151,o19x6236,o19x6287,o19x6079,o19x6142] q19x9f2Part0201 q19x9f2Part0202
    q19x9f2Part0203 q19x9f2Part0204)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0208 : Tree := (.leaf [o19x6237])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0210 : Tree := (.split
    [o19x2084,o19x6248,o19x6236,o19x2346,o19x6142,o19x6230] q19x9f2Part0206 q19x9f2Part0207
    q19x9f2Part0208 q19x9f2Part0209)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0211 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0212 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0213 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0214 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0215 : Tree := (.split
    [o19x2084,o19x6248,o19x6236,o19x2346,o19x6230] q19x9f2Part0211 q19x9f2Part0212
    q19x9f2Part0213 q19x9f2Part0214)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0216 : Tree := (.split [o19x1723, o19x1724, o19x6272,
    o19x1704, o19x1705, o19x6226, o19x2039, o19x6228,
   o19x6022, o19x2247, o19x1980, o19x2048, o19x6074, o19x6266, o19x6338, o19x2405, o19x2408,
   o19x6310] q19x9f2Part0200 q19x9f2Part0205 q19x9f2Part0210 q19x9f2Part0215)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0217 : Tree := (.leaf [o19x1724,
   o19x6045, o19x1704])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0218 : Tree := (.leaf [o19x1724,o19x6045,o19x1704])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0219 : Tree := (.leaf [o19x6232,o19x6237])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0220 : Tree := (.leaf [o19x6045,o19x6232,o19x2068])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0221 : Tree := (.split [o19x6272, o19x1705, o19x2039,
    o19x6228, o19x6022, o19x2072] q19x9f2Part0217 q19x9f2Part0218 q19x9f2Part0219
    q19x9f2Part0220)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0222 : Tree := (.leaf [o19x6228])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0225 : Tree := (.leaf [o19x6228])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0226 : Tree := (.split [o19x6272, o19x6252, o19x1705,
    o19x2039, o19x2269, o19x6232, o19x6237, o19x6074] q19x9f2Part0222 q19x9f2Part0223
    q19x9f2Part0224 q19x9f2Part0225)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0227 : Tree := (.leaf [o19x2039])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0228 : Tree := (.leaf [o19x2269,o19x6251])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0229 : Tree := (.leaf [o19x6206,o19x6251])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0230 : Tree := (.leaf [o19x6206,o19x2039])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0231 : Tree := (.split
    [o19x6272,o19x6252,o19x6232,o19x6237,o19x2072] q19x9f2Part0227 q19x9f2Part0228
    q19x9f2Part0229 q19x9f2Part0230)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0232 : Tree := (.leaf [o19x6045])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0233 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0235 : Tree := (.leaf [o19x2496])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0236 : Tree := (.split
    [o19x6206,o19x6207,o19x2039,o19x6228,o19x6237,o19x6234] q19x9f2Part0232 q19x9f2Part0233
    q19x9f2Part0234 q19x9f2Part0235)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0237 : Tree := (.split [o19x1723, o19x2084, o19x6208,
    o19x6248, o19x6236, o19x6226, o19x2038, o19x2040,
   o19x6227, o19x2091, o19x1948, o19x2093, o19x1980, o19x2048, o19x2346, o19x6266, o19x2098,
   o19x2290, o19x6307, o19x6230, o19x6036, o19x6339, o19x2129, o19x6249, o19x6224, o19x6315]
    q19x9f2Part0221 q19x9f2Part0226 q19x9f2Part0231 q19x9f2Part0236)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0238 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0239 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0240 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0241 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0242 : Tree := (.split [o19x2547, o19x1705] q19x9f2Part0238
    q19x9f2Part0239 q19x9f2Part0240 q19x9f2Part0241)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0243 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0244 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0245 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0246 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0247 : Tree := (.split [o19x2547,o19x1705] q19x9f2Part0243
    q19x9f2Part0244 q19x9f2Part0245 q19x9f2Part0246)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0248 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0249 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0250 : Tree := (.leaf [o19x6234])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0251 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0252 : Tree := (.split [o19x6207,o19x2038] q19x9f2Part0248
    q19x9f2Part0249 q19x9f2Part0250 q19x9f2Part0251)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0253 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0254 : Tree := (.split [o19x1723, o19x2084, o19x2085,
    o19x6045, o19x6208, o19x6248, o19x6226, o19x2039,
   o19x6227, o19x6228, o19x2090, o19x2091, o19x1948, o19x6022, o19x2093, o19x1764, o19x2047,
   o19x1980, o19x2346, o19x6340, o19x6307, o19x6230, o19x2067, o19x2068, o19x2129, o19x6224,
   o19x2390, o19x6326] q19x9f2Part0242 q19x9f2Part0247 q19x9f2Part0252 q19x9f2Part0253)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0255 : Tree := (.split [o19x2083, o19x6333, o19x6161,
    o19x2087, o19x6265, o19x6210, o19x6334, o19x1966,
   o19x1713, o19x2156, o19x2092, o19x6212, o19x6229, o19x6327, o19x2403, o19x1949, o19x2487,
   o19x1718, o19x6320, o19x6278, o19x1719, o19x2148, o19x6233, o19x6255, o19x6335, o19x2065,
   o19x2104, o19x6336, o19x2393, o19x6220, o19x1748, o19x6221, o19x6283, o19x6268, o19x2157,
   o19x2250, o19x2423, o19x2308] q19x9f2Part0195 q19x9f2Part0216 q19x9f2Part0237
    q19x9f2Part0254)
/-- Generated certificate helper. -/
noncomputable def q19x9f2Part0256 : Tree := (.split [] q19x9f2Part0040 q19x9f2Part0121
    q19x9f2Part0182 q19x9f2Part0255)

/-- Generated certificate tree. -/
noncomputable def q19x9f2 : Tree := q19x9f2Part0256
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
