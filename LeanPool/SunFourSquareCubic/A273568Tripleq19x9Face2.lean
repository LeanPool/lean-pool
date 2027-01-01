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
noncomputable def q19x9f2_part_0000 : Tree := (.leaf [o19x1700, o19x1701, o19x1728,
    o19x1710, o19x2090, o19x6047,
    o19x1683, o19x1688])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0001 : Tree := (.leaf [o19x1712, o19x1683])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0002 : Tree := (.leaf [o19x1683])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0003 : Tree := (.leaf [o19x2288])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0004 : Tree := (.leaf [o19x2288])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0005 : Tree := (.leaf [o19x1683])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0006 : Tree := (.split [o19x1700,o19x1783] q19x9f2_part_0002
    q19x9f2_part_0003 q19x9f2_part_0004 q19x9f2_part_0005)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0007 : Tree := (.leaf [o19x1683])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0009 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0010 : Tree := (.leaf [o19x6316])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0011 : Tree := (.split [o19x2172] q19x9f2_part_0007
    q19x9f2_part_0008 q19x9f2_part_0009 q19x9f2_part_0010)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0012 : Tree := (.leaf [o19x6047,o19x1683])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0013 : Tree := (.split [o19x1728, o19x6020, o19x6151,
    o19x1767, o19x6208, o19x1660, o19x1710, o19x2042,
   o19x1955, o19x1752, o19x6073, o19x1989, o19x1799, o19x2509, o19x6030, o19x6157, o19x6314,
   o19x6315] q19x9f2_part_0001 q19x9f2_part_0006 q19x9f2_part_0011 q19x9f2_part_0012)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0014 : Tree := (.leaf [o19x1701, o19x1728, o19x6151,
    o19x1767, o19x1660, o19x1710, o19x6047, o19x6317,
   o19x6031])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0015 : Tree := (.leaf [o19x1700, o19x1710])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0016 : Tree := (.leaf [o19x1700,o19x1710])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0017 : Tree := (.leaf [o19x2107])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0018 : Tree := (.leaf [o19x2107])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0019 : Tree := (.split [o19x1728, o19x6151, o19x1767,
    o19x1660, o19x1989, o19x6142, o19x6266, o19x6031,
   o19x6318, o19x6076, o19x6134] q19x9f2_part_0015 q19x9f2_part_0016 q19x9f2_part_0017
    q19x9f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0020 : Tree := (.leaf [o19x1660, o19x6076])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0021 : Tree := (.leaf [o19x6076,o19x1691,o19x6041])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0022 : Tree := (.leaf [o19x6076,o19x1691])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0023 : Tree := (.leaf [o19x2087])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0024 : Tree := (.split [o19x6151, o19x1767, o19x6236,
    o19x6226, o19x6265, o19x6210, o19x6199, o19x6022,
   o19x6142, o19x6221] q19x9f2_part_0020 q19x9f2_part_0021 q19x9f2_part_0022 q19x9f2_part_0023)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0025 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0026 : Tree := (.leaf [o19x1728,o19x6076])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0027 : Tree := (.leaf [o19x2087])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0028 : Tree := (.leaf [o19x2083,o19x1728])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0029 : Tree := (.split [o19x2107, o19x6151, o19x6045,
    o19x6226, o19x6265, o19x6210, o19x1660, o19x1710,
   o19x6266, o19x6221, o19x1783, o19x6319] q19x9f2_part_0025 q19x9f2_part_0026 q19x9f2_part_0027
    q19x9f2_part_0028)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0030 : Tree := (.split [o19x6208, o19x1705, o19x2039,
    o19x2156, o19x1948, o19x2042, o19x2043, o19x1752,
   o19x2048, o19x1719, o19x6233, o19x6215, o19x6316, o19x2291, o19x6157, o19x2172, o19x2154]
    q19x9f2_part_0014 q19x9f2_part_0019 q19x9f2_part_0024 q19x9f2_part_0029)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0031 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0032 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0033 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0034 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0036 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0037 : Tree := (.split [o19x2048,o19x6321,o19x6315]
    q19x9f2_part_0033 q19x9f2_part_0034 q19x9f2_part_0035 q19x9f2_part_0036)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0038 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0039 : Tree := (.split [o19x1728, o19x2369, o19x6045,
    o19x1705, o19x2039, o19x1660, o19x1710, o19x2090,
   o19x6047, o19x2043, o19x6320, o19x1989, o19x2119, o19x6316, o19x2308, o19x6319] q19x9f2_part_0031
    q19x9f2_part_0032 q19x9f2_part_0037 q19x9f2_part_0038)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0040 : Tree := (.split [o19x6044, o19x1724, o19x6272,
    o19x6161, o19x6063, o19x1704, o19x6046,
    o19x1966, o19x6228, o19x1713, o19x2091, o19x1949, o19x2355, o19x1718, o19x6278, o19x2095,
    o19x1780, o19x2357, o19x6307, o19x1781, o19x6308, o19x2170, o19x6309, o19x6250, o19x6077,
    o19x6078, o19x2360, o19x6172, o19x1987, o19x6310, o19x6311, o19x6312, o19x2361, o19x6177,
    o19x6043, o19x6313] q19x9f2_part_0000 q19x9f2_part_0013 q19x9f2_part_0030 q19x9f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0041 : Tree := (.leaf [o19x6053])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0042 : Tree := (.leaf [o19x6053])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0043 : Tree := (.leaf [o19x6053])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0044 : Tree := (.leaf [o19x1710])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0045 : Tree := (.split [o19x1724, o19x1728, o19x6020,
    o19x1660, o19x1968, o19x2288, o19x6056, o19x2095, o19x1809,
   o19x1815] q19x9f2_part_0041 q19x9f2_part_0042 q19x9f2_part_0043 q19x9f2_part_0044)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0046 : Tree := (.leaf [o19x6053, o19x6056])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0047 : Tree := (.leaf [o19x6053,o19x6056])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0049 : Tree := (.leaf [o19x1724,o19x2042])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0050 : Tree := (.split [o19x1728, o19x1660, o19x1668,
    o19x1968, o19x2288, o19x6170, o19x1809, o19x1815,
   o19x1944] q19x9f2_part_0046 q19x9f2_part_0047 q19x9f2_part_0048 q19x9f2_part_0049)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0051 : Tree := (.leaf [o19x1728,
   o19x1660, o19x6170, o19x1815])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0052 : Tree := (.leaf [o19x6168,o19x1815])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0053 : Tree := (.leaf [o19x6168,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0054 : Tree := (.leaf [o19x1728,o19x2279,o19x1689,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0055 : Tree := (.split [o19x1724, o19x6236, o19x2042,
    o19x1968, o19x2288, o19x6156, o19x2385] q19x9f2_part_0051 q19x9f2_part_0052 q19x9f2_part_0053
    q19x9f2_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0056 : Tree := (.leaf [o19x1710,
   o19x2288])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0057 : Tree := (.leaf [o19x2288,o19x1809])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0058 : Tree := (.leaf [o19x2288])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0059 : Tree := (.leaf [o19x1710])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0060 : Tree := (.split [o19x1724, o19x1728, o19x1660,
    o19x2042, o19x2095, o19x1815, o19x2360] q19x9f2_part_0056 q19x9f2_part_0057 q19x9f2_part_0058
    q19x9f2_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0061 : Tree := (.split [o19x2547, o19x1703, o19x6161,
    o19x6141, o19x1713, o19x2091, o19x2296,
   o19x6152, o19x1734, o19x1935, o19x1989, o19x1962, o19x1726, o19x6076, o19x1781, o19x6157,
   o19x2170, o19x1687, o19x6060, o19x6077, o19x6078, o19x1987, o19x6177, o19x6134] q19x9f2_part_0045
    q19x9f2_part_0050 q19x9f2_part_0055 q19x9f2_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0062 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0064 : Tree := (.leaf [o19x6176])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0065 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0066 : Tree := (.split [o19x6168, o19x1815, o19x6177]
    q19x9f2_part_0062 q19x9f2_part_0063 q19x9f2_part_0064 q19x9f2_part_0065)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0067 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0071 : Tree := (.split [o19x6168,o19x6176,o19x2001,o19x6177]
    q19x9f2_part_0067 q19x9f2_part_0068 q19x9f2_part_0069 q19x9f2_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0074 : Tree := (.leaf [o19x1719])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0075 : Tree := (.leaf [o19x1719])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0076 : Tree := (.split [o19x6168,o19x6176,o19x2001,o19x6177]
    q19x9f2_part_0072 q19x9f2_part_0073 q19x9f2_part_0074 q19x9f2_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0077 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0079 : Tree := (.leaf [o19x2042])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0080 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0081 : Tree := (.split
    [o19x6168,o19x6176,o19x2001,o19x6324,o19x6177] q19x9f2_part_0077 q19x9f2_part_0078
    q19x9f2_part_0079 q19x9f2_part_0080)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0082 : Tree := (.split [o19x1724, o19x1703, o19x6236,
    o19x6100, o19x1713, o19x2296, o19x6101, o19x1968,
   o19x1752, o19x6111, o19x2288, o19x6026, o19x1734, o19x2401, o19x6170, o19x1989, o19x6149,
   o19x1809, o19x6156, o19x1781, o19x2385, o19x6060, o19x6078, o19x1987, o19x1943] q19x9f2_part_0066
    q19x9f2_part_0071 q19x9f2_part_0076 q19x9f2_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0083 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0084 : Tree := (.leaf [o19x1713])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0085 : Tree := (.leaf [o19x2111])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0086 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0087 : Tree := (.split [o19x1752, o19x6111, o19x6078,
   o19x6324, o19x6103] q19x9f2_part_0083 q19x9f2_part_0084 q19x9f2_part_0085 q19x9f2_part_0086)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0088 : Tree := (.leaf [o19x1713,o19x6177])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0091 : Tree := (.leaf [o19x6324])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0092 : Tree := (.split [o19x2111,o19x6111,o19x2406,o19x6103]
    q19x9f2_part_0088 q19x9f2_part_0089 q19x9f2_part_0090 q19x9f2_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0094 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0097 : Tree := (.split [o19x2257,o19x6275,o19x6111,o19x6233]
    q19x9f2_part_0093 q19x9f2_part_0094 q19x9f2_part_0095 q19x9f2_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0098 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0099 : Tree := (.leaf [o19x6111,o19x6103])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0100 : Tree := (.leaf [o19x2257,o19x6111])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0101 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0102 : Tree := (.split [o19x2111,o19x6233,o19x6324]
    q19x9f2_part_0098 q19x9f2_part_0099 q19x9f2_part_0100 q19x9f2_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0103 : Tree := (.split [o19x6168, o19x1724, o19x6272,
    o19x6236, o19x2042, o19x2296, o19x6325, o19x1719,
   o19x6240, o19x6060, o19x2388, o19x2001, o19x1943] q19x9f2_part_0087 q19x9f2_part_0092
    q19x9f2_part_0097 q19x9f2_part_0102)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0104 : Tree := (.leaf [o19x1728, o19x6316, o19x6318,
   o19x1815])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0105 : Tree := (.leaf [o19x6325,o19x1734,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0106 : Tree := (.leaf [o19x6325,o19x2118,o19x2388,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0107 : Tree := (.leaf [o19x6316,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0108 : Tree := (.split [o19x6228, o19x2091, o19x2296,
    o19x1718, o19x1989, o19x1726,
   o19x2100, o19x1781, o19x6077, o19x2360, o19x6245] q19x9f2_part_0104 q19x9f2_part_0105
    q19x9f2_part_0106 q19x9f2_part_0107)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0109 : Tree := (.leaf [o19x2100])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0110 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0111 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0112 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0113 : Tree := (.split [o19x6287, o19x2091, o19x2296,
    o19x6325, o19x1734, o19x1989, o19x1726, o19x6156,
   o19x2385, o19x6060, o19x2001] q19x9f2_part_0109 q19x9f2_part_0110 q19x9f2_part_0111
    q19x9f2_part_0112)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0114 : Tree := (.leaf [o19x6168,o19x6233,o19x6266,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0115 : Tree := (.leaf [o19x2107, o19x1989, o19x6077])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0116 : Tree := (.leaf [o19x6325,o19x6240,o19x2388,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0117 : Tree := (.leaf [o19x6168,o19x6226])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0118 : Tree := (.leaf [o19x2107,o19x6226,o19x6265])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0119 : Tree := (.split [o19x6210, o19x6287, o19x6228,
    o19x2091, o19x2043, o19x1718, o19x2289, o19x2118,
   o19x6266, o19x2100, o19x6221] q19x9f2_part_0115 q19x9f2_part_0116 q19x9f2_part_0117
    q19x9f2_part_0118)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0120 : Tree := (.split [o19x1724, o19x6272, o19x6161,
    o19x6236, o19x2042, o19x2279, o19x1967, o19x6025,
   o19x2048, o19x1719, o19x2095, o19x6215, o19x6076, o19x2170, o19x2408, o19x1987, o19x1943,
   o19x1699, o19x6177] q19x9f2_part_0108 q19x9f2_part_0113 q19x9f2_part_0114 q19x9f2_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0121 : Tree := (.split [o19x1723, o19x6063, o19x6151,
    o19x6098, o19x6208, o19x6052, o19x1705, o19x1966,
   o19x1948, o19x6074, o19x6142, o19x6322, o19x1722, o19x6163, o19x1810, o19x1997, o19x2246,
   o19x2378, o19x6158, o19x2364, o19x6172, o19x2172, o19x2102, o19x2382, o19x1691, o19x6174,
   o19x2383, o19x6323, o19x1958, o19x6159, o19x6041, o19x6311, o19x2154, o19x1698, o19x6160,
   o19x2080] q19x9f2_part_0061 q19x9f2_part_0082 q19x9f2_part_0103 q19x9f2_part_0120)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0122 : Tree := (.leaf [o19x2083, o19x2043])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0123 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0124 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0125 : Tree := (.leaf [o19x2083,o19x2087])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0126 : Tree := (.split [o19x2107, o19x6151, o19x1767,
   o19x1704, o19x6079, o19x1718, o19x1691] q19x9f2_part_0122 q19x9f2_part_0123 q19x9f2_part_0124
    q19x9f2_part_0125)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0127 : Tree := (.leaf
    [o19x6168,o19x6063,o19x6151,o19x6098,o19x6052])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0128 : Tree := (.leaf [o19x1718])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0129 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0130 : Tree := (.leaf [o19x6264])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0131 : Tree := (.leaf [o19x1718])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0132 : Tree := (.split
    [o19x2083,o19x6270,o19x6098,o19x2087,o19x6212] q19x9f2_part_0128 q19x9f2_part_0129
    q19x9f2_part_0130 q19x9f2_part_0131)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0134 : Tree := (.leaf [o19x6270])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0135 : Tree := (.leaf [o19x6270])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0136 : Tree := (.leaf [o19x6270])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0137 : Tree := (.split
    [o19x2083,o19x2087,o19x6052,o19x6237,o19x1718] q19x9f2_part_0133 q19x9f2_part_0134
    q19x9f2_part_0135 q19x9f2_part_0136)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0138 : Tree := (.split [o19x1724, o19x6161, o19x1705,
    o19x6210, o19x2039,
   o19x1966, o19x6327, o19x1719, o19x6074, o19x2118, o19x6142, o19x6220, o19x6221, o19x6268,
   o19x6114, o19x2364, o19x2408, o19x2172, o19x1943] q19x9f2_part_0126 q19x9f2_part_0127
    q19x9f2_part_0132 q19x9f2_part_0137)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0139 : Tree := (.leaf [o19x6161,
   o19x6052])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0140 : Tree := (.leaf [o19x6052])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0141 : Tree := (.leaf [o19x2258,o19x6328])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0142 : Tree := (.leaf [o19x6161,o19x6052])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0143 : Tree := (.split [o19x6268, o19x6114, o19x6172]
    q19x9f2_part_0139 q19x9f2_part_0140 q19x9f2_part_0141 q19x9f2_part_0142)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0145 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0147 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0148 : Tree := (.split [o19x6328,o19x2392,o19x6027,o19x6172]
    q19x9f2_part_0144 q19x9f2_part_0145 q19x9f2_part_0146 q19x9f2_part_0147)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0149 : Tree := (.leaf [o19x6328])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0150 : Tree := (.leaf [o19x6328])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0151 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0152 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0153 : Tree := (.split [o19x2258,o19x2392,o19x2315,o19x6268]
    q19x9f2_part_0149 q19x9f2_part_0150 q19x9f2_part_0151 q19x9f2_part_0152)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0154 : Tree := (.leaf [o19x2083,o19x2258,o19x6268])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0155 : Tree := (.split [o19x6168, o19x1724, o19x6063,
    o19x6098, o19x1705, o19x6064, o19x6275, o19x2118,
   o19x2364, o19x2408, o19x2172] q19x9f2_part_0143 q19x9f2_part_0148 q19x9f2_part_0153
    q19x9f2_part_0154)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0156 : Tree := (.leaf [o19x2364])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0157 : Tree := (.leaf [o19x6063,o19x2364])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0158 : Tree := (.leaf [o19x1916,o19x2364])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0159 : Tree := (.leaf [o19x2280])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0160 : Tree := (.split [o19x1724] q19x9f2_part_0156
    q19x9f2_part_0157 q19x9f2_part_0158 q19x9f2_part_0159)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0161 : Tree := (.leaf [o19x1724,o19x6063,o19x2364])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0162 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0163 : Tree := (.leaf [o19x1919])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0164 : Tree := (.leaf [o19x1919])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0165 : Tree := (.leaf [o19x1919])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0166 : Tree := (.split [o19x1724,o19x1916] q19x9f2_part_0162
    q19x9f2_part_0163 q19x9f2_part_0164 q19x9f2_part_0165)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0168 : Tree := (.leaf [o19x1916])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0169 : Tree := (.leaf [o19x1916])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0170 : Tree := (.leaf [o19x6261])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0171 : Tree := (.split [o19x2280,o19x2104] q19x9f2_part_0167
    q19x9f2_part_0168 q19x9f2_part_0169 q19x9f2_part_0170)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0172 : Tree := (.split [o19x2083, o19x6264, o19x6270,
    o19x6252, o19x6227, o19x6275, o19x6237, o19x6238,
   o19x6273, o19x2296, o19x2111, o19x6107, o19x6277, o19x1777, o19x2118, o19x2349, o19x2415,
   o19x6329, o19x6330, o19x2159, o19x6331, o19x6268] q19x9f2_part_0160 q19x9f2_part_0161
    q19x9f2_part_0166 q19x9f2_part_0171)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0175 : Tree := (.leaf [o19x6264])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0176 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0177 : Tree := (.split [o19x1724, o19x6270, o19x1705]
    q19x9f2_part_0173 q19x9f2_part_0174 q19x9f2_part_0175 q19x9f2_part_0176)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0178 : Tree := (.leaf [o19x1724,o19x6264,o19x6270,o19x1705])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0179 : Tree := (.leaf [o19x6264,o19x6270,o19x6273,o19x6107])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0180 : Tree := (.leaf [o19x6264,o19x6270,o19x2065,o19x2122])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0181 : Tree := (.split [o19x2083, o19x6252, o19x6161,
    o19x6253, o19x2038, o19x6210, o19x6232, o19x6227,
   o19x2091, o19x6237, o19x6212, o19x2349, o19x2104, o19x2415, o19x2290, o19x6307, o19x2418,
   o19x2159, o19x6332, o19x6268, o19x6262, o19x6223] q19x9f2_part_0177 q19x9f2_part_0178
    q19x9f2_part_0179 q19x9f2_part_0180)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0182 : Tree := (.split [o19x1723, o19x6272, o19x6208,
    o19x6236, o19x6226, o19x6265, o19x6287, o19x2269,
   o19x2156, o19x2092, o19x1948, o19x2042, o19x6105, o19x6165, o19x6132, o19x1980, o19x2048,
   o19x6233, o19x6260, o19x2292, o19x1997, o19x6283, o19x2068, o19x2405, o19x6244, o19x2397,
   o19x6311, o19x6326, o19x2402] q19x9f2_part_0138 q19x9f2_part_0155 q19x9f2_part_0172
    q19x9f2_part_0181)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0183 : Tree := (.leaf [o19x6044, o19x2085, o19x1710,
   o19x6263, o19x6311])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0184 : Tree := (.leaf
    [o19x1706,o19x2048,o19x6074,o19x6337,o19x6311,o19x6319])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0185 : Tree := (.leaf [o19x2085])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0188 : Tree := (.leaf [o19x2085])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0189 : Tree := (.split [o19x1723,o19x2048,o19x6074,o19x2067]
    q19x9f2_part_0185 q19x9f2_part_0186 q19x9f2_part_0187 q19x9f2_part_0188)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0190 : Tree := (.leaf [o19x6311])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0191 : Tree := (.leaf [o19x2390])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0192 : Tree := (.leaf [o19x6057])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0193 : Tree := (.leaf [o19x6057])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0194 : Tree := (.split [o19x6044,o19x2344,o19x2085,o19x2067]
    q19x9f2_part_0190 q19x9f2_part_0191 q19x9f2_part_0192 q19x9f2_part_0193)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0195 : Tree := (.split [o19x1724, o19x2303, o19x2084,
    o19x6272, o19x6063,
   o19x6045, o19x1704, o19x1705, o19x6226, o19x2039, o19x6227, o19x6228, o19x2090, o19x2091,
   o19x2355, o19x2045, o19x6230, o19x6310, o19x6315] q19x9f2_part_0183 q19x9f2_part_0184
    q19x9f2_part_0189 q19x9f2_part_0194)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0196 : Tree := (.leaf [o19x2084, o19x2090, o19x6311,
   o19x6319])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0197 : Tree := (.leaf [o19x2084,o19x6151,o19x6236])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0198 : Tree := (.leaf [o19x2084,o19x6151,o19x6236])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0199 : Tree := (.leaf [o19x2084,o19x6236])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0200 : Tree := (.split [o19x6063, o19x6045, o19x6046]
    q19x9f2_part_0196 q19x9f2_part_0197 q19x9f2_part_0198 q19x9f2_part_0199)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0201 : Tree := (.leaf [o19x6311])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0202 : Tree := (.leaf [o19x6311])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0203 : Tree := (.leaf [o19x2084])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0204 : Tree := (.leaf [o19x2084])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0205 : Tree := (.split
    [o19x6151,o19x6236,o19x6287,o19x6079,o19x6142] q19x9f2_part_0201 q19x9f2_part_0202
    q19x9f2_part_0203 q19x9f2_part_0204)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0208 : Tree := (.leaf [o19x6237])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0210 : Tree := (.split
    [o19x2084,o19x6248,o19x6236,o19x2346,o19x6142,o19x6230] q19x9f2_part_0206 q19x9f2_part_0207
    q19x9f2_part_0208 q19x9f2_part_0209)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0211 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0212 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0213 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0214 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0215 : Tree := (.split
    [o19x2084,o19x6248,o19x6236,o19x2346,o19x6230] q19x9f2_part_0211 q19x9f2_part_0212
    q19x9f2_part_0213 q19x9f2_part_0214)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0216 : Tree := (.split [o19x1723, o19x1724, o19x6272,
    o19x1704, o19x1705, o19x6226, o19x2039, o19x6228,
   o19x6022, o19x2247, o19x1980, o19x2048, o19x6074, o19x6266, o19x6338, o19x2405, o19x2408,
   o19x6310] q19x9f2_part_0200 q19x9f2_part_0205 q19x9f2_part_0210 q19x9f2_part_0215)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0217 : Tree := (.leaf [o19x1724,
   o19x6045, o19x1704])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0218 : Tree := (.leaf [o19x1724,o19x6045,o19x1704])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0219 : Tree := (.leaf [o19x6232,o19x6237])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0220 : Tree := (.leaf [o19x6045,o19x6232,o19x2068])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0221 : Tree := (.split [o19x6272, o19x1705, o19x2039,
    o19x6228, o19x6022, o19x2072] q19x9f2_part_0217 q19x9f2_part_0218 q19x9f2_part_0219
    q19x9f2_part_0220)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0222 : Tree := (.leaf [o19x6228])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0225 : Tree := (.leaf [o19x6228])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0226 : Tree := (.split [o19x6272, o19x6252, o19x1705,
    o19x2039, o19x2269, o19x6232, o19x6237, o19x6074] q19x9f2_part_0222 q19x9f2_part_0223
    q19x9f2_part_0224 q19x9f2_part_0225)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0227 : Tree := (.leaf [o19x2039])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0228 : Tree := (.leaf [o19x2269,o19x6251])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0229 : Tree := (.leaf [o19x6206,o19x6251])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0230 : Tree := (.leaf [o19x6206,o19x2039])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0231 : Tree := (.split
    [o19x6272,o19x6252,o19x6232,o19x6237,o19x2072] q19x9f2_part_0227 q19x9f2_part_0228
    q19x9f2_part_0229 q19x9f2_part_0230)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0232 : Tree := (.leaf [o19x6045])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0233 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0235 : Tree := (.leaf [o19x2496])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0236 : Tree := (.split
    [o19x6206,o19x6207,o19x2039,o19x6228,o19x6237,o19x6234] q19x9f2_part_0232 q19x9f2_part_0233
    q19x9f2_part_0234 q19x9f2_part_0235)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0237 : Tree := (.split [o19x1723, o19x2084, o19x6208,
    o19x6248, o19x6236, o19x6226, o19x2038, o19x2040,
   o19x6227, o19x2091, o19x1948, o19x2093, o19x1980, o19x2048, o19x2346, o19x6266, o19x2098,
   o19x2290, o19x6307, o19x6230, o19x6036, o19x6339, o19x2129, o19x6249, o19x6224, o19x6315]
    q19x9f2_part_0221 q19x9f2_part_0226 q19x9f2_part_0231 q19x9f2_part_0236)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0238 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0239 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0240 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0241 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0242 : Tree := (.split [o19x2547, o19x1705] q19x9f2_part_0238
    q19x9f2_part_0239 q19x9f2_part_0240 q19x9f2_part_0241)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0243 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0244 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0245 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0246 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0247 : Tree := (.split [o19x2547,o19x1705] q19x9f2_part_0243
    q19x9f2_part_0244 q19x9f2_part_0245 q19x9f2_part_0246)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0248 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0249 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0250 : Tree := (.leaf [o19x6234])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0251 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0252 : Tree := (.split [o19x6207,o19x2038] q19x9f2_part_0248
    q19x9f2_part_0249 q19x9f2_part_0250 q19x9f2_part_0251)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0253 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0254 : Tree := (.split [o19x1723, o19x2084, o19x2085,
    o19x6045, o19x6208, o19x6248, o19x6226, o19x2039,
   o19x6227, o19x6228, o19x2090, o19x2091, o19x1948, o19x6022, o19x2093, o19x1764, o19x2047,
   o19x1980, o19x2346, o19x6340, o19x6307, o19x6230, o19x2067, o19x2068, o19x2129, o19x6224,
   o19x2390, o19x6326] q19x9f2_part_0242 q19x9f2_part_0247 q19x9f2_part_0252 q19x9f2_part_0253)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0255 : Tree := (.split [o19x2083, o19x6333, o19x6161,
    o19x2087, o19x6265, o19x6210, o19x6334, o19x1966,
   o19x1713, o19x2156, o19x2092, o19x6212, o19x6229, o19x6327, o19x2403, o19x1949, o19x2487,
   o19x1718, o19x6320, o19x6278, o19x1719, o19x2148, o19x6233, o19x6255, o19x6335, o19x2065,
   o19x2104, o19x6336, o19x2393, o19x6220, o19x1748, o19x6221, o19x6283, o19x6268, o19x2157,
   o19x2250, o19x2423, o19x2308] q19x9f2_part_0195 q19x9f2_part_0216 q19x9f2_part_0237
    q19x9f2_part_0254)
/-- Generated certificate helper. -/
noncomputable def q19x9f2_part_0256 : Tree := (.split [] q19x9f2_part_0040 q19x9f2_part_0121
    q19x9f2_part_0182 q19x9f2_part_0255)

/-- Generated certificate tree. -/
noncomputable def q19x9f2 : Tree := q19x9f2_part_0256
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
