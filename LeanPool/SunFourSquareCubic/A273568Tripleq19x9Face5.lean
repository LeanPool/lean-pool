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


/-- Subdivision tree `q19x9f5` for the tripleq19x9face5 case. -/
noncomputable def q19x9f5_part_0000 : Tree := (.leaf [o19x6236, o19x6148, o19x1941,
    o19x6177])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0001 : Tree := (.leaf [o19x1824,o19x6175,o19x6148,o19x1941])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0002 : Tree := (.leaf [o19x6236,o19x2154,o19x2080,o19x6177])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0003 : Tree := (.leaf [o19x6236,o19x6148])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0004 : Tree := (.split [o19x6086, o19x6106, o19x1713,
    o19x1989, o19x6146, o19x6078, o19x2172,
    o19x2001] q19x9f5_part_0000 q19x9f5_part_0001 q19x9f5_part_0002 q19x9f5_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0005 : Tree := (.leaf [o19x1713, o19x1815, o19x1941])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0006 : Tree := (.leaf [o19x6056,o19x1815,o19x1941])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0007 : Tree := (.leaf [o19x1713,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0008 : Tree := (.leaf [o19x6056,o19x1905,o19x1815])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0009 : Tree := (.split [o19x6086, o19x1824, o19x6106,
    o19x6175, o19x1989, o19x6146, o19x6148, o19x1816,
   o19x6078] q19x9f5_part_0005 q19x9f5_part_0006 q19x9f5_part_0007 q19x9f5_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0010 : Tree := (.leaf [o19x6208,
   o19x6146, o19x6078, o19x2154, o19x2080])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0011 : Tree := (.leaf [o19x6393,o19x6146,o19x6078])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0012 : Tree := (.leaf
    [o19x6208,o19x6275,o19x6393,o19x6146,o19x2154,o19x2080])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0013 : Tree := (.leaf [o19x6275,o19x1989,o19x6393,o19x2154])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0014 : Tree := (.split [o19x1705, o19x6236, o19x6106,
    o19x1713, o19x2172, o19x2001, o19x2136] q19x9f5_part_0010 q19x9f5_part_0011 q19x9f5_part_0012
    q19x9f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0015 : Tree := (.leaf [o19x6236, o19x1713,
   o19x6146])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0016 : Tree := (.leaf
    [o19x1824,o19x6175,o19x6056,o19x2261,o19x6148,o19x6435,o19x6436])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0017 : Tree := (.leaf
    [o19x6236,o19x1713,o19x6275,o19x6435,o19x6436])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0018 : Tree := (.leaf
    [o19x6236,o19x6275,o19x2261,o19x6435,o19x6436])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0019 : Tree := (.split [o19x6086, o19x6106, o19x6393,
    o19x1905, o19x2001, o19x2136] q19x9f5_part_0015 q19x9f5_part_0016 q19x9f5_part_0017
    q19x9f5_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0020 : Tree := (.split [o19x6168, o19x1703, o19x6020,
    o19x6063,
    o19x6098, o19x6052, o19x1657, o19x6054, o19x6141, o19x6273, o19x1826, o19x1968, o19x1752,
    o19x6026, o19x1795, o19x6074, o19x6170, o19x1935, o19x6142, o19x6029, o19x6155, o19x6145,
    o19x1680, o19x6166, o19x6284, o19x6172, o19x1943, o19x6159, o19x6041, o19x2423, o19x1944,
    o19x6160] q19x9f5_part_0004 q19x9f5_part_0009 q19x9f5_part_0014 q19x9f5_part_0019)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0021 : Tree := (.leaf [o19x1889, o19x6155, o19x1941])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0022 : Tree := (.leaf
    [o19x6053,o19x1955,o19x1889,o19x2261,o19x1941,o19x6097])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0023 : Tree := (.leaf
    [o19x1889,o19x2261,o19x6155,o19x2001,o19x6435])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0024 : Tree := (.leaf [o19x1889,o19x2261,o19x2444])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0025 : Tree := (.split [o19x6168, o19x6054, o19x6148,
   o19x1815, o19x6159, o19x6160, o19x6167] q19x9f5_part_0021 q19x9f5_part_0022 q19x9f5_part_0023
    q19x9f5_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0026 : Tree := (.leaf [o19x1656, o19x6114])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0027 : Tree := (.leaf [o19x1656,o19x6114])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0028 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0029 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0030 : Tree := (.split [o19x6050, o19x1728, o19x2240,
    o19x6053, o19x6054, o19x1955, o19x2261, o19x2444,
   o19x1815] q19x9f5_part_0026 q19x9f5_part_0027 q19x9f5_part_0028 q19x9f5_part_0029)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0031 : Tree := (.leaf [o19x6054, o19x6148])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0032 : Tree := (.leaf [o19x6054,o19x6148,o19x6401])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0033 : Tree := (.leaf [o19x6054,o19x6275])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0034 : Tree := (.leaf [o19x6275,o19x6148])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0035 : Tree := (.split [o19x6168, o19x2261, o19x6155,
    o19x2001, o19x6435, o19x6159, o19x6436, o19x6160,
   o19x6438] q19x9f5_part_0031 q19x9f5_part_0032 q19x9f5_part_0033 q19x9f5_part_0034)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0037 : Tree := (.leaf [o19x6118,o19x6439,o19x1815])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0038 : Tree := (.leaf [o19x2532])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0039 : Tree := (.leaf [o19x6118,o19x6439,o19x2532])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0040 : Tree := (.split
    [o19x6168,o19x6050,o19x2240,o19x6053,o19x1955,o19x2261,o19x2444] q19x9f5_part_0036
    q19x9f5_part_0037 q19x9f5_part_0038 q19x9f5_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0041 : Tree := (.split [o19x1907, o19x6098, o19x6086,
    o19x1657, o19x1824, o19x6106, o19x6100, o19x6175,
   o19x6141, o19x1826, o19x1968, o19x1752, o19x6328, o19x6026, o19x6385, o19x6056, o19x1795,
   o19x1780, o19x6027, o19x6170, o19x1935, o19x6142, o19x6393, o19x6029, o19x1905, o19x6437,
   o19x6145, o19x1680, o19x6090, o19x2302, o19x2447, o19x1809, o19x6156, o19x6284, o19x1816,
   o19x6172, o19x1943, o19x6104, o19x1901, o19x1944] q19x9f5_part_0025 q19x9f5_part_0030
    q19x9f5_part_0035 q19x9f5_part_0040)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0042 : Tree := (.leaf [o19x6208, o19x6026, o19x1719,
    o19x6029, o19x2080])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0043 : Tree := (.leaf [o19x6026,o19x6029,o19x6166])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0044 : Tree := (.leaf
    [o19x2303,o19x2304,o19x6208,o19x6280,o19x2309])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0045 : Tree := (.leaf
    [o19x2304,o19x2275,o19x6026,o19x6029,o19x2261,o19x1905,o19x2309])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0046 : Tree := (.split [o19x1907, o19x6052, o19x1705,
    o19x6054, o19x1752, o19x2118, o19x6240, o19x6145, o19x2172,
   o19x6103, o19x2154] q19x9f5_part_0042 q19x9f5_part_0043 q19x9f5_part_0044 q19x9f5_part_0045)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0047 : Tree := (.leaf [o19x1705, o19x6054])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0048 : Tree := (.leaf [o19x1826,o19x2289,o19x1804])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0049 : Tree := (.leaf [o19x2304,o19x2275,o19x6442,o19x2309])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0050 : Tree := (.leaf [o19x2275,o19x2289,o19x2532,o19x6442])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0051 : Tree := (.split [o19x1907, o19x1752, o19x6026,
    o19x6170, o19x6029, o19x2261, o19x1905, o19x6437,
   o19x6145, o19x2172] q19x9f5_part_0047 q19x9f5_part_0048 q19x9f5_part_0049 q19x9f5_part_0050)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0052 : Tree := (.leaf [o19x6208, o19x6052])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0053 : Tree := (.leaf [o19x6029,o19x2261,o19x1905])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0054 : Tree := (.leaf
    [o19x6208,o19x2261,o19x1905,o19x6218,o19x6244])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0055 : Tree := (.leaf [o19x6208,o19x2261,o19x1905,o19x6218])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0056 : Tree := (.split [o19x2303, o19x2304, o19x1705,
    o19x2257, o19x6280, o19x6233, o19x6174, o19x2309] q19x9f5_part_0052 q19x9f5_part_0053
    q19x9f5_part_0054 q19x9f5_part_0055)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0057 : Tree := (.leaf [o19x6029, o19x6103])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0058 : Tree := (.leaf [o19x6026,o19x6029,o19x6437,o19x2532])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0059 : Tree := (.leaf [o19x2303,o19x6218])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0060 : Tree := (.leaf [o19x2303])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0061 : Tree := (.split [o19x2304, o19x2257, o19x1752,
    o19x2275, o19x6280, o19x2289, o19x2261, o19x1905,
   o19x6442, o19x2309, o19x6443] q19x9f5_part_0057 q19x9f5_part_0058 q19x9f5_part_0059
    q19x9f5_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0062 : Tree := (.split [o19x6168, o19x6272, o19x6063,
    o19x6098, o19x6236, o19x1657, o19x6275, o19x2156,
   o19x1918, o19x2111, o19x2372, o19x1828, o19x6328, o19x2392, o19x1795, o19x1780, o19x6027,
   o19x6142, o19x6337, o19x6288, o19x6155, o19x6440, o19x1680, o19x6441, o19x6172, o19x2001,
   o19x1691, o19x6435, o19x6159, o19x6041, o19x2423, o19x6436, o19x6311, o19x2136] q19x9f5_part_0046
    q19x9f5_part_0051 q19x9f5_part_0056 q19x9f5_part_0061)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0063 : Tree := (.leaf [o19x6236, o19x6175, o19x2156,
    o19x1826])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0064 : Tree := (.leaf [o19x6053,o19x1826,o19x6160])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0065 : Tree := (.leaf [o19x6236,o19x2156,o19x2275,o19x6442])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0066 : Tree := (.leaf [o19x6053,o19x2247,o19x2275])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0067 : Tree := (.split [o19x6141, o19x1968, o19x6026,
    o19x1795,
   o19x1780, o19x6027, o19x6170, o19x6142, o19x6029, o19x6155, o19x6437, o19x2529, o19x1680,
   o19x2001, o19x6159] q19x9f5_part_0063 q19x9f5_part_0064 q19x9f5_part_0065 q19x9f5_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0068 : Tree := (.leaf [o19x6050, o19x2240,
   o19x6141, o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0069 : Tree := (.leaf
    [o19x6050,o19x2240,o19x6141,o19x6118,o19x2444,o19x6439])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0070 : Tree := (.leaf
    [o19x2240,o19x6141,o19x6382,o19x2275,o19x6155])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0071 : Tree := (.leaf
    [o19x2240,o19x6112,o19x6128,o19x6382,o19x6118,o19x6439])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0072 : Tree := (.split [o19x6053, o19x1824, o19x1826,
    o19x1968, o19x6026, o19x1795, o19x1780, o19x6027,
   o19x6142, o19x6437, o19x2471, o19x6368, o19x1680, o19x6159] q19x9f5_part_0068 q19x9f5_part_0069
    q19x9f5_part_0070 q19x9f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0073 : Tree := (.leaf [o19x6026, o19x6170, o19x6029,
   o19x6437, o19x6159])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0074 : Tree := (.leaf
    [o19x6053,o19x6026,o19x6029,o19x6437,o19x6159])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0075 : Tree := (.leaf [o19x6278,o19x6280,o19x2118,o19x6103])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0076 : Tree := (.leaf
    [o19x2267,o19x6053,o19x6026,o19x6280,o19x6439,o19x6437])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0077 : Tree := (.split [o19x6236, o19x6382, o19x2156,
    o19x6328, o19x2275, o19x1795, o19x1780, o19x6027,
   o19x6155, o19x6446, o19x1680, o19x6442, o19x2309] q19x9f5_part_0073 q19x9f5_part_0074
    q19x9f5_part_0075 q19x9f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0078 : Tree := (.leaf [o19x1824, o19x1968,
   o19x6026, o19x1795, o19x1780, o19x6155, o19x2529, o19x6446, o19x6442])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0079 : Tree := (.leaf [o19x1968, o19x6026, o19x1795,
    o19x1780, o19x6027, o19x6447, o19x6368, o19x1680,
   o19x6361, o19x6396, o19x6097])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0080 : Tree := (.leaf
    [o19x2267,o19x6317,o19x6439,o19x6155,o19x1680,o19x6361,o19x6396,o19x6442])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0081 : Tree := (.leaf
    [o19x2267,o19x6439,o19x6155,o19x6368,o19x6361,o19x6396,o19x1897])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0082 : Tree := (.split [o19x6053, o19x6128, o19x6382,
    o19x2247, o19x6437, o19x2471] q19x9f5_part_0078 q19x9f5_part_0079 q19x9f5_part_0080
    q19x9f5_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0083 : Tree := (.split [o19x6168, o19x1907, o19x1767,
    o19x6285, o19x1657, o19x6106, o19x6275, o19x6273,
   o19x1752, o19x6385, o19x2392, o19x2289, o19x6393, o19x2261, o19x1905, o19x1804, o19x6145,
   o19x6090, o19x6444, o19x6445, o19x6284, o19x1816, o19x6441, o19x2532, o19x6435, o19x6436,
   o19x2533, o19x6443, o19x6167, o19x6438] q19x9f5_part_0067 q19x9f5_part_0072 q19x9f5_part_0077
    q19x9f5_part_0082)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0084 : Tree := (.split [o19x1724, o19x6151, o19x1725,
    o19x6287, o19x1773, o19x2296, o19x1967,
    o19x2411, o19x1916, o19x6111, o19x2288, o19x1734, o19x2401, o19x6433, o19x6116, o19x1976,
    o19x1961, o19x1983, o19x1999, o19x2362, o19x1833, o19x1977, o19x6249, o19x6434, o19x6060,
    o19x6291, o19x6158, o19x1814, o19x2364, o19x6176, o19x6094, o19x1986, o19x1987, o19x6117,
    o19x1979, o19x6286, o19x2525, o19x6134] q19x9f5_part_0020 q19x9f5_part_0041 q19x9f5_part_0062
    q19x9f5_part_0083)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0085 : Tree := (.leaf [o19x6054])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0086 : Tree := (.leaf [o19x6054])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0087 : Tree := (.leaf [o19x1986])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0088 : Tree := (.leaf [o19x6126])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0089 : Tree := (.split [o19x1724, o19x1847, o19x1656,
    o19x6071, o19x1851, o19x2261,
   o19x2362, o19x6060] q19x9f5_part_0085 q19x9f5_part_0086 q19x9f5_part_0087 q19x9f5_part_0088)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0090 : Tree := (.leaf [o19x2261])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0091 : Tree := (.leaf [o19x6127])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0092 : Tree := (.leaf [o19x2261])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0093 : Tree := (.leaf [o19x6128,o19x2261])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0094 : Tree := (.split
    [o19x1847,o19x1656,o19x6126,o19x6100,o19x6071,o19x1851] q19x9f5_part_0090 q19x9f5_part_0091
    q19x9f5_part_0092 q19x9f5_part_0093)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0095 : Tree := (.leaf [o19x6168,
   o19x1847])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0096 : Tree := (.leaf [o19x1847,o19x1656,o19x6126])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0097 : Tree := (.leaf [o19x6168,o19x2532])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0098 : Tree := (.leaf [o19x6168,o19x1847,o19x6128])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0099 : Tree := (.split [o19x1724, o19x2269, o19x1851,
    o19x2261, o19x2362, o19x6060, o19x1986] q19x9f5_part_0095 q19x9f5_part_0096 q19x9f5_part_0097
    q19x9f5_part_0098)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0104 : Tree := (.split
    [o19x1847,o19x1656,o19x6128,o19x6127,o19x2269,o19x1851,o19x1799,o19x2261] q19x9f5_part_0100
    q19x9f5_part_0101 q19x9f5_part_0102 q19x9f5_part_0103)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0105 : Tree := (.split [o19x6050, o19x6084, o19x2240,
    o19x6112, o19x6098, o19x6086, o19x1659,
   o19x1773, o19x6141, o19x1955, o19x1826, o19x1714, o19x1916, o19x6132, o19x1752, o19x6026,
   o19x2401, o19x6029, o19x2444, o19x6090, o19x2479, o19x1854, o19x1833, o19x1919, o19x2313,
   o19x2525, o19x6134] q19x9f5_part_0089 q19x9f5_part_0094 q19x9f5_part_0099 q19x9f5_part_0104)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0106 : Tree := (.leaf [o19x6071])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0107 : Tree := (.leaf [o19x6128,o19x1906])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0108 : Tree := (.leaf [o19x6128,o19x2261])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0109 : Tree := (.leaf [o19x6128,o19x2261])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0110 : Tree := (.split [o19x1790,
   o19x1861, o19x1752, o19x6026, o19x6029] q19x9f5_part_0106 q19x9f5_part_0107 q19x9f5_part_0108
    q19x9f5_part_0109)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0111 : Tree := (.leaf [o19x6130])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0112 : Tree := (.leaf [o19x6049,o19x6129])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0114 : Tree := (.leaf [o19x1928,o19x6129])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0115 : Tree := (.split
    [o19x6128,o19x1790,o19x6026,o19x1799,o19x6029,o19x1906] q19x9f5_part_0111 q19x9f5_part_0112
    q19x9f5_part_0113 q19x9f5_part_0114)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0116 : Tree := (.leaf [o19x1790])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0117 : Tree := (.leaf [o19x1790])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0118 : Tree := (.leaf [o19x6276])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0119 : Tree := (.leaf [o19x6276])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0120 : Tree := (.split
    [o19x6128,o19x6026,o19x1799,o19x6029,o19x2261] q19x9f5_part_0116 q19x9f5_part_0117
    q19x9f5_part_0118 q19x9f5_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0121 : Tree := (.leaf [o19x6026,
   o19x1799])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0122 : Tree := (.leaf [o19x1928,o19x6366,o19x2424])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0123 : Tree := (.leaf [o19x1928,o19x2267,o19x2424])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0124 : Tree := (.leaf [o19x1928,o19x2267,o19x2424])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0125 : Tree := (.split [o19x6128, o19x6129, o19x6382,
    o19x1861, o19x6276, o19x2261, o19x6125] q19x9f5_part_0121 q19x9f5_part_0122 q19x9f5_part_0123
    q19x9f5_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0126 : Tree := (.split [o19x1847, o19x6050, o19x6084,
    o19x6112, o19x6098, o19x1656, o19x6127, o19x1878,
   o19x6126, o19x1659, o19x1773, o19x6021, o19x6273, o19x1826, o19x1714, o19x6122, o19x1796,
   o19x2479, o19x1854, o19x1833, o19x1817, o19x6380, o19x2525, o19x6134] q19x9f5_part_0110
    q19x9f5_part_0115 q19x9f5_part_0120 q19x9f5_part_0125)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0127 : Tree := (.leaf [o19x6060])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0128 : Tree := (.leaf [o19x1847,o19x6060])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0129 : Tree := (.leaf [o19x6396])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0130 : Tree := (.leaf [o19x6396])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0131 : Tree := (.split [o19x6168, o19x6050, o19x6084,
    o19x2240, o19x6112, o19x1826, o19x6026,
   o19x2444, o19x2313, o19x1986] q19x9f5_part_0127 q19x9f5_part_0128 q19x9f5_part_0129
    q19x9f5_part_0130)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0132 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0134 : Tree := (.leaf [o19x6168,o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0135 : Tree := (.leaf [o19x6168,o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0136 : Tree := (.split [o19x1847, o19x6050, o19x6084,
    o19x6112, o19x2203, o19x1955, o19x1826, o19x1714,
   o19x1916, o19x1752, o19x6026, o19x1851, o19x6194, o19x6029, o19x1854, o19x1833, o19x6039]
    q19x9f5_part_0132 q19x9f5_part_0133 q19x9f5_part_0134 q19x9f5_part_0135)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0137 : Tree := (.leaf [o19x6112, o19x2288, o19x6026,
    o19x1795])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0138 : Tree := (.leaf [o19x6050,o19x2240,o19x6026,o19x1794])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0139 : Tree := (.leaf [o19x1826,o19x2247,o19x2288])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0140 : Tree := (.leaf [o19x6112,o19x6127,o19x1826])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0141 : Tree := (.split [o19x6168, o19x2267, o19x6252,
    o19x6151, o19x1657, o19x2258, o19x6396, o19x6176,
   o19x1986, o19x6286, o19x6167] q19x9f5_part_0137 q19x9f5_part_0138 q19x9f5_part_0139
    q19x9f5_part_0140)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0142 : Tree := (.leaf [o19x6050, o19x6026])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0143 : Tree := (.leaf [o19x6050])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0144 : Tree := (.leaf [o19x6050])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0145 : Tree := (.leaf [o19x6050])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0146 : Tree := (.split [o19x6168, o19x6084, o19x2267,
    o19x6112, o19x6127, o19x2203, o19x2258, o19x1826,
   o19x1794, o19x2117, o19x1889, o19x6396, o19x6286, o19x6167] q19x9f5_part_0142 q19x9f5_part_0143
    q19x9f5_part_0144 q19x9f5_part_0145)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0147 : Tree := (.split [o19x1767, o19x6128, o19x6287,
    o19x2269, o19x1773, o19x6064, o19x6382, o19x6273,
   o19x6357, o19x6385, o19x6392, o19x2261, o19x6449, o19x1993, o19x6282, o19x6145, o19x6450,
   o19x6090, o19x1919, o19x6284, o19x2532, o19x6436, o19x6097, o19x6443, o19x2525, o19x6438,
   o19x6134] q19x9f5_part_0131 q19x9f5_part_0136 q19x9f5_part_0141 q19x9f5_part_0146)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0148 : Tree := (.leaf [o19x1833])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0149 : Tree := (.leaf [o19x1928])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0150 : Tree := (.leaf [o19x1928])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0151 : Tree := (.leaf [o19x1928])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0152 : Tree := (.split [o19x6084, o19x1767,
   o19x1656, o19x6026, o19x2456, o19x6443] q19x9f5_part_0148 q19x9f5_part_0149 q19x9f5_part_0150
    q19x9f5_part_0151)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0153 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0154 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0155 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0156 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0157 : Tree := (.split
    [o19x6084,o19x1928,o19x1656,o19x2424,o19x2456] q19x9f5_part_0153 q19x9f5_part_0154
    q19x9f5_part_0155 q19x9f5_part_0156)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0158 : Tree := (.leaf [o19x6168,o19x6084])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0159 : Tree := (.leaf [o19x6084,o19x2456])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0160 : Tree := (.leaf [o19x6168,o19x2456])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0161 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0162 : Tree := (.split
    [o19x1928,o19x1767,o19x6366,o19x2424,o19x6399] q19x9f5_part_0158 q19x9f5_part_0159
    q19x9f5_part_0160 q19x9f5_part_0161)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0163 : Tree := (.leaf [o19x6084,o19x2456])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0164 : Tree := (.leaf [o19x2456])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0166 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0167 : Tree := (.split
    [o19x1928,o19x6366,o19x2424,o19x6300,o19x6384] q19x9f5_part_0163 q19x9f5_part_0164
    q19x9f5_part_0165 q19x9f5_part_0166)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0168 : Tree := (.split [o19x1847, o19x6050, o19x2267,
    o19x6112, o19x6128, o19x6127, o19x1878, o19x2203,
   o19x2204, o19x1918, o19x1826, o19x6276, o19x6122, o19x6194, o19x1832, o19x6090, o19x6365,
   o19x2479, o19x6398, o19x6451, o19x6380, o19x2525, o19x6438] q19x9f5_part_0152 q19x9f5_part_0157
    q19x9f5_part_0162 q19x9f5_part_0167)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0169 : Tree := (.split [o19x1907, o19x6264, o19x6270,
    o19x1903, o19x6053, o19x1824, o19x6113, o19x1888,
   o19x6023, o19x6133, o19x6111, o19x6118, o19x6056, o19x2454, o19x1797, o19x1905, o19x6448,
   o19x1804, o19x1961, o19x6439, o19x6437, o19x2471, o19x6368, o19x6361, o19x1951, o19x6444,
   o19x1816, o19x1897, o19x2536, o19x1909, o19x6096, o19x6435, o19x2533, o19x1901, o19x6402,
   o19x1908] q19x9f5_part_0105 q19x9f5_part_0126 q19x9f5_part_0147 q19x9f5_part_0168)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0170 : Tree := (.leaf [o19x6041])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0171 : Tree := (.leaf [o19x6041])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0172 : Tree := (.leaf [o19x6265])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0173 : Tree := (.leaf [o19x6265])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0174 : Tree := (.split [o19x1734, o19x1976,
   o19x6244, o19x6172, o19x1691, o19x6323, o19x2390] q19x9f5_part_0170 q19x9f5_part_0171
    q19x9f5_part_0172 q19x9f5_part_0173)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0175 : Tree := (.leaf [o19x6020,o19x2390,o19x6443])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0176 : Tree := (.leaf [o19x6020,o19x6284,o19x6443])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0177 : Tree := (.leaf [o19x6244,o19x2390])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0178 : Tree := (.leaf [o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0179 : Tree := (.split
    [o19x6385,o19x1734,o19x1976,o19x6172,o19x6323] q19x9f5_part_0175 q19x9f5_part_0176
    q19x9f5_part_0177 q19x9f5_part_0178)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0181 : Tree := (.leaf [o19x6443])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0182 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0183 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0184 : Tree := (.split
    [o19x6265,o19x6209,o19x2315,o19x6268,o19x6244,o19x2172] q19x9f5_part_0180 q19x9f5_part_0181
    q19x9f5_part_0182 q19x9f5_part_0183)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0185 : Tree := (.leaf [o19x6268])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0186 : Tree := (.leaf [o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0187 : Tree := (.leaf [o19x6268])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0188 : Tree := (.leaf [o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0189 : Tree := (.split [o19x2107,o19x6265,o19x6209,o19x2315]
    q19x9f5_part_0185 q19x9f5_part_0186 q19x9f5_part_0187 q19x9f5_part_0188)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0190 : Tree := (.split [o19x6168, o19x1724, o19x2303,
    o19x2304, o19x6272, o19x6098,
   o19x6452, o19x1773, o19x2156, o19x2092, o19x2411, o19x2403, o19x6320, o19x6278, o19x2118,
   o19x6142, o19x2261, o19x6317, o19x6288, o19x6155, o19x6218, o19x6158, o19x2364, o19x6176,
   o19x6442, o19x2423, o19x2309, o19x6286, o19x2361, o19x2525] q19x9f5_part_0174 q19x9f5_part_0179
    q19x9f5_part_0184 q19x9f5_part_0189)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0191 : Tree := (.leaf [o19x6236, o19x1752, o19x6328,
    o19x6278, o19x6027, o19x6446, o19x1680,
   o19x6218])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0192 : Tree := (.leaf
    [o19x2107,o19x1752,o19x6328,o19x6279,o19x6027,o19x6446,o19x6396])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0193 : Tree := (.leaf
    [o19x2303,o19x2304,o19x2107,o19x6236,o19x6278])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0194 : Tree := (.leaf
    [o19x2107,o19x2092,o19x6320,o19x2280,o19x6278,o19x6279,o19x2551])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0195 : Tree := (.split [o19x1724, o19x2477,
   o19x6098, o19x6053, o19x1773, o19x2156, o19x6240, o19x6317, o19x2529, o19x6284, o19x1816,
   o19x6442] q19x9f5_part_0191 q19x9f5_part_0192 q19x9f5_part_0193 q19x9f5_part_0194)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0196 : Tree := (.leaf [o19x1657, o19x6145,
   o19x2471, o19x6361, o19x2193])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0197 : Tree := (.leaf
    [o19x1657,o19x6447,o19x6437,o19x6145,o19x2471,o19x6361])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0198 : Tree := (.leaf [o19x2107,o19x2280])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0199 : Tree := (.leaf [o19x2280,o19x6447,o19x6361,o19x2193])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0200 : Tree := (.split [o19x1724, o19x1907, o19x1767,
    o19x6053, o19x6453, o19x1773, o19x1752, o19x6357,
   o19x6317, o19x6396, o19x6284, o19x1816, o19x6442, o19x6295] q19x9f5_part_0196 q19x9f5_part_0197
    q19x9f5_part_0198 q19x9f5_part_0199)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0201 : Tree := (.leaf [o19x2477, o19x2303, o19x2304])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0202 : Tree := (.leaf [o19x2477,o19x2529])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0203 : Tree := (.leaf [o19x2303,o19x2304,o19x6265])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0204 : Tree := (.leaf [o19x2083,o19x2477])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0205 : Tree := (.split [o19x1724, o19x2107, o19x6098,
    o19x6226, o19x1773, o19x2156, o19x2092, o19x2403,
   o19x2208, o19x2280, o19x6278, o19x6279, o19x6214, o19x2118, o19x6288, o19x2551, o19x6310,
   o19x2125] q19x9f5_part_0201 q19x9f5_part_0202 q19x9f5_part_0203 q19x9f5_part_0204)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0206 : Tree := (.leaf [o19x1724, o19x6098, o19x1773,
    o19x2208])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0207 : Tree := (.leaf
    [o19x1903,o19x6252,o19x1767,o19x1773,o19x6447,o19x6361,o19x1909])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0208 : Tree := (.leaf
    [o19x2083,o19x6252,o19x2156,o19x2092,o19x2208,o19x6278])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0209 : Tree := (.leaf
    [o19x2083,o19x6113,o19x2208,o19x2346,o19x6281,o19x6447,o19x6455])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0210 : Tree := (.split [o19x2477, o19x2107, o19x6226,
    o19x6360, o19x6276, o19x6229, o19x2280, o19x6357,
   o19x6279, o19x6214, o19x2118, o19x6454, o19x2551, o19x6284, o19x2244, o19x2197, o19x2268,
   o19x2125] q19x9f5_part_0206 q19x9f5_part_0207 q19x9f5_part_0208 q19x9f5_part_0209)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0211 : Tree := (.split [o19x6168, o19x6272, o19x2267,
    o19x6072, o19x2411, o19x6385, o19x1934, o19x2261,
   o19x6155, o19x6090, o19x6283, o19x2159, o19x6158, o19x6176, o19x2532, o19x2382, o19x6224,
   o19x2309, o19x6286, o19x6443, o19x6167, o19x2525, o19x6438] q19x9f5_part_0195 q19x9f5_part_0200
    q19x9f5_part_0205 q19x9f5_part_0210)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0212 : Tree := (.leaf [o19x1724, o19x6236, o19x1980,
    o19x6176])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0213 : Tree := (.leaf [o19x1724,o19x6236])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0214 : Tree := (.leaf [o19x1724,o19x6263])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0215 : Tree := (.leaf [o19x1724,o19x6263])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0216 : Tree := (.leaf [o19x6281,o19x6263])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0217 : Tree := (.split [o19x6168,o19x2267,o19x6286]
    q19x9f5_part_0213 q19x9f5_part_0214 q19x9f5_part_0215 q19x9f5_part_0216)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0218 : Tree := (.leaf [o19x1724])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0219 : Tree := (.leaf [o19x1724])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0220 : Tree := (.leaf [o19x1724])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0221 : Tree := (.leaf [o19x6281])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0222 : Tree := (.split
    [o19x6253,o19x1980,o19x2104,o19x6176,o19x6263] q19x9f5_part_0218 q19x9f5_part_0219
    q19x9f5_part_0220 q19x9f5_part_0221)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0225 : Tree := (.leaf [o19x2163])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0226 : Tree := (.leaf [o19x2163])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0227 : Tree := (.split
    [o19x2547,o19x2267,o19x6281,o19x6263,o19x6286] q19x9f5_part_0223 q19x9f5_part_0224
    q19x9f5_part_0225 q19x9f5_part_0226)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0228 : Tree := (.split [o19x2083, o19x2303, o19x2304,
    o19x6272, o19x6252, o19x6098, o19x6226, o19x6265,
   o19x6254, o19x6209, o19x6452, o19x2156, o19x2092, o19x6276, o19x2279, o19x2411, o19x2403,
   o19x2208, o19x2280, o19x6278, o19x6279, o19x2118, o19x6288, o19x2349, o19x6258, o19x6283,
   o19x2159, o19x6268, o19x6244, o19x2308] q19x9f5_part_0212 q19x9f5_part_0217 q19x9f5_part_0222
    q19x9f5_part_0227)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0229 : Tree := (.leaf [o19x2303, o19x2304, o19x6265,
    o19x6209, o19x2244])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0230 : Tree := (.leaf [o19x2477,o19x2244])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0231 : Tree := (.leaf
    [o19x2303,o19x2304,o19x6265,o19x6209,o19x2244,o19x6263])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0232 : Tree := (.leaf
    [o19x2477,o19x2303,o19x2304,o19x2244,o19x6263])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0233 : Tree := (.split [o19x6272, o19x6252, o19x6098,
    o19x2156, o19x2411,
   o19x6278, o19x6288, o19x2281] q19x9f5_part_0229 q19x9f5_part_0230 q19x9f5_part_0231
    q19x9f5_part_0232)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0234 : Tree := (.leaf [o19x6098,o19x2156,o19x6278])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0235 : Tree := (.leaf [o19x6072,o19x6113,o19x2346])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0236 : Tree := (.leaf
    [o19x6252,o19x6098,o19x2156,o19x6278,o19x2346])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0237 : Tree := (.leaf [o19x6113,o19x6278,o19x2163,o19x2346])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0238 : Tree := (.split
    [o19x2477,o19x6272,o19x6385,o19x2244,o19x6458] q19x9f5_part_0234 q19x9f5_part_0235
    q19x9f5_part_0236 q19x9f5_part_0237)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0239 : Tree := (.leaf [o19x2303, o19x2304, o19x6272,
    o19x6252, o19x6265, o19x6209, o19x6452, o19x6278,
   o19x2068, o19x2244, o19x6263])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0240 : Tree := (.leaf [o19x6252, o19x6265, o19x6263])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0241 : Tree := (.leaf [o19x6112,o19x6113,o19x6459])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0242 : Tree := (.leaf
    [o19x6252,o19x6112,o19x6265,o19x2186,o19x6263])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0243 : Tree := (.leaf
    [o19x6252,o19x6112,o19x2045,o19x2186,o19x6263])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0244 : Tree := (.split [o19x1907, o19x2038, o19x6237,
    o19x6278, o19x2163, o19x2346, o19x2281, o19x2244,
   o19x6458] q19x9f5_part_0240 q19x9f5_part_0241 q19x9f5_part_0242 q19x9f5_part_0243)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0245 : Tree := (.split [o19x6168, o19x2083, o19x2267,
    o19x6226, o19x6254, o19x6360, o19x6276, o19x6229,
   o19x2403, o19x2208, o19x2280, o19x6279, o19x6214, o19x2118, o19x6281, o19x6454, o19x2159,
   o19x6241, o19x1969, o19x6284, o19x2553, o19x6176, o19x2197, o19x6224, o19x6456, o19x6457,
   o19x2268, o19x2309, o19x6286] q19x9f5_part_0233 q19x9f5_part_0238 q19x9f5_part_0239
    q19x9f5_part_0244)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0246 : Tree := (.split [o19x6264, o19x6270, o19x6151,
    o19x6285, o19x6126, o19x2269, o19x6382, o19x6275,
   o19x2258, o19x6273, o19x2296, o19x2111, o19x6107, o19x2228, o19x6277, o19x2372, o19x1916,
   o19x2247, o19x2288, o19x2275, o19x6280, o19x2392, o19x2289, o19x1905, o19x6439, o19x6322,
   o19x6329, o19x2366, o19x6164, o19x6163, o19x1833, o19x6331, o19x6249, o19x1919, o19x1986,
   o19x6435, o19x6436] q19x9f5_part_0190 q19x9f5_part_0211 q19x9f5_part_0228 q19x9f5_part_0245)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0247 : Tree := (.leaf [o19x1724,
   o19x2288, o19x6280, o19x6437, o19x6145, o19x2471, o19x1897])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0248 : Tree := (.leaf
    [o19x6252,o19x6127,o19x6437,o19x6145,o19x1897])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0249 : Tree := (.leaf
    [o19x6252,o19x2038,o19x6453,o19x6279,o19x2193])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0250 : Tree := (.leaf
    [o19x2038,o19x2203,o19x6279,o19x6437,o19x2197])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0251 : Tree := (.split [o19x1907, o19x1903, o19x1767,
    o19x1773, o19x6056,
   o19x1905, o19x6368, o19x2382, o19x1909, o19x6435, o19x2525, o19x6134] q19x9f5_part_0247
    q19x9f5_part_0248 q19x9f5_part_0249 q19x9f5_part_0250)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0252 : Tree := (.leaf [o19x6112, o19x2525])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0253 : Tree := (.leaf [o19x1847,o19x6112,o19x2525])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0254 : Tree := (.leaf [o19x6342,o19x2525])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0255 : Tree := (.leaf [o19x1847,o19x6112,o19x6342])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0256 : Tree := (.split [o19x1907, o19x1903, o19x1767,
    o19x6127, o19x2203, o19x6366, o19x1773, o19x6122,
   o19x6056, o19x2117, o19x6437, o19x1897, o19x2382, o19x6451, o19x1909, o19x6435] q19x9f5_part_0252
    q19x9f5_part_0253 q19x9f5_part_0254 q19x9f5_part_0255)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0257 : Tree := (.leaf [o19x6317, o19x6442, o19x1909])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0258 : Tree := (.leaf [o19x2203,o19x1909])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0259 : Tree := (.leaf [o19x2083,o19x6455])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0260 : Tree := (.leaf [o19x2083,o19x2203,o19x1909])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0261 : Tree := (.split [o19x1907, o19x1767, o19x2038,
    o19x6453, o19x2111, o19x6279, o19x2289, o19x1905,
   o19x6281, o19x6331, o19x2246, o19x2244, o19x2193, o19x6458, o19x6399, o19x2197, o19x6435,
   o19x1901, o19x2525] q19x9f5_part_0257 q19x9f5_part_0258 q19x9f5_part_0259 q19x9f5_part_0260)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0262 : Tree := (.leaf [o19x1767,
   o19x2111, o19x2382, o19x2525])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0263 : Tree := (.leaf
    [o19x6129,o19x6122,o19x2117,o19x6296,o19x2382])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0264 : Tree := (.leaf [o19x6226,o19x2111,o19x6296,o19x2525])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0265 : Tree := (.leaf [o19x6129,o19x2111,o19x2117,o19x6296])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0266 : Tree := (.split [o19x1907, o19x1903, o19x2038,
    o19x6127, o19x2203, o19x6279, o19x1905, o19x6342,
   o19x6463, o19x2553, o19x2193, o19x2197, o19x1909, o19x6435, o19x1901] q19x9f5_part_0262
    q19x9f5_part_0263 q19x9f5_part_0264 q19x9f5_part_0265)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0267 : Tree := (.split [o19x6151, o19x6053, o19x6128,
    o19x6382, o19x2204, o19x2392, o19x2261, o19x6448,
   o19x6447, o19x6361, o19x2159, o19x1855, o19x1816, o19x6176, o19x1986, o19x1899, o19x6462,
   o19x6295, o19x6167, o19x6438] q19x9f5_part_0251 q19x9f5_part_0256 q19x9f5_part_0261
    q19x9f5_part_0266)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0268 : Tree := (.leaf [o19x6050, o19x1878])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0269 : Tree := (.leaf [o19x6050,o19x1878])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0270 : Tree := (.leaf [o19x1878,o19x6342])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0271 : Tree := (.leaf [o19x1878,o19x6342])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0272 : Tree := (.split [o19x6112, o19x6274, o19x2424,
    o19x1868, o19x1905,
   o19x6377, o19x6438] q19x9f5_part_0268 q19x9f5_part_0269 q19x9f5_part_0270 q19x9f5_part_0271)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0273 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0274 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0275 : Tree := (.leaf [o19x6274])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0276 : Tree := (.leaf [o19x6274])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0277 : Tree := (.split [o19x6050,o19x1878,o19x2424,o19x1868]
    q19x9f5_part_0273 q19x9f5_part_0274 q19x9f5_part_0275 q19x9f5_part_0276)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0278 : Tree := (.leaf [o19x1986,o19x2382])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0279 : Tree := (.leaf [o19x1878,o19x6377])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0280 : Tree := (.leaf [o19x1905,o19x6395,o19x2553])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0281 : Tree := (.leaf [o19x1905,o19x6395])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0282 : Tree := (.split
    [o19x6112,o19x6274,o19x2424,o19x6342,o19x6438] q19x9f5_part_0278 q19x9f5_part_0279
    q19x9f5_part_0280 q19x9f5_part_0281)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0283 : Tree := (.leaf [o19x6377,o19x6363,o19x6438])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0284 : Tree := (.leaf [o19x1868,o19x6377,o19x6363,o19x6438])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0285 : Tree := (.leaf [o19x6438])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0286 : Tree := (.leaf [o19x6377,o19x6363])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0287 : Tree := (.split
    [o19x6112,o19x6274,o19x1878,o19x2424,o19x6342] q19x9f5_part_0283 q19x9f5_part_0284
    q19x9f5_part_0285 q19x9f5_part_0286)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0288 : Tree := (.split [o19x1907, o19x1847, o19x1903,
    o19x6053, o19x6128, o19x6127, o19x2203, o19x6129,
   o19x6382, o19x2204, o19x1863, o19x6122, o19x2117, o19x6392, o19x1797, o19x6448, o19x2273,
   o19x6451, o19x1909, o19x1901] q19x9f5_part_0272 q19x9f5_part_0277 q19x9f5_part_0282
    q19x9f5_part_0287)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0289 : Tree := (.leaf [o19x6072])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0290 : Tree := (.leaf
    [o19x2203,o19x2204,o19x2163,o19x6459,o19x1909])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0291 : Tree := (.leaf [o19x2208,o19x2163,o19x6459])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0292 : Tree := (.leaf [o19x2203,o19x2163,o19x6459,o19x1909])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0293 : Tree := (.split [o19x2083, o19x6254, o19x2118,
   o19x6435] q19x9f5_part_0289 q19x9f5_part_0290 q19x9f5_part_0291 q19x9f5_part_0292)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0294 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0295 : Tree := (.leaf
    [o19x6053,o19x6127,o19x6129,o19x6395,o19x6167,o19x6438])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0296 : Tree := (.leaf [o19x2083,o19x2118,o19x2199])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0297 : Tree := (.leaf [o19x2083,o19x2199])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0298 : Tree := (.split [o19x6151, o19x6112, o19x6254,
    o19x2203, o19x2204, o19x6367, o19x2163, o19x6394,
   o19x6459, o19x6296, o19x6342, o19x6361, o19x6463, o19x1909] q19x9f5_part_0294 q19x9f5_part_0295
    q19x9f5_part_0296 q19x9f5_part_0297)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0299 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0300 : Tree := (.leaf [o19x2203,o19x2186])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0301 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0302 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0303 : Tree := (.split [o19x2083, o19x6254, o19x2208,
    o19x2163, o19x2118, o19x6459, o19x6463, o19x1909,
   o19x2199] q19x9f5_part_0299 q19x9f5_part_0300 q19x9f5_part_0301 q19x9f5_part_0302)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0304 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0305 : Tree := (.split [o19x1907, o19x6226, o19x2038,
    o19x6128, o19x6274, o19x6382, o19x6275, o19x2111,
   o19x2228, o19x6279, o19x2346, o19x2392, o19x6214, o19x6281, o19x2159, o19x6331, o19x2246,
   o19x2244, o19x2553, o19x2406, o19x6176, o19x1986, o19x2193, o19x6458, o19x6399, o19x2197,
   o19x6456, o19x2309, o19x2561, o19x6464, o19x2125] q19x9f5_part_0293 q19x9f5_part_0298
    q19x9f5_part_0303 q19x9f5_part_0304)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0306 : Tree := (.leaf [o19x6053, o19x2176, o19x6127,
    o19x6122, o19x1797, o19x2406, o19x1986,
   o19x2199, o19x2201, o19x6438])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0307 : Tree := (.leaf
    [o19x1847,o19x1903,o19x6053,o19x6127,o19x2424,o19x6122,o19x1797,o19x2201])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0308 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0309 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0310 : Tree := (.split [o19x2204, o19x1905, o19x2553,
    o19x6176,
   o19x2309] q19x9f5_part_0306 q19x9f5_part_0307 q19x9f5_part_0308 q19x9f5_part_0309)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0311 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0312 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0313 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0314 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0315 : Tree := (.split
    [o19x1847,o19x6127,o19x2424,o19x6106,o19x2204,o19x1915] q19x9f5_part_0311 q19x9f5_part_0312
    q19x9f5_part_0313 q19x9f5_part_0314)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0316 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0317 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0318 : Tree := (.split [o19x1907, o19x6112, o19x2038,
    o19x6274, o19x2203, o19x6126, o19x6129, o19x6382,
   o19x6275, o19x6367, o19x2228, o19x6133, o19x6290, o19x1863, o19x6279, o19x2116, o19x2117,
   o19x6392, o19x6214, o19x6393, o19x2261, o19x6281, o19x6394, o19x6296, o19x6342, o19x2273,
   o19x6395, o19x6386, o19x2244, o19x2193, o19x6458, o19x6399, o19x2197, o19x6456, o19x1909,
   o19x6465, o19x1901, o19x2561, o19x2125] q19x9f5_part_0310 q19x9f5_part_0315 q19x9f5_part_0316
    q19x9f5_part_0317)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0319 : Tree := (.split [o19x6168, o19x2477, o19x2267,
    o19x6285, o19x6139, o19x2258, o19x1918, o19x1826,
   o19x6360, o19x6113, o19x1888, o19x6276, o19x2275, o19x6357, o19x6385, o19x2454, o19x2184,
   o19x6454, o19x2470, o19x6439, o19x6460, o19x6090, o19x6166, o19x6396, o19x2192, o19x6284,
   o19x6461, o19x2532, o19x2549, o19x6380, o19x2268, o19x2413, o19x6286, o19x6443, o19x1908]
    q19x9f5_part_0267 q19x9f5_part_0288 q19x9f5_part_0305 q19x9f5_part_0318)
/-- Generated certificate helper. -/
noncomputable def q19x9f5_part_0320 : Tree := (.split [] q19x9f5_part_0084 q19x9f5_part_0169
    q19x9f5_part_0246 q19x9f5_part_0319)

/-- Generated certificate tree. -/
noncomputable def q19x9f5 : Tree := q19x9f5_part_0320
theorem okq19x9f5 : (covered 19 dirs19 (4, 1, 2) (0, 0, -1) (1, 1, 0) q19x9f5 |||
  (sunMask% [
      "3000000008z474/1404z18/8z285/8z39/8z283/6c8001043200241z31/1z34/40200000000048",
      "0080002600000018008z15/1bz22/f070022z17/7ez18/50010353088400000000010180018022",
      "z19/8z60/200000000021000001z47/4z39/200040000000008z231/8z37/12600000181000098",
      "000001620201z14/458085848000000020065a001051480000402400000000015002536a000000",
      "10000da8000006802004001z38/88000002z16/126200008010000988000006203001080100000",
      "0000440084008z10/40200001z548/4e1z11/3840000201z204/2z158/1z324/1z326/8z21/8z2",
      "82/2400000010400002z31/4z33/4z11/48z14/100000001z13/3z10/10800004z11/1z15/14z2",
      "5/2z13/10008000az12/4z13/4000"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
