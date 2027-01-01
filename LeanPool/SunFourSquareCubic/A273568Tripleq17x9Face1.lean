/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x9 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x9f1` for the tripleq17x9face1 case. -/
noncomputable def q17x9f1_part_0000 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0001 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0002 : Tree := (.leaf [o17x1961])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0003 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0004 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0005 : Tree := (.split [o17x5732,o17x5733] q17x9f1_part_0001
    q17x9f1_part_0002 q17x9f1_part_0003 q17x9f1_part_0004)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0006 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0007 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0008 : Tree := (.leaf [o17x2327])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0009 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0010 : Tree := (.split [o17x2179,o17x5734] q17x9f1_part_0006
    q17x9f1_part_0007 q17x9f1_part_0008 q17x9f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0011 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0012 : Tree := (.split [o17x1589, o17x1918, o17x1919,
    o17x1920, o17x5724, o17x5725, o17x2171, o17x5726, o17x5727, o17x2082, o17x5728, o17x5683,
    o17x2281, o17x2087, o17x1949, o17x2156, o17x5729, o17x5730] q17x9f1_part_0000 q17x9f1_part_0005
    q17x9f1_part_0010 q17x9f1_part_0011)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0013 : Tree := (.leaf [o17x5738, o17x5733])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0014 : Tree := (.leaf [o17x5738,o17x5739])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0015 : Tree := (.leaf [o17x5733,o17x2087])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0016 : Tree := (.leaf [o17x5738])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0017 : Tree := (.split [o17x1918, o17x1920, o17x2171,
    o17x5727, o17x2082, o17x5683, o17x5729, o17x5730] q17x9f1_part_0013 q17x9f1_part_0014
    q17x9f1_part_0015 q17x9f1_part_0016)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0018 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0019 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0020 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0021 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0022 : Tree := (.split [o17x5738,o17x5739,o17x5740,o17x2245]
    q17x9f1_part_0018 q17x9f1_part_0019 q17x9f1_part_0020 q17x9f1_part_0021)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0023 : Tree := (.leaf [o17x2171, o17x2087, o17x5729,
    o17x1964])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0024 : Tree := (.leaf [o17x5739,o17x5740])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0025 : Tree := (.leaf [o17x1841,o17x2171])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0026 : Tree := (.leaf [o17x5738])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0027 : Tree := (.split [o17x1918, o17x2001, o17x5741,
    o17x2082, o17x5683, o17x5733, o17x1931, o17x5742,
   o17x1983] q17x9f1_part_0023 q17x9f1_part_0024 q17x9f1_part_0025 q17x9f1_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0028 : Tree := (.leaf [o17x5738,o17x5739,o17x5743])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0029 : Tree := (.split [o17x1589, o17x5732, o17x1919,
    o17x1934, o17x5725, o17x1938, o17x2034, o17x5735,
   o17x5726, o17x2163, o17x1944, o17x1945, o17x2281, o17x5736, o17x1929, o17x5737, o17x1951]
    q17x9f1_part_0017 q17x9f1_part_0022 q17x9f1_part_0027 q17x9f1_part_0028)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0030 : Tree := (.leaf [o17x5515, o17x1984])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0031 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0032 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0033 : Tree := (.leaf [o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0034 : Tree := (.split [o17x1841, o17x5742, o17x5744]
    q17x9f1_part_0030 q17x9f1_part_0031 q17x9f1_part_0032 q17x9f1_part_0033)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0035 : Tree := (.leaf [o17x5744])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0037 : Tree := (.leaf [o17x5744])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0038 : Tree := (.leaf [o17x1964])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0039 : Tree := (.split [o17x1841,o17x5742,o17x5737]
    q17x9f1_part_0035 q17x9f1_part_0036 q17x9f1_part_0037 q17x9f1_part_0038)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0040 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0041 : Tree := (.leaf [o17x5737])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0042 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0043 : Tree := (.leaf [o17x5737])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0044 : Tree := (.split [o17x1841,o17x5742,o17x5744]
    q17x9f1_part_0040 q17x9f1_part_0041 q17x9f1_part_0042 q17x9f1_part_0043)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0045 : Tree := (.leaf [o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0046 : Tree := (.leaf [o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0047 : Tree := (.leaf [o17x1841,o17x5742])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0048 : Tree := (.leaf [o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0049 : Tree := (.split [o17x1964] q17x9f1_part_0045
    q17x9f1_part_0046 q17x9f1_part_0047 q17x9f1_part_0048)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0050 : Tree := (.split [o17x1589, o17x5732, o17x1918,
    o17x1919, o17x5724, o17x5725, o17x2171, o17x1812,
   o17x2001, o17x5735, o17x5726, o17x2163, o17x2082, o17x5683, o17x5734, o17x5733, o17x2281,
   o17x2087, o17x1931, o17x1961, o17x5729, o17x1983] q17x9f1_part_0034 q17x9f1_part_0039
    q17x9f1_part_0044 q17x9f1_part_0049)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0051 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0052 : Tree := (.split [o17x5703, o17x5704, o17x1882,
    o17x1883, o17x1884, o17x5705, o17x5706,
    o17x1889, o17x1892, o17x1896, o17x1897, o17x1898, o17x5707, o17x1900, o17x5708, o17x5709,
    o17x5710, o17x5711, o17x5712, o17x5713, o17x1903, o17x2095, o17x5714, o17x1905, o17x1906,
    o17x5715, o17x5716, o17x5717, o17x1908, o17x1910, o17x1911, o17x5718, o17x5719, o17x5720,
    o17x5721, o17x1914, o17x1915, o17x5722, o17x5723] q17x9f1_part_0012 q17x9f1_part_0029
    q17x9f1_part_0050 q17x9f1_part_0051)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0053 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0054 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0055 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0056 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0057 : Tree := (.leaf [o17x2281])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0058 : Tree := (.split [o17x5732,
   o17x5764, o17x5765, o17x5641, o17x2171, o17x2179] q17x9f1_part_0054 q17x9f1_part_0055
    q17x9f1_part_0056 q17x9f1_part_0057)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0059 : Tree := (.leaf [o17x2171,o17x5767])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0060 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0061 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0062 : Tree := (.leaf [o17x2281,o17x5767])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0063 : Tree := (.split
    [o17x5732,o17x5764,o17x5765,o17x1803,o17x2179,o17x5766] q17x9f1_part_0059 q17x9f1_part_0060
    q17x9f1_part_0061 q17x9f1_part_0062)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0064 : Tree := (.leaf [o17x5641])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0066 : Tree := (.leaf [o17x5641])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0067 : Tree := (.leaf [o17x5641])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0068 : Tree := (.split
    [o17x5764,o17x5745,o17x5545,o17x5768,o17x5621,o17x1803,o17x2179] q17x9f1_part_0064
    q17x9f1_part_0065 q17x9f1_part_0066 q17x9f1_part_0067)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0070 : Tree := (.leaf [o17x5766])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0071 : Tree := (.leaf [o17x5766])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0073 : Tree := (.split
    [o17x5732,o17x5765,o17x5641,o17x5725,o17x2171,o17x2179,o17x2281] q17x9f1_part_0069
    q17x9f1_part_0070 q17x9f1_part_0071 q17x9f1_part_0072)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0074 : Tree := (.split [o17x1589,
   o17x5758, o17x5759, o17x1883, o17x1922, o17x1841, o17x2068, o17x1889, o17x5642, o17x1812,
   o17x1895, o17x5735, o17x2104, o17x5707, o17x1778, o17x2163, o17x5637, o17x5716, o17x5760,
   o17x2180, o17x5733, o17x5761, o17x5762, o17x5763, o17x2087, o17x5729] q17x9f1_part_0058
    q17x9f1_part_0063 q17x9f1_part_0068 q17x9f1_part_0073)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0075 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0076 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0077 : Tree := (.leaf [o17x5745, o17x5739, o17x5783])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0078 : Tree := (.leaf [o17x1754,o17x5784])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0079 : Tree := (.leaf [o17x5745,o17x5784,o17x5783])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0080 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0081 : Tree := (.split [o17x2098, o17x2099, o17x5634,
    o17x5635, o17x5779, o17x5780, o17x5781, o17x5735,
   o17x1803, o17x2052, o17x5782, o17x1956, o17x5763] q17x9f1_part_0077 q17x9f1_part_0078
    q17x9f1_part_0079 q17x9f1_part_0080)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0082 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0083 : Tree := (.split [o17x5662, o17x2063, o17x1882,
    o17x5759, o17x2068, o17x5769, o17x1938, o17x5770,
   o17x5771, o17x5740, o17x5772, o17x2095, o17x5773, o17x2257, o17x5774, o17x5775, o17x2199,
   o17x5776, o17x5658, o17x5777, o17x2018, o17x1815, o17x2254, o17x5778] q17x9f1_part_0075
    q17x9f1_part_0076 q17x9f1_part_0081 q17x9f1_part_0082)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0086 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0087 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0088 : Tree := (.split [o17x1589, o17x5545, o17x1895,
    o17x5768, o17x5621, o17x2179] q17x9f1_part_0084 q17x9f1_part_0085 q17x9f1_part_0086
    q17x9f1_part_0087)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0089 : Tree := (.leaf [o17x5656])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0090 : Tree := (.leaf [o17x5662,o17x5784])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0091 : Tree := (.leaf [o17x5784,o17x5656])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0092 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0093 : Tree := (.split
    [o17x2063,o17x5635,o17x2049,o17x5545,o17x5782,o17x2095] q17x9f1_part_0089 q17x9f1_part_0090
    q17x9f1_part_0091 q17x9f1_part_0092)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0094 : Tree := (.leaf [o17x1589,
   o17x2179, o17x5632])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0095 : Tree := (.leaf [o17x5784,o17x2095])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0096 : Tree := (.leaf [o17x5784,o17x2179,o17x5632])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0097 : Tree := (.leaf [o17x2179,o17x2095])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0098 : Tree := (.split [o17x5656, o17x5635, o17x2049,
    o17x5545, o17x5768, o17x5782, o17x2088] q17x9f1_part_0094 q17x9f1_part_0095 q17x9f1_part_0096
    q17x9f1_part_0097)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0099 : Tree := (.leaf
    [o17x1589,o17x5545,o17x1895,o17x2179,o17x2088])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0100 : Tree := (.leaf
    [o17x2063,o17x1883,o17x5635,o17x2049,o17x5545,o17x1943])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0101 : Tree := (.leaf
    [o17x5656,o17x2049,o17x5545,o17x5782,o17x2088])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0102 : Tree := (.leaf [o17x5732,o17x5765])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0103 : Tree := (.split [o17x1897,o17x2095,o17x5610]
    q17x9f1_part_0099 q17x9f1_part_0100 q17x9f1_part_0101 q17x9f1_part_0102)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0104 : Tree := (.split [o17x2098, o17x2099, o17x5758,
    o17x5764, o17x5745, o17x5759, o17x5634, o17x1922,
   o17x1841, o17x2068, o17x1837, o17x5642, o17x5780, o17x5781, o17x5735, o17x1803, o17x2163,
   o17x5785, o17x2061, o17x2325, o17x5775, o17x5783, o17x5786, o17x5763, o17x5787, o17x5766]
    q17x9f1_part_0088 q17x9f1_part_0093 q17x9f1_part_0098 q17x9f1_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0105 : Tree := (.leaf [o17x1841, o17x2068, o17x2171,
    o17x5736, o17x1914, o17x1983])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0106 : Tree := (.leaf [o17x5739,o17x1841,o17x2068])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0107 : Tree := (.leaf
    [o17x1841,o17x2068,o17x5771,o17x5763,o17x1983])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0108 : Tree := (.leaf [o17x5739])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0109 : Tree := (.split [o17x1589, o17x5703, o17x1889,
    o17x2281] q17x9f1_part_0105 q17x9f1_part_0106 q17x9f1_part_0107 q17x9f1_part_0108)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0110 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0111 : Tree := (.leaf [o17x1589, o17x2281,
   o17x5763])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0112 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0113 : Tree := (.leaf [o17x1754,o17x2098,o17x5739])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0114 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0115 : Tree := (.split [o17x5764, o17x1883, o17x5705,
    o17x1841, o17x2068, o17x5769, o17x1812, o17x5771,
   o17x1895, o17x1778, o17x5773, o17x5774, o17x5658, o17x2018] q17x9f1_part_0111 q17x9f1_part_0112
    q17x9f1_part_0113 q17x9f1_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0116 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0117 : Tree := (.split [o17x5732, o17x1919, o17x5758,
    o17x5765, o17x1882, o17x2075, o17x1938, o17x5735,
   o17x1897, o17x1898, o17x5726, o17x5740, o17x2163, o17x5788, o17x5772, o17x2095, o17x1913,
   o17x5789, o17x5790, o17x1815] q17x9f1_part_0109 q17x9f1_part_0110 q17x9f1_part_0115
    q17x9f1_part_0116)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0118 : Tree := (.split [o17x1918, o17x5746, o17x5747,
    o17x5748, o17x1937, o17x2079, o17x1966, o17x5749,
   o17x2001, o17x1954, o17x1962, o17x5750, o17x1900, o17x5741, o17x2082, o17x5751, o17x2044,
   o17x5752, o17x5753, o17x5728, o17x2058, o17x5754, o17x5755, o17x2083, o17x5756, o17x1911,
   o17x5757, o17x1931, o17x5718, o17x5742, o17x2266, o17x5737, o17x1915] q17x9f1_part_0074
    q17x9f1_part_0083 q17x9f1_part_0104 q17x9f1_part_0117)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0119 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0120 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0121 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0122 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0123 : Tree := (.split [o17x5738, o17x5703, o17x1919,
    o17x2075, o17x5791, o17x2030, o17x5792, o17x5793,
   o17x2079, o17x1938, o17x2020, o17x1892, o17x5700, o17x5794, o17x2034, o17x2071, o17x5735,
   o17x1973, o17x2104, o17x5740, o17x2105, o17x5727, o17x5795, o17x5796, o17x5752, o17x5797,
   o17x5720, o17x5736, o17x1951] q17x9f1_part_0119 q17x9f1_part_0120 q17x9f1_part_0121
    q17x9f1_part_0122)
/-- Generated certificate helper. -/
noncomputable def q17x9f1_part_0124 : Tree := (.split [] q17x9f1_part_0052 q17x9f1_part_0053
    q17x9f1_part_0118 q17x9f1_part_0123)

/-- Generated certificate tree. -/
noncomputable def q17x9f1 : Tree := q17x9f1_part_0124
theorem okq17x9f1 : (covered 17 dirs17 (4, 1, 2) (-1, 0, 0) (0, 1, 1) q17x9f1 |||
  (sunMask% [
      "228z20/8z647/10088001z717/11z1102/1z259/2z352/2400000000488z18/2800004z12/8z45",
      "/8z114/440000000001z12/4z84/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
