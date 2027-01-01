/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x9 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x9f5` for the tripleq23x9face5 case. -/
noncomputable def q23x9f5_part_0000 : Tree := (.leaf [o23x2200,
    o23x2275, o23x2226])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0001 : Tree := (.leaf [o23x2229,o23x2200,o23x2275,o23x2226])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0003 : Tree := (.leaf [o23x2229,o23x2200,o23x2226])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0004 : Tree := (.split [o23x2280, o23x7242, o23x1970,
    o23x7277, o23x7235, o23x2016, o23x7185, o23x2136, o23x7227, o23x7362] q23x9f5_part_0000
    q23x9f5_part_0001 q23x9f5_part_0002 q23x9f5_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0005 : Tree := (.leaf [o23x2275, o23x7185])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0006 : Tree := (.leaf [o23x2275,o23x7185])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0007 : Tree := (.leaf [o23x7185])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0009 : Tree := (.split [o23x2280, o23x2229, o23x7242,
    o23x1970, o23x7218, o23x2200, o23x7277, o23x7235,
   o23x2016, o23x7227, o23x2226] q23x9f5_part_0005 q23x9f5_part_0006 q23x9f5_part_0007
    q23x9f5_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0010 : Tree := (.leaf [o23x2525, o23x7277, o23x7235,
    o23x7185, o23x2136, o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0011 : Tree := (.leaf
    [o23x2525,o23x2229,o23x7277,o23x7235,o23x7185,o23x2136])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0012 : Tree := (.leaf [o23x2525,o23x2136,o23x2752,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0013 : Tree := (.leaf [o23x2525,o23x2229,o23x7277,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0014 : Tree := (.split [o23x2280, o23x7242, o23x2445,
    o23x7227, o23x7549, o23x2728, o23x7362, o23x7554] q23x9f5_part_0010 q23x9f5_part_0011
    q23x9f5_part_0012 q23x9f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0015 : Tree := (.leaf [o23x2525, o23x7235,
   o23x2136, o23x2728])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0016 : Tree := (.leaf
    [o23x1970,o23x7218,o23x2200,o23x7235,o23x7227,o23x2226])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0017 : Tree := (.leaf [o23x2525,o23x2728,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0018 : Tree := (.leaf [o23x2525,o23x2728,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0019 : Tree := (.split [o23x2280, o23x2229, o23x7277,
    o23x2342, o23x2445, o23x7686] q23x9f5_part_0015 q23x9f5_part_0016 q23x9f5_part_0017
    q23x9f5_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0020 : Tree := (.split [o23x7387, o23x1966, o23x7175,
    o23x7304, o23x2258, o23x2318, o23x2242, o23x1928, o23x1974,
    o23x2010, o23x2130, o23x7278, o23x2133, o23x7370, o23x1979, o23x2244, o23x2889, o23x2293,
    o23x7566, o23x2263, o23x7371, o23x7263, o23x2152, o23x7244, o23x7324, o23x7684, o23x2046,
    o23x7382, o23x2089, o23x2307, o23x2251, o23x2296, o23x7552, o23x2271, o23x2299, o23x2257,
    o23x7487, o23x7685, o23x2224, o23x7348, o23x7349] q23x9f5_part_0004 q23x9f5_part_0009
    q23x9f5_part_0014 q23x9f5_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0021 : Tree := (.leaf [o23x2275, o23x2133, o23x1979])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0022 : Tree := (.leaf [o23x2275,o23x2133,o23x2325])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0023 : Tree := (.leaf [o23x2133,o23x1979,o23x2090])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0024 : Tree := (.leaf [o23x2090])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0025 : Tree := (.split [o23x7387, o23x1970, o23x1928,
    o23x7218, o23x2200, o23x7235, o23x2293,
   o23x7211, o23x7227, o23x2251] q23x9f5_part_0021 q23x9f5_part_0022 q23x9f5_part_0023
    q23x9f5_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0026 : Tree := (.leaf
    [o23x7215,o23x2006,o23x2571,o23x1970,o23x7258,o23x1928,o23x2086,o23x2251])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0027 : Tree := (.leaf [o23x2280, o23x1970, o23x7218,
    o23x2133, o23x1979, o23x7227])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0028 : Tree := (.leaf [o23x1970,o23x7227])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0029 : Tree := (.leaf [o23x2280,o23x2444,o23x2133,o23x1979])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0030 : Tree := (.leaf [o23x2280,o23x2444])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0031 : Tree := (.split [o23x7387, o23x1928, o23x2510,
    o23x2594, o23x2293, o23x2090, o23x2251, o23x2100] q23x9f5_part_0027 q23x9f5_part_0028
    q23x9f5_part_0029 q23x9f5_part_0030)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0032 : Tree := (.leaf
    [o23x7387,o23x7215,o23x2571,o23x2165,o23x7490])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0033 : Tree := (.split [o23x2201, o23x7304, o23x2258,
    o23x2076, o23x7350, o23x2229, o23x7217, o23x7323,
   o23x7226, o23x2242, o23x2080, o23x2128, o23x7277, o23x2010, o23x7291, o23x2130, o23x2342,
   o23x7278, o23x2244, o23x7263, o23x2152, o23x7244, o23x7324, o23x7188, o23x7684, o23x2046,
   o23x2948, o23x2307, o23x2683, o23x7687, o23x2893, o23x7343, o23x7287, o23x7327, o23x2191,
   o23x2223, o23x7273, o23x2004, o23x2299, o23x2257, o23x7685, o23x2224, o23x7349, o23x2226,
   o23x7686] q23x9f5_part_0025 q23x9f5_part_0026 q23x9f5_part_0031 q23x9f5_part_0032)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0034 : Tree := (.leaf [o23x1928, o23x2010, o23x2307,
   o23x2251, o23x7362, o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0035 : Tree := (.leaf
    [o23x2229,o23x1928,o23x2010,o23x2307,o23x2251,o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0036 : Tree := (.leaf [o23x2624,o23x2625,o23x7509,o23x7577])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0037 : Tree := (.leaf [o23x2625,o23x2229,o23x2010,o23x2307])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0038 : Tree := (.split [o23x2201, o23x7304, o23x2242,
    o23x7278, o23x2133, o23x1979, o23x2060,
   o23x2152, o23x7324, o23x7684, o23x2752, o23x7685] q23x9f5_part_0034 q23x9f5_part_0035
    q23x9f5_part_0036 q23x9f5_part_0037)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0039 : Tree := (.leaf [o23x1928, o23x7277, o23x2752])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0040 : Tree := (.leaf [o23x1928,o23x7277])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0041 : Tree := (.leaf [o23x2625])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0042 : Tree := (.leaf [o23x7282,o23x2752])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0043 : Tree := (.split [o23x2201, o23x7304, o23x2229,
    o23x2242, o23x2010, o23x7278, o23x2133, o23x1979,
   o23x2060, o23x2152, o23x7324, o23x7684, o23x2307, o23x2251, o23x2299, o23x7685] q23x9f5_part_0039
    q23x9f5_part_0040 q23x9f5_part_0041 q23x9f5_part_0042)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0044 : Tree := (.leaf [o23x2201, o23x7278, o23x2060,
    o23x2152, o23x2398])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0045 : Tree := (.leaf
    [o23x2201,o23x7278,o23x2060,o23x2152,o23x7324,o23x7610])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0046 : Tree := (.leaf [o23x2415,o23x2733,o23x2691,o23x2680])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0047 : Tree := (.leaf
    [o23x7175,o23x2415,o23x7278,o23x7282,o23x2152])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0048 : Tree := (.split [o23x2624, o23x2625, o23x7509,
    o23x2911, o23x2752, o23x7577, o23x7480, o23x7447] q23x9f5_part_0044 q23x9f5_part_0045
    q23x9f5_part_0046 q23x9f5_part_0047)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0049 : Tree := (.leaf [o23x2133, o23x2060])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0050 : Tree := (.leaf [o23x2060])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0051 : Tree := (.leaf [o23x2624])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0052 : Tree := (.leaf [o23x2624])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0053 : Tree := (.split [o23x2201, o23x2625, o23x2229,
    o23x7278, o23x1979, o23x7282, o23x2152, o23x7324,
   o23x7684, o23x2752, o23x7610, o23x2299] q23x9f5_part_0049 q23x9f5_part_0050 q23x9f5_part_0051
    q23x9f5_part_0052)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0054 : Tree := (.split [o23x7387, o23x7501, o23x2280,
    o23x2525, o23x2258, o23x7226, o23x1974, o23x7490,
   o23x7491, o23x2510, o23x7180, o23x7511, o23x2268, o23x7370, o23x2445, o23x7182, o23x2293,
   o23x7566, o23x2735, o23x7333, o23x7521, o23x7688, o23x2187, o23x7189, o23x7689, o23x2751,
   o23x7317, o23x2296, o23x2728, o23x7552, o23x2105, o23x2323, o23x7690, o23x7554, o23x2896,
   o23x7349] q23x9f5_part_0038 q23x9f5_part_0043 q23x9f5_part_0048 q23x9f5_part_0053)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0055 : Tree := (.leaf [o23x2525, o23x1928, o23x1979,
    o23x7515])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0056 : Tree := (.leaf
    [o23x7473,o23x7515,o23x2089,o23x7273,o23x2100])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0057 : Tree := (.leaf [o23x2525,o23x1979])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0058 : Tree := (.leaf [o23x7473,o23x7608,o23x7515])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0059 : Tree := (.split [o23x2280, o23x7277, o23x2445,
   o23x2231, o23x2244, o23x7371, o23x7244, o23x2307, o23x7552, o23x2224, o23x7686] q23x9f5_part_0055
    q23x9f5_part_0056 q23x9f5_part_0057 q23x9f5_part_0058)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0060 : Tree := (.leaf [o23x7215, o23x2571])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0061 : Tree := (.leaf [o23x7215,o23x2571])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0062 : Tree := (.leaf [o23x2571,o23x2280,o23x2130])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0063 : Tree := (.leaf [o23x2571,o23x2130])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0064 : Tree := (.split [o23x7473, o23x2205, o23x7277,
    o23x7608, o23x7291, o23x2231, o23x7188, o23x2307,
   o23x7685, o23x2224, o23x7686] q23x9f5_part_0060 q23x9f5_part_0061 q23x9f5_part_0062
    q23x9f5_part_0063)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0065 : Tree := (.leaf [o23x2752, o23x2832, o23x2224])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0066 : Tree := (.leaf
    [o23x2205,o23x7608,o23x2086,o23x2224,o23x7686])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0067 : Tree := (.leaf [o23x2752,o23x2832])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0068 : Tree := (.leaf
    [o23x2590,o23x2205,o23x7608,o23x7536,o23x2832])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0069 : Tree := (.split [o23x2525, o23x7180, o23x2445,
    o23x2231, o23x7561, o23x7182, o23x2705, o23x1986,
   o23x7317, o23x7552, o23x7447] q23x9f5_part_0065 q23x9f5_part_0066 q23x9f5_part_0067
    q23x9f5_part_0068)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0070 : Tree := (.leaf [o23x2307, o23x2726, o23x7685,
    o23x7417, o23x7686])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0071 : Tree := (.leaf
    [o23x2904,o23x2307,o23x2454,o23x2224,o23x7686])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0072 : Tree := (.leaf
    [o23x2590,o23x2904,o23x7536,o23x2832,o23x2454,o23x7447])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0073 : Tree := (.leaf
    [o23x2590,o23x2181,o23x7510,o23x2904,o23x2454,o23x2224,o23x7447])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0074 : Tree := (.split [o23x7473, o23x2205, o23x7608,
    o23x7291, o23x2445, o23x2086, o23x2231, o23x7561,
   o23x7552] q23x9f5_part_0070 q23x9f5_part_0071 q23x9f5_part_0072 q23x9f5_part_0073)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0075 : Tree := (.split [o23x7387, o23x2201, o23x7304,
    o23x2258, o23x2076, o23x2229, o23x7226, o23x2010,
   o23x7490, o23x2510, o23x2342, o23x7278, o23x2444, o23x2594, o23x2293, o23x7282, o23x7691,
   o23x2152, o23x7324, o23x2187, o23x7394, o23x7684, o23x2751, o23x2090, o23x2619, o23x2945,
   o23x2299, o23x2609, o23x7692, o23x2896, o23x7349] q23x9f5_part_0059 q23x9f5_part_0064
    q23x9f5_part_0069 q23x9f5_part_0074)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0076 : Tree := (.split [o23x1998, o23x7312, o23x2282,
    o23x7527, o23x7369, o23x7297, o23x7502,
    o23x2582, o23x7378, o23x2131, o23x7379, o23x7512, o23x2214, o23x7388, o23x2212, o23x7322,
    o23x7385, o23x2247, o23x7380, o23x7381, o23x7264, o23x2883, o23x7681, o23x2575, o23x7267,
    o23x2884, o23x2885, o23x7523, o23x2023, o23x7318, o23x7575, o23x7682, o23x2310, o23x7683,
    o23x2253, o23x2903, o23x7289, o23x7391, o23x1961, o23x7326, o23x2195, o23x2335]
    q23x9f5_part_0020 q23x9f5_part_0033 q23x9f5_part_0054 q23x9f5_part_0075)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0077 : Tree := (.leaf [o23x1998, o23x2141, o23x2258,
    o23x2077, o23x2128, o23x7289])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0078 : Tree := (.leaf [o23x2258])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0079 : Tree := (.leaf [o23x2796])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0081 : Tree := (.leaf [o23x2796])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0082 : Tree := (.split [o23x2141,o23x2077,o23x2163,o23x7287]
    q23x9f5_part_0078 q23x9f5_part_0079 q23x9f5_part_0080 q23x9f5_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0083 : Tree := (.leaf [o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0084 : Tree := (.leaf [o23x7311])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0085 : Tree := (.leaf [o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0086 : Tree := (.leaf [o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0087 : Tree := (.split
    [o23x2258,o23x7490,o23x7381,o23x7601,o23x7289] q23x9f5_part_0083 q23x9f5_part_0084
    q23x9f5_part_0085 q23x9f5_part_0086)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0092 : Tree := (.split
    [o23x2141,o23x7311,o23x2181,o23x2077,o23x2905] q23x9f5_part_0088 q23x9f5_part_0089
    q23x9f5_part_0090 q23x9f5_part_0091)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0093 : Tree := (.split [o23x7215, o23x7256, o23x2571,
    o23x2282, o23x7217,
   o23x2582, o23x7260, o23x2342, o23x7278, o23x2599, o23x7262, o23x7379, o23x2152, o23x7244,
   o23x7324, o23x7188, o23x7684, o23x2209, o23x2307, o23x7376, o23x2023, o23x7252, o23x1961,
   o23x2195, o23x7686] q23x9f5_part_0077 q23x9f5_part_0082 q23x9f5_part_0087 q23x9f5_part_0092)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0094 : Tree := (.leaf [o23x7210, o23x2209, o23x2796])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0095 : Tree := (.leaf [o23x7210,o23x2209,o23x2796])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0096 : Tree := (.leaf [o23x2796])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0097 : Tree := (.leaf [o23x2796])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0099 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0100 : Tree := (.split [o23x7244,o23x2209] q23x9f5_part_0096
    q23x9f5_part_0097 q23x9f5_part_0098 q23x9f5_part_0099)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0101 : Tree := (.leaf [o23x7210])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0102 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0103 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0104 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0105 : Tree := (.split [o23x2595,o23x2796] q23x9f5_part_0101
    q23x9f5_part_0102 q23x9f5_part_0103 q23x9f5_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0106 : Tree := (.split [o23x2141, o23x7215, o23x7256,
    o23x7311, o23x2181, o23x2205, o23x2148, o23x2077,
   o23x2282, o23x2080, o23x2342, o23x7279, o23x1975, o23x7262, o23x7316, o23x2905, o23x7301,
   o23x7346, o23x2225, o23x2112] q23x9f5_part_0094 q23x9f5_part_0095 q23x9f5_part_0100
    q23x9f5_part_0105)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0107 : Tree := (.leaf [o23x2258, o23x2307])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0108 : Tree := (.leaf [o23x7311])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0109 : Tree := (.leaf [o23x2258,o23x2307])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0110 : Tree := (.leaf [o23x7311])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0111 : Tree := (.split [o23x7387, o23x7215, o23x7256,
    o23x2571, o23x2282, o23x7527, o23x2582, o23x7278,
   o23x7188] q23x9f5_part_0107 q23x9f5_part_0108 q23x9f5_part_0109 q23x9f5_part_0110)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0112 : Tree := (.leaf [o23x7387, o23x2077, o23x2582])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0113 : Tree := (.leaf [o23x2077,o23x2195,o23x2112])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0114 : Tree := (.leaf [o23x7387,o23x2590])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0115 : Tree := (.leaf [o23x7387,o23x2590,o23x2077])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0116 : Tree := (.split [o23x2141, o23x7215, o23x7256,
    o23x7311, o23x2181, o23x7278, o23x7244, o23x7324,
   o23x2209, o23x7686] q23x9f5_part_0112 q23x9f5_part_0113 q23x9f5_part_0114 q23x9f5_part_0115)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0117 : Tree := (.leaf [o23x2258, o23x7686])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0118 : Tree := (.leaf [o23x7215,o23x2571,o23x7311])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0119 : Tree := (.leaf [o23x7561])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0120 : Tree := (.leaf [o23x2580])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0121 : Tree := (.split [o23x7387, o23x2590, o23x7481,
    o23x2181, o23x2282, o23x7527, o23x2572, o23x7278,
   o23x2454, o23x7416] q23x9f5_part_0117 q23x9f5_part_0118 q23x9f5_part_0119 q23x9f5_part_0120)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0122 : Tree := (.leaf [o23x2141, o23x7215])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0123 : Tree := (.leaf [o23x2141,o23x7215])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0124 : Tree := (.leaf [o23x7215])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0125 : Tree := (.leaf [o23x2141,o23x7215])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0126 : Tree := (.split [o23x7387, o23x7256, o23x2590,
    o23x2580, o23x2181, o23x7474, o23x2148, o23x7244,
   o23x2454, o23x2555, o23x2126] q23x9f5_part_0122 q23x9f5_part_0123 q23x9f5_part_0124
    q23x9f5_part_0125)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0127 : Tree := (.split [o23x7473, o23x2205, o23x2229,
    o23x2128, o23x7490, o23x2342, o23x2293, o23x2904,
   o23x2214, o23x7385, o23x7316, o23x7395, o23x7514, o23x7684, o23x7381, o23x7695, o23x2884,
   o23x2899, o23x2885, o23x2905, o23x7305, o23x7376, o23x2023, o23x7573, o23x2903, o23x7326]
    q23x9f5_part_0111 q23x9f5_part_0116 q23x9f5_part_0121 q23x9f5_part_0126)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0128 : Tree := (.leaf [o23x1975, o23x7244])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0129 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0130 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0131 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0132 : Tree := (.split [o23x7256, o23x2077, o23x2595,
    o23x7346] q23x9f5_part_0128 q23x9f5_part_0129 q23x9f5_part_0130 q23x9f5_part_0131)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0133 : Tree := (.leaf [o23x7256,o23x2240,o23x2077,o23x7335])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0134 : Tree := (.leaf [o23x7256,o23x2077])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0135 : Tree := (.leaf [o23x7256,o23x2077])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0136 : Tree := (.leaf [o23x7387,o23x7490,o23x2480,o23x7684])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0137 : Tree := (.leaf [o23x7387,o23x2077,o23x2480])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0138 : Tree := (.split
    [o23x2240,o23x7473,o23x2342,o23x7615,o23x2595,o23x7376] q23x9f5_part_0134 q23x9f5_part_0135
    q23x9f5_part_0136 q23x9f5_part_0137)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0139 : Tree := (.leaf [o23x7256])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0140 : Tree := (.leaf [o23x2242,o23x2342])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0141 : Tree := (.leaf [o23x2342,o23x2480])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0143 : Tree := (.split [o23x2240, o23x7473, o23x2077,
    o23x2080, o23x2081, o23x7335, o23x2595, o23x2814] q23x9f5_part_0139 q23x9f5_part_0140
    q23x9f5_part_0141 q23x9f5_part_0142)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0144 : Tree := (.split [o23x2141, o23x7215, o23x2590,
    o23x7311, o23x2181, o23x2205, o23x7474, o23x2148,
   o23x7279, o23x7316, o23x2118, o23x7265, o23x2905, o23x7305, o23x2555, o23x2225] q23x9f5_part_0132
    q23x9f5_part_0133 q23x9f5_part_0138 q23x9f5_part_0143)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0145 : Tree := (.split [o23x2201, o23x7489, o23x7499,
    o23x2199, o23x7304, o23x2076, o23x2211, o23x7323,
   o23x7226, o23x7258, o23x2183, o23x7314, o23x2821, o23x2162, o23x2216, o23x7502, o23x2947,
   o23x2165, o23x2010, o23x2304, o23x7291, o23x2276, o23x2115, o23x7261, o23x2086, o23x2231,
   o23x2594, o23x7282, o23x7512, o23x2212, o23x7322, o23x7263, o23x2168, o23x7693, o23x2187,
   o23x7515, o23x2948, o23x2090, o23x2778, o23x7374, o23x2189, o23x7318, o23x7319, o23x7327,
   o23x2191, o23x7293, o23x2945, o23x2253, o23x7694, o23x7579, o23x2210, o23x2299, o23x7392,
   o23x2224, o23x7363, o23x2226] q23x9f5_part_0093 q23x9f5_part_0106 q23x9f5_part_0127
    q23x9f5_part_0144)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0146 : Tree := (.leaf [o23x2733, o23x2691, o23x2105])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0147 : Tree := (.leaf [o23x7317])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0148 : Tree := (.leaf [o23x7242,o23x2574,o23x2733,o23x2691])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0149 : Tree := (.leaf [o23x7242,o23x2733,o23x2691])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0150 : Tree := (.split [o23x2318, o23x1974, o23x7180,
    o23x7182, o23x7566,
   o23x7681, o23x2903, o23x7577, o23x2195] q23x9f5_part_0146 q23x9f5_part_0147 q23x9f5_part_0148
    q23x9f5_part_0149)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0151 : Tree := (.leaf [o23x7175, o23x7317, o23x7577])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0152 : Tree := (.leaf [o23x7175,o23x7324,o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0153 : Tree := (.leaf [o23x2691,o23x2454,o23x7577])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0154 : Tree := (.leaf [o23x2590,o23x7510,o23x2574,o23x2454])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0155 : Tree := (.split [o23x2229, o23x7180, o23x7182,
    o23x2594, o23x7566, o23x2152, o23x2631, o23x2173,
   o23x2195] q23x9f5_part_0151 q23x9f5_part_0152 q23x9f5_part_0153 q23x9f5_part_0154)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0156 : Tree := (.leaf [o23x1974])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0157 : Tree := (.leaf [o23x1974,o23x2903])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0158 : Tree := (.leaf [o23x2410,o23x2463])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0159 : Tree := (.leaf [o23x2410,o23x2463])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0160 : Tree := (.split [o23x7242, o23x7180, o23x2574,
    o23x2733, o23x7493, o23x7182, o23x2691, o23x2454,
   o23x2321, o23x2195] q23x9f5_part_0156 q23x9f5_part_0157 q23x9f5_part_0158 q23x9f5_part_0159)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0161 : Tree := (.leaf [o23x1974, o23x7180, o23x7182,
    o23x2173, o23x2195])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0162 : Tree := (.leaf [o23x2590,o23x2229,o23x7182])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0163 : Tree := (.leaf [o23x7182,o23x2195,o23x2432])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0164 : Tree := (.leaf [o23x2590,o23x7182])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0165 : Tree := (.split [o23x2438, o23x2318, o23x7510,
    o23x2574, o23x2602, o23x2691, o23x2631, o23x2454,
   o23x7577] q23x9f5_part_0161 q23x9f5_part_0162 q23x9f5_part_0163 q23x9f5_part_0164)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0166 : Tree := (.split [o23x7387, o23x1998, o23x2624,
    o23x2625, o23x7501, o23x2525, o23x7508,
   o23x7350, o23x7226, o23x7509, o23x2556, o23x2415, o23x7502, o23x2417, o23x7550, o23x2131,
   o23x7455, o23x2445, o23x1981, o23x7282, o23x7388, o23x2212, o23x7333, o23x2737, o23x7322,
   o23x7380, o23x2680, o23x7430, o23x2751, o23x2752, o23x2296, o23x2728, o23x7690, o23x2176,
   o23x7554, o23x2609, o23x7349] q23x9f5_part_0150 q23x9f5_part_0155 q23x9f5_part_0160
    q23x9f5_part_0165)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0167 : Tree := (.leaf [o23x2010, o23x7182, o23x2735,
    o23x2728])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0168 : Tree := (.leaf [o23x2438,o23x7278,o23x2735])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0169 : Tree := (.leaf [o23x2624,o23x2625,o23x2438,o23x2728])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0170 : Tree := (.leaf [o23x2438,o23x7608,o23x7430,o23x7624])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0171 : Tree := (.split [o23x1998, o23x2829, o23x7508,
    o23x2229, o23x2282,
   o23x2415, o23x7502, o23x2342, o23x2594, o23x2152, o23x7324, o23x7394, o23x2680, o23x2751,
   o23x2752, o23x7267, o23x2926, o23x2885, o23x2253, o23x7610, o23x2299, o23x2609] q23x9f5_part_0167
    q23x9f5_part_0168 q23x9f5_part_0169 q23x9f5_part_0170)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0172 : Tree := (.leaf [o23x7304, o23x2258, o23x7278])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0173 : Tree := (.leaf [o23x7304,o23x2258,o23x7278])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0174 : Tree := (.leaf [o23x2415,o23x2926])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0175 : Tree := (.leaf [o23x7304,o23x7475])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0176 : Tree := (.split [o23x1998, o23x2201, o23x2076,
    o23x2205, o23x2229, o23x2148, o23x2282, o23x7323,
   o23x7502, o23x7510, o23x7608, o23x2010, o23x2342, o23x7261, o23x2086, o23x2594, o23x2904,
   o23x7301, o23x7610, o23x2299, o23x2458, o23x7624] q23x9f5_part_0172 q23x9f5_part_0173
    q23x9f5_part_0174 q23x9f5_part_0175)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0177 : Tree := (.leaf [o23x2624, o23x2625, o23x2229,
   o23x7608])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0178 : Tree := (.leaf
    [o23x2829,o23x2229,o23x7608,o23x2342,o23x7610,o23x2671])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0179 : Tree := (.leaf
    [o23x2624,o23x2625,o23x2526,o23x7608,o23x2671])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0180 : Tree := (.leaf
    [o23x2410,o23x2829,o23x2229,o23x7608,o23x2671])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0181 : Tree := (.split [o23x1998, o23x2438, o23x7508,
    o23x7350, o23x2282, o23x7509, o23x2163, o23x2574,
   o23x2131, o23x2445, o23x2735, o23x7534, o23x7380, o23x2680, o23x7430, o23x2751, o23x2752,
   o23x7267, o23x2926, o23x2323, o23x2279, o23x2609] q23x9f5_part_0177 q23x9f5_part_0178
    q23x9f5_part_0179 q23x9f5_part_0180)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0182 : Tree := (.leaf [o23x1998, o23x2282, o23x2342,
    o23x2904, o23x7394, o23x2680, o23x2751, o23x2926,
   o23x7610, o23x2609])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0183 : Tree := (.leaf [o23x2199, o23x7481, o23x7304,
    o23x2580, o23x7474, o23x2342, o23x7261, o23x2904,
   o23x7475, o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0184 : Tree := (.leaf [o23x2410, o23x7481, o23x7304,
    o23x2580, o23x2526, o23x2445, o23x7372, o23x2680,
   o23x7430, o23x2568, o23x2609])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0185 : Tree := (.leaf
    [o23x2410,o23x7304,o23x2580,o23x2526,o23x7261,o23x2904,o23x7475,o23x2568])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0186 : Tree := (.split [o23x2829, o23x2438, o23x2181,
    o23x2076, o23x2205, o23x2229, o23x2148, o23x2415,
   o23x7510, o23x7608, o23x2749, o23x7627, o23x2928, o23x2279, o23x2458, o23x2671, o23x7624]
    q23x9f5_part_0182 q23x9f5_part_0183 q23x9f5_part_0184 q23x9f5_part_0185)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0187 : Tree := (.split [o23x7387, o23x7501, o23x2590,
    o23x7473, o23x7226, o23x7368, o23x2462, o23x2057,
   o23x2447, o23x7282, o23x7512, o23x7513, o23x7388, o23x2705, o23x7333, o23x7322, o23x2691,
   o23x7395, o23x2631, o23x7381, o23x7264, o23x2883, o23x7536, o23x2166, o23x7703, o23x2454,
   o23x2945, o23x2903, o23x7302, o23x7389, o23x2925, o23x7704, o23x7705, o23x7690, o23x7326,
   o23x7554, o23x7347, o23x7692] q23x9f5_part_0171 q23x9f5_part_0176 q23x9f5_part_0181
    q23x9f5_part_0186)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0188 : Tree := (.leaf [o23x7180, o23x7182, o23x2195])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0189 : Tree := (.leaf [o23x7182,o23x2195])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0190 : Tree := (.leaf [o23x2195])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0192 : Tree := (.split [o23x7387, o23x1998, o23x1981,
    o23x2432] q23x9f5_part_0188 q23x9f5_part_0189 q23x9f5_part_0190 q23x9f5_part_0191)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0193 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0194 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0195 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0196 : Tree := (.leaf [o23x2526])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0197 : Tree := (.split
    [o23x7387,o23x2590,o23x2163,o23x1981,o23x2296,o23x2432] q23x9f5_part_0193 q23x9f5_part_0194
    q23x9f5_part_0195 q23x9f5_part_0196)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0198 : Tree := (.leaf [o23x7387,o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0199 : Tree := (.leaf [o23x1998,o23x2309])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0200 : Tree := (.leaf [o23x1998,o23x7492])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0201 : Tree := (.leaf [o23x2590,o23x2526,o23x2163,o23x7492])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0202 : Tree := (.split
    [o23x2556,o23x7464,o23x1981,o23x2448,o23x2644,o23x2296] q23x9f5_part_0198 q23x9f5_part_0199
    q23x9f5_part_0200 q23x9f5_part_0201)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0203 : Tree := (.leaf [o23x1981])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0204 : Tree := (.leaf [o23x7387,o23x1981])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0205 : Tree := (.leaf [o23x7492,o23x1981])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0206 : Tree := (.leaf [o23x7387,o23x7512])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0207 : Tree := (.split [o23x2922, o23x2590, o23x2526,
    o23x2163, o23x7464, o23x2628, o23x2296, o23x2432] q23x9f5_part_0203 q23x9f5_part_0204
    q23x9f5_part_0205 q23x9f5_part_0206)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0208 : Tree := (.split [o23x2410, o23x2624, o23x2625,
    o23x7501, o23x7481, o23x2525, o23x7508, o23x7350,
   o23x7242, o23x2318, o23x7509, o23x2415, o23x7502, o23x2417, o23x2574, o23x2749, o23x7483,
   o23x2613, o23x2480, o23x2601, o23x2131, o23x7455, o23x2463, o23x2445, o23x2602, o23x7513,
   o23x7372, o23x7706, o23x2631, o23x2680, o23x2752, o23x2568, o23x2189, o23x2153, o23x7523,
   o23x2523, o23x7293, o23x2454, o23x2728, o23x7443, o23x7326, o23x7554, o23x7519, o23x7347]
    q23x9f5_part_0192 q23x9f5_part_0197 q23x9f5_part_0202 q23x9f5_part_0207)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0209 : Tree := (.leaf [o23x2624, o23x2625])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0210 : Tree := (.leaf [o23x2829,o23x7692])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0211 : Tree := (.leaf [o23x2624,o23x2625])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0212 : Tree := (.leaf [o23x2624,o23x2625])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0213 : Tree := (.split [o23x7501, o23x7481, o23x7226,
    o23x2445,
   o23x7372, o23x7709, o23x2680, o23x7430, o23x2566, o23x2903, o23x7326, o23x7554, o23x2671]
    q23x9f5_part_0209 q23x9f5_part_0210 q23x9f5_part_0211 q23x9f5_part_0212)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0214 : Tree := (.leaf [o23x7430])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0215 : Tree := (.leaf [o23x2904,o23x2535])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0216 : Tree := (.leaf [o23x7481,o23x2535,o23x2680])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0217 : Tree := (.leaf [o23x2904,o23x2535])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0218 : Tree := (.split [o23x2829, o23x7501, o23x7304,
    o23x2580, o23x2181, o23x2148, o23x7226, o23x7608,
   o23x2462, o23x2563, o23x2903, o23x7704, o23x7705, o23x7554, o23x7347, o23x7692, o23x2671]
    q23x9f5_part_0214 q23x9f5_part_0215 q23x9f5_part_0216 q23x9f5_part_0217)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0219 : Tree := (.leaf
    [o23x2624,o23x2625,o23x7501,o23x7481,o23x7464,o23x2563,o23x7372,o23x2566])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0220 : Tree := (.leaf [o23x7481, o23x2680, o23x2874,
   o23x7554])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0221 : Tree := (.leaf
    [o23x2360,o23x2148,o23x2462,o23x7704,o23x7554])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0222 : Tree := (.leaf [o23x7481,o23x2280,o23x2680])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0223 : Tree := (.leaf [o23x7481,o23x2360,o23x2148])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0224 : Tree := (.split [o23x2201, o23x7304, o23x2580,
    o23x2181, o23x7482, o23x7464, o23x7608, o23x2445,
   o23x2563, o23x7430, o23x7705, o23x7347, o23x2671] q23x9f5_part_0220 q23x9f5_part_0221
    q23x9f5_part_0222 q23x9f5_part_0223)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0225 : Tree := (.split [o23x7387, o23x2410, o23x2590,
    o23x2525, o23x7508, o23x2526, o23x7509, o23x2415,
   o23x2163, o23x7510, o23x2574, o23x2749, o23x2601, o23x7455, o23x2463, o23x2447, o23x2602,
   o23x7282, o23x2735, o23x7512, o23x7513, o23x7475, o23x7707, o23x2928, o23x2631, o23x7534,
   o23x2568, o23x2604, o23x7536, o23x7517, o23x7703, o23x2486, o23x7708, o23x7479, o23x2606,
   o23x2454, o23x7690, o23x2609, o23x2458] q23x9f5_part_0213 q23x9f5_part_0218 q23x9f5_part_0219
    q23x9f5_part_0224)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0226 : Tree := (.split [o23x7489, o23x7499, o23x2211,
    o23x2909, o23x2581, o23x2069, o23x7378, o23x7490,
   o23x2510, o23x7315, o23x7511, o23x7696, o23x7247, o23x7561, o23x2293, o23x7379, o23x7691,
   o23x7551, o23x7514, o23x7697, o23x2750, o23x2911, o23x2912, o23x2913, o23x2187, o23x7684,
   o23x7516, o23x2832, o23x7325, o23x7698, o23x7576, o23x2917, o23x2918, o23x2626, o23x7699,
   o23x7700, o23x2619, o23x7572, o23x7384, o23x7701, o23x7552, o23x2210, o23x2896, o23x7702,
   o23x7447] q23x9f5_part_0166 q23x9f5_part_0187 q23x9f5_part_0208 q23x9f5_part_0225)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0227 : Tree := (.leaf [o23x1998, o23x2282, o23x7278,
    o23x7516, o23x2948, o23x7536])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0228 : Tree := (.leaf [o23x7481,o23x7278,o23x2276,o23x2948])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0229 : Tree := (.leaf [o23x7481,o23x7516,o23x7536,o23x2832])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0230 : Tree := (.leaf [o23x7516,o23x7536,o23x2832])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0231 : Tree := (.split [o23x2201, o23x2199, o23x2580,
    o23x7312, o23x2010,
   o23x2342, o23x2462, o23x7561, o23x7513, o23x7551, o23x2691, o23x2299, o23x7347] q23x9f5_part_0227
    q23x9f5_part_0228 q23x9f5_part_0229 q23x9f5_part_0230)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0232 : Tree := (.leaf [o23x2276, o23x2462, o23x7551,
    o23x7244, o23x2884])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0233 : Tree := (.leaf
    [o23x2141,o23x7482,o23x2480,o23x7615,o23x2832,o23x2595])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0234 : Tree := (.leaf
    [o23x2462,o23x2480,o23x7561,o23x7551,o23x2691,o23x7536])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0235 : Tree := (.leaf
    [o23x2141,o23x7482,o23x2480,o23x7615,o23x2832,o23x2595])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0236 : Tree := (.split [o23x2201, o23x2199, o23x2580,
    o23x7312, o23x2010, o23x2342, o23x7265, o23x2948,
   o23x2299, o23x2126] q23x9f5_part_0232 q23x9f5_part_0233 q23x9f5_part_0234 q23x9f5_part_0235)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0237 : Tree := (.leaf [o23x2010, o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0238 : Tree := (.leaf [o23x2010,o23x7494,o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0239 : Tree := (.leaf [o23x2410])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0240 : Tree := (.leaf [o23x2410,o23x7494])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0241 : Tree := (.split [o23x2201, o23x2580, o23x7312,
    o23x2462, o23x7561, o23x7513, o23x7551, o23x2691,
   o23x2928, o23x7516, o23x7536, o23x2832, o23x7713, o23x7701, o23x7554, o23x7347] q23x9f5_part_0237
    q23x9f5_part_0238 q23x9f5_part_0239 q23x9f5_part_0240)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0242 : Tree := (.leaf [o23x7312, o23x2462, o23x2691,
    o23x2840, o23x7554])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0243 : Tree := (.leaf
    [o23x2010,o23x7615,o23x2595,o23x2778,o23x2840])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0244 : Tree := (.leaf
    [o23x7312,o23x2462,o23x2691,o23x7516,o23x2840,o23x7554])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0245 : Tree := (.leaf [o23x2462,o23x2691,o23x7659,o23x2595])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0246 : Tree := (.split [o23x2201, o23x2199, o23x2580,
    o23x7482, o23x2480, o23x7494, o23x7561, o23x7645,
   o23x2832, o23x7601, o23x2819] q23x9f5_part_0242 q23x9f5_part_0243 q23x9f5_part_0244
    q23x9f5_part_0245)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0247 : Tree := (.split [o23x2076, o23x7474, o23x2229,
    o23x7226, o23x2170, o23x7490, o23x7483, o23x2057, o23x7261,
   o23x2086, o23x7282, o23x2277, o23x7322, o23x7263, o23x7514, o23x7684, o23x7381, o23x2090,
   o23x7703, o23x2945, o23x7384, o23x7302, o23x7704, o23x7345, o23x7657, o23x7276, o23x2458,
   o23x7692, o23x2740, o23x7712] q23x9f5_part_0231 q23x9f5_part_0236 q23x9f5_part_0241
    q23x9f5_part_0246)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0248 : Tree := (.leaf [o23x7215, o23x7490, o23x2342])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0249 : Tree := (.leaf [o23x7215,o23x2342,o23x7714])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0250 : Tree := (.leaf [o23x7490,o23x2342,o23x2740])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0251 : Tree := (.leaf [o23x7604,o23x7714])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0252 : Tree := (.split [o23x2211, o23x7226, o23x2187]
    q23x9f5_part_0248 q23x9f5_part_0249 q23x9f5_part_0250 q23x9f5_part_0251)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0253 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0254 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0255 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0257 : Tree := (.split
    [o23x7215,o23x2174,o23x2211,o23x7604,o23x7226] q23x9f5_part_0253 q23x9f5_part_0254
    q23x9f5_part_0255 q23x9f5_part_0256)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0258 : Tree := (.leaf [o23x7226,o23x7490,o23x2740])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0259 : Tree := (.leaf [o23x7604,o23x7226,o23x2187])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0260 : Tree := (.leaf [o23x7604,o23x7226,o23x7490])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0261 : Tree := (.leaf [o23x7604,o23x2187])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0262 : Tree := (.split [o23x7645,o23x2277,o23x7714,o23x2227]
    q23x9f5_part_0258 q23x9f5_part_0259 q23x9f5_part_0260 q23x9f5_part_0261)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0263 : Tree := (.leaf [o23x7226,o23x7414])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0264 : Tree := (.leaf [o23x7414,o23x2822])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0265 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0266 : Tree := (.leaf [o23x2822])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0267 : Tree := (.split [o23x2174,o23x7604,o23x7416]
    q23x9f5_part_0263 q23x9f5_part_0264 q23x9f5_part_0265 q23x9f5_part_0266)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0268 : Tree := (.split [o23x2201, o23x2141, o23x2199,
    o23x2580, o23x2076, o23x7474, o23x2229, o23x7482,
   o23x7291, o23x2480, o23x2115, o23x7261, o23x2086, o23x7322, o23x7263, o23x7381, o23x7615,
   o23x7265, o23x7383, o23x2832, o23x2090, o23x2595, o23x2224, o23x2819, o23x7332] q23x9f5_part_0252
    q23x9f5_part_0257 q23x9f5_part_0262 q23x9f5_part_0267)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0269 : Tree := (.leaf [o23x7226, o23x7554, o23x2609])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0270 : Tree := (.leaf
    [o23x2076,o23x7226,o23x7482,o23x7494,o23x7554])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0271 : Tree := (.leaf
    [o23x7508,o23x2360,o23x7517,o23x7554,o23x2609])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0272 : Tree := (.leaf [o23x2360,o23x7482,o23x7494])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0273 : Tree := (.split [o23x2410, o23x7312, o23x2462,
    o23x7684, o23x7516, o23x2568,
   o23x7704, o23x7345] q23x9f5_part_0269 q23x9f5_part_0270 q23x9f5_part_0271 q23x9f5_part_0272)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0274 : Tree := (.leaf [o23x2410,
   o23x2076, o23x2170, o23x2462, o23x7684, o23x7516, o23x2840])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0275 : Tree := (.leaf [o23x2076, o23x2462, o23x7354,
    o23x7382, o23x7383, o23x2090, o23x2595, o23x7601,
   o23x2840, o23x2740])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0276 : Tree := (.leaf
    [o23x2410,o23x2170,o23x2462,o23x7684,o23x7516,o23x7535])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0277 : Tree := (.leaf
    [o23x2410,o23x2076,o23x7604,o23x7516,o23x7383,o23x7716,o23x2840])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0278 : Tree := (.split [o23x7482, o23x2947, o23x2115,
    o23x7494, o23x7645, o23x7322, o23x7704] q23x9f5_part_0274 q23x9f5_part_0275 q23x9f5_part_0276
    q23x9f5_part_0277)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0279 : Tree := (.leaf [o23x7508, o23x7464, o23x2462,
    o23x2445, o23x7704])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0280 : Tree := (.leaf [o23x7704])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0281 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0282 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0283 : Tree := (.split [o23x2410, o23x2360, o23x2170,
    o23x7482, o23x7684, o23x7516, o23x7535, o23x7517,
   o23x7717] q23x9f5_part_0279 q23x9f5_part_0280 q23x9f5_part_0281 q23x9f5_part_0282)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0284 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0285 : Tree := (.split [o23x2201, o23x2580, o23x2526,
    o23x7490, o23x7483, o23x2480, o23x2463, o23x2086,
   o23x7561, o23x2563, o23x7282, o23x7386, o23x7513, o23x2277, o23x2691, o23x7514, o23x2535,
   o23x2382, o23x7536, o23x2832, o23x7703, o23x7713, o23x2945, o23x7715, o23x7302, o23x2458,
   o23x7692, o23x2819] q23x9f5_part_0273 q23x9f5_part_0278 q23x9f5_part_0283 q23x9f5_part_0284)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0286 : Tree := (.leaf [o23x7490,
   o23x7291])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0287 : Tree := (.leaf [o23x2141,o23x7291,o23x7615,o23x7332])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0288 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0289 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0290 : Tree := (.split [o23x2076, o23x7604, o23x2115,
    o23x7282, o23x7382, o23x7703,
   o23x2945, o23x7601, o23x7716, o23x7276, o23x2840, o23x7692, o23x7712] q23x9f5_part_0286
    q23x9f5_part_0287 q23x9f5_part_0288 q23x9f5_part_0289)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0291 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0292 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0293 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0294 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0295 : Tree := (.split [o23x2141, o23x2076, o23x7604,
    o23x7291, o23x2115, o23x7335, o23x2152, o23x7716] q23x9f5_part_0291 q23x9f5_part_0292
    q23x9f5_part_0293 q23x9f5_part_0294)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0296 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0297 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0298 : Tree := (.split [o23x2201, o23x2580, o23x7474,
    o23x2229, o23x7482, o23x2947, o23x7483, o23x2480,
   o23x2463, o23x2086, o23x7494, o23x7645, o23x2277, o23x7322, o23x7714, o23x2532, o23x2535,
   o23x2382, o23x7383, o23x2832, o23x2595, o23x7713, o23x2543, o23x7715, o23x7718, o23x7578,
   o23x2458, o23x2819] q23x9f5_part_0290 q23x9f5_part_0295 q23x9f5_part_0296 q23x9f5_part_0297)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0299 : Tree := (.split [o23x7387, o23x2829, o23x2590,
    o23x7473, o23x7304, o23x2181, o23x2205, o23x2148,
   o23x2441, o23x2582, o23x7608, o23x7378, o23x7231, o23x2293, o23x2447, o23x2904, o23x7512,
   o23x7475, o23x7643, o23x7385, o23x2168, o23x7395, o23x2564, o23x2936, o23x7699, o23x7683,
   o23x2454, o23x2903, o23x7301, o23x7710, o23x7690, o23x7711, o23x7518, o23x2210] q23x9f5_part_0247
    q23x9f5_part_0268 q23x9f5_part_0285 q23x9f5_part_0298)
/-- Generated certificate helper. -/
noncomputable def q23x9f5_part_0300 : Tree := (.split [] q23x9f5_part_0076 q23x9f5_part_0145
    q23x9f5_part_0226 q23x9f5_part_0299)

/-- Generated certificate tree. -/
noncomputable def q23x9f5 : Tree := q23x9f5_part_0300
theorem okq23x9f5 : (covered 23 dirs23 (4, 1, 2) (0, 0, -1) (1, 1, 0) q23x9f5 |||
  (sunMask% [
      "28z495/80000000004z17/101z13/4z52/1z33/808022020008000001004z24/8z60/8z32/2600",
      "008z27/3z10/4z122/c29a00000534149z12/9200340029z34/9000008520048z12/900020002z",
      "41/8d0024z10/5008000000001004002z27/4daz20/1040000348009z91/2z170/4z35/2000840",
      "02400b20000052z16/b00060042z31/2400000000050204z13/800002z31/4000400b2z27/6404",
      "01z12/110001100080000082240000000085001c98z11/810202z31/4000400b2z27/600400000",
      "008z12/40400000000014000001z11/2z12/8000001z763/8z581/4z56/10408800000811z20/8",
      "z11/4z793/8z113/4z379/280000000080000000008z35/6a00000000015000000001z63/17z15",
      "/e032z14/200012z24/40000000008z52/5z27/2z50/22z20/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
