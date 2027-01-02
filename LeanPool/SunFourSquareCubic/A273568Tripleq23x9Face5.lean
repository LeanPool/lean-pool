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
noncomputable def q23x9f5Part0000 : Tree := (.leaf [o23x2200,
    o23x2275, o23x2226])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0001 : Tree := (.leaf [o23x2229,o23x2200,o23x2275,o23x2226])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0003 : Tree := (.leaf [o23x2229,o23x2200,o23x2226])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0004 : Tree := (.split [o23x2280, o23x7242, o23x1970,
    o23x7277, o23x7235, o23x2016, o23x7185, o23x2136, o23x7227, o23x7362] q23x9f5Part0000
    q23x9f5Part0001 q23x9f5Part0002 q23x9f5Part0003)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0005 : Tree := (.leaf [o23x2275, o23x7185])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0006 : Tree := (.leaf [o23x2275,o23x7185])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0007 : Tree := (.leaf [o23x7185])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0009 : Tree := (.split [o23x2280, o23x2229, o23x7242,
    o23x1970, o23x7218, o23x2200, o23x7277, o23x7235,
   o23x2016, o23x7227, o23x2226] q23x9f5Part0005 q23x9f5Part0006 q23x9f5Part0007
    q23x9f5Part0008)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0010 : Tree := (.leaf [o23x2525, o23x7277, o23x7235,
    o23x7185, o23x2136, o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0011 : Tree := (.leaf
    [o23x2525,o23x2229,o23x7277,o23x7235,o23x7185,o23x2136])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0012 : Tree := (.leaf [o23x2525,o23x2136,o23x2752,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0013 : Tree := (.leaf [o23x2525,o23x2229,o23x7277,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0014 : Tree := (.split [o23x2280, o23x7242, o23x2445,
    o23x7227, o23x7549, o23x2728, o23x7362, o23x7554] q23x9f5Part0010 q23x9f5Part0011
    q23x9f5Part0012 q23x9f5Part0013)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0015 : Tree := (.leaf [o23x2525, o23x7235,
   o23x2136, o23x2728])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0016 : Tree := (.leaf
    [o23x1970,o23x7218,o23x2200,o23x7235,o23x7227,o23x2226])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0017 : Tree := (.leaf [o23x2525,o23x2728,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0018 : Tree := (.leaf [o23x2525,o23x2728,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0019 : Tree := (.split [o23x2280, o23x2229, o23x7277,
    o23x2342, o23x2445, o23x7686] q23x9f5Part0015 q23x9f5Part0016 q23x9f5Part0017
    q23x9f5Part0018)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0020 : Tree := (.split [o23x7387, o23x1966, o23x7175,
    o23x7304, o23x2258, o23x2318, o23x2242, o23x1928, o23x1974,
    o23x2010, o23x2130, o23x7278, o23x2133, o23x7370, o23x1979, o23x2244, o23x2889, o23x2293,
    o23x7566, o23x2263, o23x7371, o23x7263, o23x2152, o23x7244, o23x7324, o23x7684, o23x2046,
    o23x7382, o23x2089, o23x2307, o23x2251, o23x2296, o23x7552, o23x2271, o23x2299, o23x2257,
    o23x7487, o23x7685, o23x2224, o23x7348, o23x7349] q23x9f5Part0004 q23x9f5Part0009
    q23x9f5Part0014 q23x9f5Part0019)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0021 : Tree := (.leaf [o23x2275, o23x2133, o23x1979])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0022 : Tree := (.leaf [o23x2275,o23x2133,o23x2325])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0023 : Tree := (.leaf [o23x2133,o23x1979,o23x2090])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0024 : Tree := (.leaf [o23x2090])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0025 : Tree := (.split [o23x7387, o23x1970, o23x1928,
    o23x7218, o23x2200, o23x7235, o23x2293,
   o23x7211, o23x7227, o23x2251] q23x9f5Part0021 q23x9f5Part0022 q23x9f5Part0023
    q23x9f5Part0024)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0026 : Tree := (.leaf
    [o23x7215,o23x2006,o23x2571,o23x1970,o23x7258,o23x1928,o23x2086,o23x2251])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0027 : Tree := (.leaf [o23x2280, o23x1970, o23x7218,
    o23x2133, o23x1979, o23x7227])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0028 : Tree := (.leaf [o23x1970,o23x7227])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0029 : Tree := (.leaf [o23x2280,o23x2444,o23x2133,o23x1979])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0030 : Tree := (.leaf [o23x2280,o23x2444])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0031 : Tree := (.split [o23x7387, o23x1928, o23x2510,
    o23x2594, o23x2293, o23x2090, o23x2251, o23x2100] q23x9f5Part0027 q23x9f5Part0028
    q23x9f5Part0029 q23x9f5Part0030)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0032 : Tree := (.leaf
    [o23x7387,o23x7215,o23x2571,o23x2165,o23x7490])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0033 : Tree := (.split [o23x2201, o23x7304, o23x2258,
    o23x2076, o23x7350, o23x2229, o23x7217, o23x7323,
   o23x7226, o23x2242, o23x2080, o23x2128, o23x7277, o23x2010, o23x7291, o23x2130, o23x2342,
   o23x7278, o23x2244, o23x7263, o23x2152, o23x7244, o23x7324, o23x7188, o23x7684, o23x2046,
   o23x2948, o23x2307, o23x2683, o23x7687, o23x2893, o23x7343, o23x7287, o23x7327, o23x2191,
   o23x2223, o23x7273, o23x2004, o23x2299, o23x2257, o23x7685, o23x2224, o23x7349, o23x2226,
   o23x7686] q23x9f5Part0025 q23x9f5Part0026 q23x9f5Part0031 q23x9f5Part0032)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0034 : Tree := (.leaf [o23x1928, o23x2010, o23x2307,
   o23x2251, o23x7362, o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0035 : Tree := (.leaf
    [o23x2229,o23x1928,o23x2010,o23x2307,o23x2251,o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0036 : Tree := (.leaf [o23x2624,o23x2625,o23x7509,o23x7577])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0037 : Tree := (.leaf [o23x2625,o23x2229,o23x2010,o23x2307])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0038 : Tree := (.split [o23x2201, o23x7304, o23x2242,
    o23x7278, o23x2133, o23x1979, o23x2060,
   o23x2152, o23x7324, o23x7684, o23x2752, o23x7685] q23x9f5Part0034 q23x9f5Part0035
    q23x9f5Part0036 q23x9f5Part0037)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0039 : Tree := (.leaf [o23x1928, o23x7277, o23x2752])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0040 : Tree := (.leaf [o23x1928,o23x7277])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0041 : Tree := (.leaf [o23x2625])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0042 : Tree := (.leaf [o23x7282,o23x2752])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0043 : Tree := (.split [o23x2201, o23x7304, o23x2229,
    o23x2242, o23x2010, o23x7278, o23x2133, o23x1979,
   o23x2060, o23x2152, o23x7324, o23x7684, o23x2307, o23x2251, o23x2299, o23x7685] q23x9f5Part0039
    q23x9f5Part0040 q23x9f5Part0041 q23x9f5Part0042)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0044 : Tree := (.leaf [o23x2201, o23x7278, o23x2060,
    o23x2152, o23x2398])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0045 : Tree := (.leaf
    [o23x2201,o23x7278,o23x2060,o23x2152,o23x7324,o23x7610])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0046 : Tree := (.leaf [o23x2415,o23x2733,o23x2691,o23x2680])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0047 : Tree := (.leaf
    [o23x7175,o23x2415,o23x7278,o23x7282,o23x2152])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0048 : Tree := (.split [o23x2624, o23x2625, o23x7509,
    o23x2911, o23x2752, o23x7577, o23x7480, o23x7447] q23x9f5Part0044 q23x9f5Part0045
    q23x9f5Part0046 q23x9f5Part0047)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0049 : Tree := (.leaf [o23x2133, o23x2060])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0050 : Tree := (.leaf [o23x2060])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0051 : Tree := (.leaf [o23x2624])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0052 : Tree := (.leaf [o23x2624])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0053 : Tree := (.split [o23x2201, o23x2625, o23x2229,
    o23x7278, o23x1979, o23x7282, o23x2152, o23x7324,
   o23x7684, o23x2752, o23x7610, o23x2299] q23x9f5Part0049 q23x9f5Part0050 q23x9f5Part0051
    q23x9f5Part0052)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0054 : Tree := (.split [o23x7387, o23x7501, o23x2280,
    o23x2525, o23x2258, o23x7226, o23x1974, o23x7490,
   o23x7491, o23x2510, o23x7180, o23x7511, o23x2268, o23x7370, o23x2445, o23x7182, o23x2293,
   o23x7566, o23x2735, o23x7333, o23x7521, o23x7688, o23x2187, o23x7189, o23x7689, o23x2751,
   o23x7317, o23x2296, o23x2728, o23x7552, o23x2105, o23x2323, o23x7690, o23x7554, o23x2896,
   o23x7349] q23x9f5Part0038 q23x9f5Part0043 q23x9f5Part0048 q23x9f5Part0053)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0055 : Tree := (.leaf [o23x2525, o23x1928, o23x1979,
    o23x7515])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0056 : Tree := (.leaf
    [o23x7473,o23x7515,o23x2089,o23x7273,o23x2100])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0057 : Tree := (.leaf [o23x2525,o23x1979])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0058 : Tree := (.leaf [o23x7473,o23x7608,o23x7515])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0059 : Tree := (.split [o23x2280, o23x7277, o23x2445,
   o23x2231, o23x2244, o23x7371, o23x7244, o23x2307, o23x7552, o23x2224, o23x7686] q23x9f5Part0055
    q23x9f5Part0056 q23x9f5Part0057 q23x9f5Part0058)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0060 : Tree := (.leaf [o23x7215, o23x2571])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0061 : Tree := (.leaf [o23x7215,o23x2571])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0062 : Tree := (.leaf [o23x2571,o23x2280,o23x2130])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0063 : Tree := (.leaf [o23x2571,o23x2130])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0064 : Tree := (.split [o23x7473, o23x2205, o23x7277,
    o23x7608, o23x7291, o23x2231, o23x7188, o23x2307,
   o23x7685, o23x2224, o23x7686] q23x9f5Part0060 q23x9f5Part0061 q23x9f5Part0062
    q23x9f5Part0063)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0065 : Tree := (.leaf [o23x2752, o23x2832, o23x2224])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0066 : Tree := (.leaf
    [o23x2205,o23x7608,o23x2086,o23x2224,o23x7686])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0067 : Tree := (.leaf [o23x2752,o23x2832])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0068 : Tree := (.leaf
    [o23x2590,o23x2205,o23x7608,o23x7536,o23x2832])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0069 : Tree := (.split [o23x2525, o23x7180, o23x2445,
    o23x2231, o23x7561, o23x7182, o23x2705, o23x1986,
   o23x7317, o23x7552, o23x7447] q23x9f5Part0065 q23x9f5Part0066 q23x9f5Part0067
    q23x9f5Part0068)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0070 : Tree := (.leaf [o23x2307, o23x2726, o23x7685,
    o23x7417, o23x7686])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0071 : Tree := (.leaf
    [o23x2904,o23x2307,o23x2454,o23x2224,o23x7686])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0072 : Tree := (.leaf
    [o23x2590,o23x2904,o23x7536,o23x2832,o23x2454,o23x7447])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0073 : Tree := (.leaf
    [o23x2590,o23x2181,o23x7510,o23x2904,o23x2454,o23x2224,o23x7447])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0074 : Tree := (.split [o23x7473, o23x2205, o23x7608,
    o23x7291, o23x2445, o23x2086, o23x2231, o23x7561,
   o23x7552] q23x9f5Part0070 q23x9f5Part0071 q23x9f5Part0072 q23x9f5Part0073)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0075 : Tree := (.split [o23x7387, o23x2201, o23x7304,
    o23x2258, o23x2076, o23x2229, o23x7226, o23x2010,
   o23x7490, o23x2510, o23x2342, o23x7278, o23x2444, o23x2594, o23x2293, o23x7282, o23x7691,
   o23x2152, o23x7324, o23x2187, o23x7394, o23x7684, o23x2751, o23x2090, o23x2619, o23x2945,
   o23x2299, o23x2609, o23x7692, o23x2896, o23x7349] q23x9f5Part0059 q23x9f5Part0064
    q23x9f5Part0069 q23x9f5Part0074)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0076 : Tree := (.split [o23x1998, o23x7312, o23x2282,
    o23x7527, o23x7369, o23x7297, o23x7502,
    o23x2582, o23x7378, o23x2131, o23x7379, o23x7512, o23x2214, o23x7388, o23x2212, o23x7322,
    o23x7385, o23x2247, o23x7380, o23x7381, o23x7264, o23x2883, o23x7681, o23x2575, o23x7267,
    o23x2884, o23x2885, o23x7523, o23x2023, o23x7318, o23x7575, o23x7682, o23x2310, o23x7683,
    o23x2253, o23x2903, o23x7289, o23x7391, o23x1961, o23x7326, o23x2195, o23x2335]
    q23x9f5Part0020 q23x9f5Part0033 q23x9f5Part0054 q23x9f5Part0075)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0077 : Tree := (.leaf [o23x1998, o23x2141, o23x2258,
    o23x2077, o23x2128, o23x7289])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0078 : Tree := (.leaf [o23x2258])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0079 : Tree := (.leaf [o23x2796])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0081 : Tree := (.leaf [o23x2796])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0082 : Tree := (.split [o23x2141,o23x2077,o23x2163,o23x7287]
    q23x9f5Part0078 q23x9f5Part0079 q23x9f5Part0080 q23x9f5Part0081)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0083 : Tree := (.leaf [o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0084 : Tree := (.leaf [o23x7311])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0085 : Tree := (.leaf [o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0086 : Tree := (.leaf [o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0087 : Tree := (.split
    [o23x2258,o23x7490,o23x7381,o23x7601,o23x7289] q23x9f5Part0083 q23x9f5Part0084
    q23x9f5Part0085 q23x9f5Part0086)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0092 : Tree := (.split
    [o23x2141,o23x7311,o23x2181,o23x2077,o23x2905] q23x9f5Part0088 q23x9f5Part0089
    q23x9f5Part0090 q23x9f5Part0091)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0093 : Tree := (.split [o23x7215, o23x7256, o23x2571,
    o23x2282, o23x7217,
   o23x2582, o23x7260, o23x2342, o23x7278, o23x2599, o23x7262, o23x7379, o23x2152, o23x7244,
   o23x7324, o23x7188, o23x7684, o23x2209, o23x2307, o23x7376, o23x2023, o23x7252, o23x1961,
   o23x2195, o23x7686] q23x9f5Part0077 q23x9f5Part0082 q23x9f5Part0087 q23x9f5Part0092)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0094 : Tree := (.leaf [o23x7210, o23x2209, o23x2796])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0095 : Tree := (.leaf [o23x7210,o23x2209,o23x2796])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0096 : Tree := (.leaf [o23x2796])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0097 : Tree := (.leaf [o23x2796])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0099 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0100 : Tree := (.split [o23x7244,o23x2209] q23x9f5Part0096
    q23x9f5Part0097 q23x9f5Part0098 q23x9f5Part0099)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0101 : Tree := (.leaf [o23x7210])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0102 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0103 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0104 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0105 : Tree := (.split [o23x2595,o23x2796] q23x9f5Part0101
    q23x9f5Part0102 q23x9f5Part0103 q23x9f5Part0104)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0106 : Tree := (.split [o23x2141, o23x7215, o23x7256,
    o23x7311, o23x2181, o23x2205, o23x2148, o23x2077,
   o23x2282, o23x2080, o23x2342, o23x7279, o23x1975, o23x7262, o23x7316, o23x2905, o23x7301,
   o23x7346, o23x2225, o23x2112] q23x9f5Part0094 q23x9f5Part0095 q23x9f5Part0100
    q23x9f5Part0105)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0107 : Tree := (.leaf [o23x2258, o23x2307])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0108 : Tree := (.leaf [o23x7311])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0109 : Tree := (.leaf [o23x2258,o23x2307])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0110 : Tree := (.leaf [o23x7311])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0111 : Tree := (.split [o23x7387, o23x7215, o23x7256,
    o23x2571, o23x2282, o23x7527, o23x2582, o23x7278,
   o23x7188] q23x9f5Part0107 q23x9f5Part0108 q23x9f5Part0109 q23x9f5Part0110)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0112 : Tree := (.leaf [o23x7387, o23x2077, o23x2582])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0113 : Tree := (.leaf [o23x2077,o23x2195,o23x2112])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0114 : Tree := (.leaf [o23x7387,o23x2590])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0115 : Tree := (.leaf [o23x7387,o23x2590,o23x2077])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0116 : Tree := (.split [o23x2141, o23x7215, o23x7256,
    o23x7311, o23x2181, o23x7278, o23x7244, o23x7324,
   o23x2209, o23x7686] q23x9f5Part0112 q23x9f5Part0113 q23x9f5Part0114 q23x9f5Part0115)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0117 : Tree := (.leaf [o23x2258, o23x7686])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0118 : Tree := (.leaf [o23x7215,o23x2571,o23x7311])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0119 : Tree := (.leaf [o23x7561])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0120 : Tree := (.leaf [o23x2580])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0121 : Tree := (.split [o23x7387, o23x2590, o23x7481,
    o23x2181, o23x2282, o23x7527, o23x2572, o23x7278,
   o23x2454, o23x7416] q23x9f5Part0117 q23x9f5Part0118 q23x9f5Part0119 q23x9f5Part0120)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0122 : Tree := (.leaf [o23x2141, o23x7215])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0123 : Tree := (.leaf [o23x2141,o23x7215])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0124 : Tree := (.leaf [o23x7215])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0125 : Tree := (.leaf [o23x2141,o23x7215])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0126 : Tree := (.split [o23x7387, o23x7256, o23x2590,
    o23x2580, o23x2181, o23x7474, o23x2148, o23x7244,
   o23x2454, o23x2555, o23x2126] q23x9f5Part0122 q23x9f5Part0123 q23x9f5Part0124
    q23x9f5Part0125)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0127 : Tree := (.split [o23x7473, o23x2205, o23x2229,
    o23x2128, o23x7490, o23x2342, o23x2293, o23x2904,
   o23x2214, o23x7385, o23x7316, o23x7395, o23x7514, o23x7684, o23x7381, o23x7695, o23x2884,
   o23x2899, o23x2885, o23x2905, o23x7305, o23x7376, o23x2023, o23x7573, o23x2903, o23x7326]
    q23x9f5Part0111 q23x9f5Part0116 q23x9f5Part0121 q23x9f5Part0126)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0128 : Tree := (.leaf [o23x1975, o23x7244])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0129 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0130 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0131 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0132 : Tree := (.split [o23x7256, o23x2077, o23x2595,
    o23x7346] q23x9f5Part0128 q23x9f5Part0129 q23x9f5Part0130 q23x9f5Part0131)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0133 : Tree := (.leaf [o23x7256,o23x2240,o23x2077,o23x7335])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0134 : Tree := (.leaf [o23x7256,o23x2077])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0135 : Tree := (.leaf [o23x7256,o23x2077])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0136 : Tree := (.leaf [o23x7387,o23x7490,o23x2480,o23x7684])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0137 : Tree := (.leaf [o23x7387,o23x2077,o23x2480])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0138 : Tree := (.split
    [o23x2240,o23x7473,o23x2342,o23x7615,o23x2595,o23x7376] q23x9f5Part0134 q23x9f5Part0135
    q23x9f5Part0136 q23x9f5Part0137)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0139 : Tree := (.leaf [o23x7256])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0140 : Tree := (.leaf [o23x2242,o23x2342])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0141 : Tree := (.leaf [o23x2342,o23x2480])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0143 : Tree := (.split [o23x2240, o23x7473, o23x2077,
    o23x2080, o23x2081, o23x7335, o23x2595, o23x2814] q23x9f5Part0139 q23x9f5Part0140
    q23x9f5Part0141 q23x9f5Part0142)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0144 : Tree := (.split [o23x2141, o23x7215, o23x2590,
    o23x7311, o23x2181, o23x2205, o23x7474, o23x2148,
   o23x7279, o23x7316, o23x2118, o23x7265, o23x2905, o23x7305, o23x2555, o23x2225] q23x9f5Part0132
    q23x9f5Part0133 q23x9f5Part0138 q23x9f5Part0143)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0145 : Tree := (.split [o23x2201, o23x7489, o23x7499,
    o23x2199, o23x7304, o23x2076, o23x2211, o23x7323,
   o23x7226, o23x7258, o23x2183, o23x7314, o23x2821, o23x2162, o23x2216, o23x7502, o23x2947,
   o23x2165, o23x2010, o23x2304, o23x7291, o23x2276, o23x2115, o23x7261, o23x2086, o23x2231,
   o23x2594, o23x7282, o23x7512, o23x2212, o23x7322, o23x7263, o23x2168, o23x7693, o23x2187,
   o23x7515, o23x2948, o23x2090, o23x2778, o23x7374, o23x2189, o23x7318, o23x7319, o23x7327,
   o23x2191, o23x7293, o23x2945, o23x2253, o23x7694, o23x7579, o23x2210, o23x2299, o23x7392,
   o23x2224, o23x7363, o23x2226] q23x9f5Part0093 q23x9f5Part0106 q23x9f5Part0127
    q23x9f5Part0144)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0146 : Tree := (.leaf [o23x2733, o23x2691, o23x2105])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0147 : Tree := (.leaf [o23x7317])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0148 : Tree := (.leaf [o23x7242,o23x2574,o23x2733,o23x2691])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0149 : Tree := (.leaf [o23x7242,o23x2733,o23x2691])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0150 : Tree := (.split [o23x2318, o23x1974, o23x7180,
    o23x7182, o23x7566,
   o23x7681, o23x2903, o23x7577, o23x2195] q23x9f5Part0146 q23x9f5Part0147 q23x9f5Part0148
    q23x9f5Part0149)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0151 : Tree := (.leaf [o23x7175, o23x7317, o23x7577])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0152 : Tree := (.leaf [o23x7175,o23x7324,o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0153 : Tree := (.leaf [o23x2691,o23x2454,o23x7577])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0154 : Tree := (.leaf [o23x2590,o23x7510,o23x2574,o23x2454])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0155 : Tree := (.split [o23x2229, o23x7180, o23x7182,
    o23x2594, o23x7566, o23x2152, o23x2631, o23x2173,
   o23x2195] q23x9f5Part0151 q23x9f5Part0152 q23x9f5Part0153 q23x9f5Part0154)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0156 : Tree := (.leaf [o23x1974])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0157 : Tree := (.leaf [o23x1974,o23x2903])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0158 : Tree := (.leaf [o23x2410,o23x2463])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0159 : Tree := (.leaf [o23x2410,o23x2463])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0160 : Tree := (.split [o23x7242, o23x7180, o23x2574,
    o23x2733, o23x7493, o23x7182, o23x2691, o23x2454,
   o23x2321, o23x2195] q23x9f5Part0156 q23x9f5Part0157 q23x9f5Part0158 q23x9f5Part0159)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0161 : Tree := (.leaf [o23x1974, o23x7180, o23x7182,
    o23x2173, o23x2195])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0162 : Tree := (.leaf [o23x2590,o23x2229,o23x7182])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0163 : Tree := (.leaf [o23x7182,o23x2195,o23x2432])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0164 : Tree := (.leaf [o23x2590,o23x7182])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0165 : Tree := (.split [o23x2438, o23x2318, o23x7510,
    o23x2574, o23x2602, o23x2691, o23x2631, o23x2454,
   o23x7577] q23x9f5Part0161 q23x9f5Part0162 q23x9f5Part0163 q23x9f5Part0164)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0166 : Tree := (.split [o23x7387, o23x1998, o23x2624,
    o23x2625, o23x7501, o23x2525, o23x7508,
   o23x7350, o23x7226, o23x7509, o23x2556, o23x2415, o23x7502, o23x2417, o23x7550, o23x2131,
   o23x7455, o23x2445, o23x1981, o23x7282, o23x7388, o23x2212, o23x7333, o23x2737, o23x7322,
   o23x7380, o23x2680, o23x7430, o23x2751, o23x2752, o23x2296, o23x2728, o23x7690, o23x2176,
   o23x7554, o23x2609, o23x7349] q23x9f5Part0150 q23x9f5Part0155 q23x9f5Part0160
    q23x9f5Part0165)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0167 : Tree := (.leaf [o23x2010, o23x7182, o23x2735,
    o23x2728])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0168 : Tree := (.leaf [o23x2438,o23x7278,o23x2735])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0169 : Tree := (.leaf [o23x2624,o23x2625,o23x2438,o23x2728])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0170 : Tree := (.leaf [o23x2438,o23x7608,o23x7430,o23x7624])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0171 : Tree := (.split [o23x1998, o23x2829, o23x7508,
    o23x2229, o23x2282,
   o23x2415, o23x7502, o23x2342, o23x2594, o23x2152, o23x7324, o23x7394, o23x2680, o23x2751,
   o23x2752, o23x7267, o23x2926, o23x2885, o23x2253, o23x7610, o23x2299, o23x2609] q23x9f5Part0167
    q23x9f5Part0168 q23x9f5Part0169 q23x9f5Part0170)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0172 : Tree := (.leaf [o23x7304, o23x2258, o23x7278])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0173 : Tree := (.leaf [o23x7304,o23x2258,o23x7278])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0174 : Tree := (.leaf [o23x2415,o23x2926])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0175 : Tree := (.leaf [o23x7304,o23x7475])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0176 : Tree := (.split [o23x1998, o23x2201, o23x2076,
    o23x2205, o23x2229, o23x2148, o23x2282, o23x7323,
   o23x7502, o23x7510, o23x7608, o23x2010, o23x2342, o23x7261, o23x2086, o23x2594, o23x2904,
   o23x7301, o23x7610, o23x2299, o23x2458, o23x7624] q23x9f5Part0172 q23x9f5Part0173
    q23x9f5Part0174 q23x9f5Part0175)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0177 : Tree := (.leaf [o23x2624, o23x2625, o23x2229,
   o23x7608])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0178 : Tree := (.leaf
    [o23x2829,o23x2229,o23x7608,o23x2342,o23x7610,o23x2671])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0179 : Tree := (.leaf
    [o23x2624,o23x2625,o23x2526,o23x7608,o23x2671])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0180 : Tree := (.leaf
    [o23x2410,o23x2829,o23x2229,o23x7608,o23x2671])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0181 : Tree := (.split [o23x1998, o23x2438, o23x7508,
    o23x7350, o23x2282, o23x7509, o23x2163, o23x2574,
   o23x2131, o23x2445, o23x2735, o23x7534, o23x7380, o23x2680, o23x7430, o23x2751, o23x2752,
   o23x7267, o23x2926, o23x2323, o23x2279, o23x2609] q23x9f5Part0177 q23x9f5Part0178
    q23x9f5Part0179 q23x9f5Part0180)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0182 : Tree := (.leaf [o23x1998, o23x2282, o23x2342,
    o23x2904, o23x7394, o23x2680, o23x2751, o23x2926,
   o23x7610, o23x2609])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0183 : Tree := (.leaf [o23x2199, o23x7481, o23x7304,
    o23x2580, o23x7474, o23x2342, o23x7261, o23x2904,
   o23x7475, o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0184 : Tree := (.leaf [o23x2410, o23x7481, o23x7304,
    o23x2580, o23x2526, o23x2445, o23x7372, o23x2680,
   o23x7430, o23x2568, o23x2609])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0185 : Tree := (.leaf
    [o23x2410,o23x7304,o23x2580,o23x2526,o23x7261,o23x2904,o23x7475,o23x2568])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0186 : Tree := (.split [o23x2829, o23x2438, o23x2181,
    o23x2076, o23x2205, o23x2229, o23x2148, o23x2415,
   o23x7510, o23x7608, o23x2749, o23x7627, o23x2928, o23x2279, o23x2458, o23x2671, o23x7624]
    q23x9f5Part0182 q23x9f5Part0183 q23x9f5Part0184 q23x9f5Part0185)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0187 : Tree := (.split [o23x7387, o23x7501, o23x2590,
    o23x7473, o23x7226, o23x7368, o23x2462, o23x2057,
   o23x2447, o23x7282, o23x7512, o23x7513, o23x7388, o23x2705, o23x7333, o23x7322, o23x2691,
   o23x7395, o23x2631, o23x7381, o23x7264, o23x2883, o23x7536, o23x2166, o23x7703, o23x2454,
   o23x2945, o23x2903, o23x7302, o23x7389, o23x2925, o23x7704, o23x7705, o23x7690, o23x7326,
   o23x7554, o23x7347, o23x7692] q23x9f5Part0171 q23x9f5Part0176 q23x9f5Part0181
    q23x9f5Part0186)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0188 : Tree := (.leaf [o23x7180, o23x7182, o23x2195])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0189 : Tree := (.leaf [o23x7182,o23x2195])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0190 : Tree := (.leaf [o23x2195])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0192 : Tree := (.split [o23x7387, o23x1998, o23x1981,
    o23x2432] q23x9f5Part0188 q23x9f5Part0189 q23x9f5Part0190 q23x9f5Part0191)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0193 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0194 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0195 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0196 : Tree := (.leaf [o23x2526])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0197 : Tree := (.split
    [o23x7387,o23x2590,o23x2163,o23x1981,o23x2296,o23x2432] q23x9f5Part0193 q23x9f5Part0194
    q23x9f5Part0195 q23x9f5Part0196)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0198 : Tree := (.leaf [o23x7387,o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0199 : Tree := (.leaf [o23x1998,o23x2309])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0200 : Tree := (.leaf [o23x1998,o23x7492])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0201 : Tree := (.leaf [o23x2590,o23x2526,o23x2163,o23x7492])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0202 : Tree := (.split
    [o23x2556,o23x7464,o23x1981,o23x2448,o23x2644,o23x2296] q23x9f5Part0198 q23x9f5Part0199
    q23x9f5Part0200 q23x9f5Part0201)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0203 : Tree := (.leaf [o23x1981])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0204 : Tree := (.leaf [o23x7387,o23x1981])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0205 : Tree := (.leaf [o23x7492,o23x1981])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0206 : Tree := (.leaf [o23x7387,o23x7512])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0207 : Tree := (.split [o23x2922, o23x2590, o23x2526,
    o23x2163, o23x7464, o23x2628, o23x2296, o23x2432] q23x9f5Part0203 q23x9f5Part0204
    q23x9f5Part0205 q23x9f5Part0206)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0208 : Tree := (.split [o23x2410, o23x2624, o23x2625,
    o23x7501, o23x7481, o23x2525, o23x7508, o23x7350,
   o23x7242, o23x2318, o23x7509, o23x2415, o23x7502, o23x2417, o23x2574, o23x2749, o23x7483,
   o23x2613, o23x2480, o23x2601, o23x2131, o23x7455, o23x2463, o23x2445, o23x2602, o23x7513,
   o23x7372, o23x7706, o23x2631, o23x2680, o23x2752, o23x2568, o23x2189, o23x2153, o23x7523,
   o23x2523, o23x7293, o23x2454, o23x2728, o23x7443, o23x7326, o23x7554, o23x7519, o23x7347]
    q23x9f5Part0192 q23x9f5Part0197 q23x9f5Part0202 q23x9f5Part0207)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0209 : Tree := (.leaf [o23x2624, o23x2625])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0210 : Tree := (.leaf [o23x2829,o23x7692])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0211 : Tree := (.leaf [o23x2624,o23x2625])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0212 : Tree := (.leaf [o23x2624,o23x2625])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0213 : Tree := (.split [o23x7501, o23x7481, o23x7226,
    o23x2445,
   o23x7372, o23x7709, o23x2680, o23x7430, o23x2566, o23x2903, o23x7326, o23x7554, o23x2671]
    q23x9f5Part0209 q23x9f5Part0210 q23x9f5Part0211 q23x9f5Part0212)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0214 : Tree := (.leaf [o23x7430])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0215 : Tree := (.leaf [o23x2904,o23x2535])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0216 : Tree := (.leaf [o23x7481,o23x2535,o23x2680])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0217 : Tree := (.leaf [o23x2904,o23x2535])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0218 : Tree := (.split [o23x2829, o23x7501, o23x7304,
    o23x2580, o23x2181, o23x2148, o23x7226, o23x7608,
   o23x2462, o23x2563, o23x2903, o23x7704, o23x7705, o23x7554, o23x7347, o23x7692, o23x2671]
    q23x9f5Part0214 q23x9f5Part0215 q23x9f5Part0216 q23x9f5Part0217)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0219 : Tree := (.leaf
    [o23x2624,o23x2625,o23x7501,o23x7481,o23x7464,o23x2563,o23x7372,o23x2566])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0220 : Tree := (.leaf [o23x7481, o23x2680, o23x2874,
   o23x7554])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0221 : Tree := (.leaf
    [o23x2360,o23x2148,o23x2462,o23x7704,o23x7554])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0222 : Tree := (.leaf [o23x7481,o23x2280,o23x2680])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0223 : Tree := (.leaf [o23x7481,o23x2360,o23x2148])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0224 : Tree := (.split [o23x2201, o23x7304, o23x2580,
    o23x2181, o23x7482, o23x7464, o23x7608, o23x2445,
   o23x2563, o23x7430, o23x7705, o23x7347, o23x2671] q23x9f5Part0220 q23x9f5Part0221
    q23x9f5Part0222 q23x9f5Part0223)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0225 : Tree := (.split [o23x7387, o23x2410, o23x2590,
    o23x2525, o23x7508, o23x2526, o23x7509, o23x2415,
   o23x2163, o23x7510, o23x2574, o23x2749, o23x2601, o23x7455, o23x2463, o23x2447, o23x2602,
   o23x7282, o23x2735, o23x7512, o23x7513, o23x7475, o23x7707, o23x2928, o23x2631, o23x7534,
   o23x2568, o23x2604, o23x7536, o23x7517, o23x7703, o23x2486, o23x7708, o23x7479, o23x2606,
   o23x2454, o23x7690, o23x2609, o23x2458] q23x9f5Part0213 q23x9f5Part0218 q23x9f5Part0219
    q23x9f5Part0224)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0226 : Tree := (.split [o23x7489, o23x7499, o23x2211,
    o23x2909, o23x2581, o23x2069, o23x7378, o23x7490,
   o23x2510, o23x7315, o23x7511, o23x7696, o23x7247, o23x7561, o23x2293, o23x7379, o23x7691,
   o23x7551, o23x7514, o23x7697, o23x2750, o23x2911, o23x2912, o23x2913, o23x2187, o23x7684,
   o23x7516, o23x2832, o23x7325, o23x7698, o23x7576, o23x2917, o23x2918, o23x2626, o23x7699,
   o23x7700, o23x2619, o23x7572, o23x7384, o23x7701, o23x7552, o23x2210, o23x2896, o23x7702,
   o23x7447] q23x9f5Part0166 q23x9f5Part0187 q23x9f5Part0208 q23x9f5Part0225)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0227 : Tree := (.leaf [o23x1998, o23x2282, o23x7278,
    o23x7516, o23x2948, o23x7536])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0228 : Tree := (.leaf [o23x7481,o23x7278,o23x2276,o23x2948])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0229 : Tree := (.leaf [o23x7481,o23x7516,o23x7536,o23x2832])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0230 : Tree := (.leaf [o23x7516,o23x7536,o23x2832])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0231 : Tree := (.split [o23x2201, o23x2199, o23x2580,
    o23x7312, o23x2010,
   o23x2342, o23x2462, o23x7561, o23x7513, o23x7551, o23x2691, o23x2299, o23x7347] q23x9f5Part0227
    q23x9f5Part0228 q23x9f5Part0229 q23x9f5Part0230)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0232 : Tree := (.leaf [o23x2276, o23x2462, o23x7551,
    o23x7244, o23x2884])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0233 : Tree := (.leaf
    [o23x2141,o23x7482,o23x2480,o23x7615,o23x2832,o23x2595])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0234 : Tree := (.leaf
    [o23x2462,o23x2480,o23x7561,o23x7551,o23x2691,o23x7536])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0235 : Tree := (.leaf
    [o23x2141,o23x7482,o23x2480,o23x7615,o23x2832,o23x2595])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0236 : Tree := (.split [o23x2201, o23x2199, o23x2580,
    o23x7312, o23x2010, o23x2342, o23x7265, o23x2948,
   o23x2299, o23x2126] q23x9f5Part0232 q23x9f5Part0233 q23x9f5Part0234 q23x9f5Part0235)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0237 : Tree := (.leaf [o23x2010, o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0238 : Tree := (.leaf [o23x2010,o23x7494,o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0239 : Tree := (.leaf [o23x2410])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0240 : Tree := (.leaf [o23x2410,o23x7494])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0241 : Tree := (.split [o23x2201, o23x2580, o23x7312,
    o23x2462, o23x7561, o23x7513, o23x7551, o23x2691,
   o23x2928, o23x7516, o23x7536, o23x2832, o23x7713, o23x7701, o23x7554, o23x7347] q23x9f5Part0237
    q23x9f5Part0238 q23x9f5Part0239 q23x9f5Part0240)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0242 : Tree := (.leaf [o23x7312, o23x2462, o23x2691,
    o23x2840, o23x7554])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0243 : Tree := (.leaf
    [o23x2010,o23x7615,o23x2595,o23x2778,o23x2840])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0244 : Tree := (.leaf
    [o23x7312,o23x2462,o23x2691,o23x7516,o23x2840,o23x7554])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0245 : Tree := (.leaf [o23x2462,o23x2691,o23x7659,o23x2595])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0246 : Tree := (.split [o23x2201, o23x2199, o23x2580,
    o23x7482, o23x2480, o23x7494, o23x7561, o23x7645,
   o23x2832, o23x7601, o23x2819] q23x9f5Part0242 q23x9f5Part0243 q23x9f5Part0244
    q23x9f5Part0245)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0247 : Tree := (.split [o23x2076, o23x7474, o23x2229,
    o23x7226, o23x2170, o23x7490, o23x7483, o23x2057, o23x7261,
   o23x2086, o23x7282, o23x2277, o23x7322, o23x7263, o23x7514, o23x7684, o23x7381, o23x2090,
   o23x7703, o23x2945, o23x7384, o23x7302, o23x7704, o23x7345, o23x7657, o23x7276, o23x2458,
   o23x7692, o23x2740, o23x7712] q23x9f5Part0231 q23x9f5Part0236 q23x9f5Part0241
    q23x9f5Part0246)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0248 : Tree := (.leaf [o23x7215, o23x7490, o23x2342])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0249 : Tree := (.leaf [o23x7215,o23x2342,o23x7714])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0250 : Tree := (.leaf [o23x7490,o23x2342,o23x2740])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0251 : Tree := (.leaf [o23x7604,o23x7714])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0252 : Tree := (.split [o23x2211, o23x7226, o23x2187]
    q23x9f5Part0248 q23x9f5Part0249 q23x9f5Part0250 q23x9f5Part0251)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0253 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0254 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0255 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0257 : Tree := (.split
    [o23x7215,o23x2174,o23x2211,o23x7604,o23x7226] q23x9f5Part0253 q23x9f5Part0254
    q23x9f5Part0255 q23x9f5Part0256)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0258 : Tree := (.leaf [o23x7226,o23x7490,o23x2740])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0259 : Tree := (.leaf [o23x7604,o23x7226,o23x2187])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0260 : Tree := (.leaf [o23x7604,o23x7226,o23x7490])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0261 : Tree := (.leaf [o23x7604,o23x2187])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0262 : Tree := (.split [o23x7645,o23x2277,o23x7714,o23x2227]
    q23x9f5Part0258 q23x9f5Part0259 q23x9f5Part0260 q23x9f5Part0261)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0263 : Tree := (.leaf [o23x7226,o23x7414])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0264 : Tree := (.leaf [o23x7414,o23x2822])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0265 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0266 : Tree := (.leaf [o23x2822])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0267 : Tree := (.split [o23x2174,o23x7604,o23x7416]
    q23x9f5Part0263 q23x9f5Part0264 q23x9f5Part0265 q23x9f5Part0266)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0268 : Tree := (.split [o23x2201, o23x2141, o23x2199,
    o23x2580, o23x2076, o23x7474, o23x2229, o23x7482,
   o23x7291, o23x2480, o23x2115, o23x7261, o23x2086, o23x7322, o23x7263, o23x7381, o23x7615,
   o23x7265, o23x7383, o23x2832, o23x2090, o23x2595, o23x2224, o23x2819, o23x7332] q23x9f5Part0252
    q23x9f5Part0257 q23x9f5Part0262 q23x9f5Part0267)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0269 : Tree := (.leaf [o23x7226, o23x7554, o23x2609])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0270 : Tree := (.leaf
    [o23x2076,o23x7226,o23x7482,o23x7494,o23x7554])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0271 : Tree := (.leaf
    [o23x7508,o23x2360,o23x7517,o23x7554,o23x2609])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0272 : Tree := (.leaf [o23x2360,o23x7482,o23x7494])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0273 : Tree := (.split [o23x2410, o23x7312, o23x2462,
    o23x7684, o23x7516, o23x2568,
   o23x7704, o23x7345] q23x9f5Part0269 q23x9f5Part0270 q23x9f5Part0271 q23x9f5Part0272)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0274 : Tree := (.leaf [o23x2410,
   o23x2076, o23x2170, o23x2462, o23x7684, o23x7516, o23x2840])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0275 : Tree := (.leaf [o23x2076, o23x2462, o23x7354,
    o23x7382, o23x7383, o23x2090, o23x2595, o23x7601,
   o23x2840, o23x2740])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0276 : Tree := (.leaf
    [o23x2410,o23x2170,o23x2462,o23x7684,o23x7516,o23x7535])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0277 : Tree := (.leaf
    [o23x2410,o23x2076,o23x7604,o23x7516,o23x7383,o23x7716,o23x2840])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0278 : Tree := (.split [o23x7482, o23x2947, o23x2115,
    o23x7494, o23x7645, o23x7322, o23x7704] q23x9f5Part0274 q23x9f5Part0275 q23x9f5Part0276
    q23x9f5Part0277)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0279 : Tree := (.leaf [o23x7508, o23x7464, o23x2462,
    o23x2445, o23x7704])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0280 : Tree := (.leaf [o23x7704])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0281 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0282 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0283 : Tree := (.split [o23x2410, o23x2360, o23x2170,
    o23x7482, o23x7684, o23x7516, o23x7535, o23x7517,
   o23x7717] q23x9f5Part0279 q23x9f5Part0280 q23x9f5Part0281 q23x9f5Part0282)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0284 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0285 : Tree := (.split [o23x2201, o23x2580, o23x2526,
    o23x7490, o23x7483, o23x2480, o23x2463, o23x2086,
   o23x7561, o23x2563, o23x7282, o23x7386, o23x7513, o23x2277, o23x2691, o23x7514, o23x2535,
   o23x2382, o23x7536, o23x2832, o23x7703, o23x7713, o23x2945, o23x7715, o23x7302, o23x2458,
   o23x7692, o23x2819] q23x9f5Part0273 q23x9f5Part0278 q23x9f5Part0283 q23x9f5Part0284)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0286 : Tree := (.leaf [o23x7490,
   o23x7291])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0287 : Tree := (.leaf [o23x2141,o23x7291,o23x7615,o23x7332])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0288 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0289 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0290 : Tree := (.split [o23x2076, o23x7604, o23x2115,
    o23x7282, o23x7382, o23x7703,
   o23x2945, o23x7601, o23x7716, o23x7276, o23x2840, o23x7692, o23x7712] q23x9f5Part0286
    q23x9f5Part0287 q23x9f5Part0288 q23x9f5Part0289)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0291 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0292 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0293 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0294 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0295 : Tree := (.split [o23x2141, o23x2076, o23x7604,
    o23x7291, o23x2115, o23x7335, o23x2152, o23x7716] q23x9f5Part0291 q23x9f5Part0292
    q23x9f5Part0293 q23x9f5Part0294)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0296 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0297 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0298 : Tree := (.split [o23x2201, o23x2580, o23x7474,
    o23x2229, o23x7482, o23x2947, o23x7483, o23x2480,
   o23x2463, o23x2086, o23x7494, o23x7645, o23x2277, o23x7322, o23x7714, o23x2532, o23x2535,
   o23x2382, o23x7383, o23x2832, o23x2595, o23x7713, o23x2543, o23x7715, o23x7718, o23x7578,
   o23x2458, o23x2819] q23x9f5Part0290 q23x9f5Part0295 q23x9f5Part0296 q23x9f5Part0297)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0299 : Tree := (.split [o23x7387, o23x2829, o23x2590,
    o23x7473, o23x7304, o23x2181, o23x2205, o23x2148,
   o23x2441, o23x2582, o23x7608, o23x7378, o23x7231, o23x2293, o23x2447, o23x2904, o23x7512,
   o23x7475, o23x7643, o23x7385, o23x2168, o23x7395, o23x2564, o23x2936, o23x7699, o23x7683,
   o23x2454, o23x2903, o23x7301, o23x7710, o23x7690, o23x7711, o23x7518, o23x2210] q23x9f5Part0247
    q23x9f5Part0268 q23x9f5Part0285 q23x9f5Part0298)
/-- Generated certificate helper. -/
noncomputable def q23x9f5Part0300 : Tree := (.split [] q23x9f5Part0076 q23x9f5Part0145
    q23x9f5Part0226 q23x9f5Part0299)

/-- Generated certificate tree. -/
noncomputable def q23x9f5 : Tree := q23x9f5Part0300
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
