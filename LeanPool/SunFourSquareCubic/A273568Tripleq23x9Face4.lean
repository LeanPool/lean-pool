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


/-- Subdivision tree `q23x9f4` for the tripleq23x9face4 case. -/
noncomputable def q23x9f4Part0000 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0001 : Tree := (.leaf [o23x2651])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0002 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0003 : Tree := (.leaf [o23x2651])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0004 : Tree := (.split [o23x1963, o23x2006, o23x1966,
    o23x7255,
    o23x1973, o23x7207, o23x7208, o23x7179, o23x2002, o23x7210, o23x2000, o23x1979, o23x2678,
    o23x7211, o23x2137, o23x7194, o23x7666, o23x1950, o23x2693, o23x7213, o23x2437, o23x7549,
    o23x2723, o23x2855] q23x9f4Part0000 q23x9f4Part0001 q23x9f4Part0002 q23x9f4Part0003)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0005 : Tree := (.leaf [o23x1926, o23x7401, o23x7250])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0006 : Tree := (.leaf [o23x7401,o23x7250])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0007 : Tree := (.leaf [o23x2002,o23x2733,o23x7571])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0008 : Tree := (.leaf [o23x7401,o23x7250,o23x7571])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0009 : Tree := (.split [o23x2651, o23x7219, o23x2437,
    o23x2025] q23x9f4Part0005 q23x9f4Part0006 q23x9f4Part0007 q23x9f4Part0008)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0010 : Tree := (.leaf [o23x2013])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0011 : Tree := (.leaf [o23x7218,o23x2013])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0012 : Tree := (.leaf [o23x2853,o23x7571])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0013 : Tree := (.leaf [o23x2013,o23x2853])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0014 : Tree := (.split
    [o23x7214,o23x2012,o23x7219,o23x7401,o23x7250,o23x2025] q23x9f4Part0010 q23x9f4Part0011
    q23x9f4Part0012 q23x9f4Part0013)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0015 : Tree := (.leaf [o23x2002,
   o23x2733, o23x7558])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0016 : Tree := (.leaf [o23x2012,o23x7401])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0017 : Tree := (.leaf [o23x2002,o23x2733,o23x7558])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0018 : Tree := (.leaf [o23x2002,o23x2733,o23x7558])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0019 : Tree := (.split [o23x2651, o23x1976, o23x2426,
    o23x2853, o23x7571, o23x2758, o23x2855] q23x9f4Part0015 q23x9f4Part0016 q23x9f4Part0017
    q23x9f4Part0018)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0020 : Tree := (.leaf [o23x2012, o23x7219, o23x2426,
   o23x7250])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0021 : Tree := (.leaf [o23x2012,o23x7219,o23x7250])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0022 : Tree := (.leaf [o23x1976,o23x2426,o23x2758])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0023 : Tree := (.leaf [o23x2426,o23x7250])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0024 : Tree := (.split [o23x2651, o23x7401, o23x2853,
    o23x7571, o23x2855] q23x9f4Part0020 q23x9f4Part0021 q23x9f4Part0022 q23x9f4Part0023)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0025 : Tree := (.split [o23x1963, o23x2006, o23x7230,
    o23x7255, o23x2332, o23x2070, o23x1973, o23x7207,
   o23x1975, o23x2000, o23x2136, o23x2137, o23x7222, o23x2693, o23x2235, o23x1995, o23x7549,
   o23x7252, o23x2343, o23x2723] q23x9f4Part0009 q23x9f4Part0014 q23x9f4Part0019
    q23x9f4Part0024)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0026 : Tree := (.leaf [o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0027 : Tree := (.leaf [o23x1966])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0028 : Tree := (.leaf [o23x7179,o23x2853])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0029 : Tree := (.leaf [o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0030 : Tree := (.leaf [o23x2853])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0031 : Tree := (.split [o23x1963,o23x7255,o23x7667]
    q23x9f4Part0027 q23x9f4Part0028 q23x9f4Part0029 q23x9f4Part0030)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0032 : Tree := (.leaf [o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0033 : Tree := (.leaf [o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0034 : Tree := (.leaf [o23x2853])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0035 : Tree := (.leaf [o23x2411])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0036 : Tree := (.leaf [o23x2411])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0037 : Tree := (.split [o23x2412,o23x7454,o23x7667]
    q23x9f4Part0033 q23x9f4Part0034 q23x9f4Part0035 q23x9f4Part0036)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0038 : Tree := (.split [o23x2522, o23x2006, o23x2349,
    o23x2332, o23x7207, o23x7208, o23x2002, o23x7568,
   o23x2733, o23x1976, o23x7542, o23x7592, o23x7566, o23x2678, o23x7211, o23x2137, o23x7558,
   o23x2426, o23x7286, o23x7567, o23x7245, o23x2758, o23x7438, o23x2855, o23x7546, o23x7444]
    q23x9f4Part0026 q23x9f4Part0031 q23x9f4Part0032 q23x9f4Part0037)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0039 : Tree := (.leaf [o23x2006, o23x7179, o23x2002,
    o23x2733, o23x1976, o23x2678, o23x2137,
   o23x7558])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0040 : Tree := (.leaf [o23x1976])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0041 : Tree := (.leaf [o23x2392])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0042 : Tree := (.leaf [o23x2002,o23x1976,o23x7558])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0043 : Tree := (.leaf [o23x2392])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0044 : Tree := (.split
    [o23x2006,o23x7230,o23x7207,o23x7401,o23x7660,o23x7331] q23x9f4Part0040 q23x9f4Part0041
    q23x9f4Part0042 q23x9f4Part0043)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0045 : Tree := (.leaf [o23x7207])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0046 : Tree := (.leaf [o23x7207])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0047 : Tree := (.leaf [o23x2678])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0049 : Tree := (.split
    [o23x2412,o23x2002,o23x2733,o23x1976,o23x2137,o23x7558,o23x2392] q23x9f4Part0045
    q23x9f4Part0046 q23x9f4Part0047 q23x9f4Part0048)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0050 : Tree := (.leaf [o23x2137,o23x7558])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0051 : Tree := (.leaf [o23x2366,o23x7660])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0052 : Tree := (.leaf [o23x2366,o23x2137])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0053 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0054 : Tree := (.split
    [o23x2412,o23x2733,o23x1976,o23x7667,o23x2392,o23x7331] q23x9f4Part0050 q23x9f4Part0051
    q23x9f4Part0052 q23x9f4Part0053)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0055 : Tree := (.split [o23x1963, o23x2522, o23x7255,
    o23x2332, o23x2070, o23x7208, o23x7668, o23x2558,
   o23x7236, o23x2136, o23x2426, o23x7567, o23x2222, o23x2853, o23x7571, o23x2758, o23x2723,
   o23x2855] q23x9f4Part0039 q23x9f4Part0044 q23x9f4Part0049 q23x9f4Part0054)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0056 : Tree := (.split [o23x7205, o23x1964, o23x2712,
    o23x7449, o23x1924, o23x7177, o23x7209,
    o23x7254, o23x2267, o23x7418, o23x1977, o23x7328, o23x2776, o23x7351, o23x7456, o23x7184,
    o23x2512, o23x2805, o23x1991, o23x7249, o23x2387, o23x7620, o23x1949, o23x2464, o23x7358,
    o23x7198, o23x7223, o23x7664, o23x7591, o23x7294, o23x7200, o23x2467, o23x2850, o23x7665,
    o23x7547, o23x2798, o23x1960, o23x2775] q23x9f4Part0004 q23x9f4Part0025 q23x9f4Part0038
    q23x9f4Part0055)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0057 : Tree := (.leaf [o23x7214, o23x2006, o23x2077,
    o23x7664])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0058 : Tree := (.leaf [o23x7214,o23x2077,o23x2177,o23x7403])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0059 : Tree := (.leaf [o23x7205,o23x7214,o23x2006])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0060 : Tree := (.leaf
    [o23x2077,o23x7451,o23x2177,o23x2812,o23x7664])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0061 : Tree := (.split [o23x7207, o23x2012, o23x1933,
    o23x7219, o23x2013, o23x7190, o23x7358, o23x7198, o23x7271,
   o23x2040, o23x2723] q23x9f4Part0057 q23x9f4Part0058 q23x9f4Part0059 q23x9f4Part0060)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0062 : Tree := (.leaf [o23x7214])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0063 : Tree := (.leaf [o23x7214,o23x2143,o23x7307,o23x2866])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0064 : Tree := (.leaf [o23x2522])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0065 : Tree := (.leaf [o23x2522,o23x7307,o23x2392,o23x2866])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0066 : Tree := (.split [o23x2077, o23x7207, o23x7219,
    o23x2013, o23x7419, o23x2177, o23x7190, o23x2812,
   o23x7403, o23x7358, o23x7198, o23x7271, o23x2040] q23x9f4Part0062 q23x9f4Part0063
    q23x9f4Part0064 q23x9f4Part0065)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0067 : Tree := (.leaf [o23x7205, o23x2006, o23x2012,
    o23x7219, o23x2025, o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0068 : Tree := (.leaf
    [o23x2077,o23x7219,o23x2177,o23x2392,o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0069 : Tree := (.leaf
    [o23x7205,o23x2006,o23x7219,o23x2392,o23x2723,o23x2855])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0070 : Tree := (.leaf
    [o23x2077,o23x7219,o23x2827,o23x2177,o23x2392,o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0071 : Tree := (.split [o23x2522, o23x7451, o23x7668,
    o23x1933, o23x7190, o23x7358, o23x7198, o23x7571] q23x9f4Part0067 q23x9f4Part0068
    q23x9f4Part0069 q23x9f4Part0070)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0072 : Tree := (.leaf [o23x2013, o23x7190, o23x7358,
    o23x7198])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0073 : Tree := (.leaf [o23x7307,o23x2013,o23x7190,o23x2866])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0074 : Tree := (.leaf [o23x7358])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0075 : Tree := (.leaf [o23x7595,o23x2866])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0076 : Tree := (.split [o23x2522, o23x2077, o23x7451,
    o23x7668, o23x7219, o23x2827, o23x7419, o23x2177,
   o23x2392] q23x9f4Part0072 q23x9f4Part0073 q23x9f4Part0074 q23x9f4Part0075)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0077 : Tree := (.split [o23x7215, o23x7216, o23x2174,
    o23x7230, o23x1924, o23x7177, o23x2332,
   o23x2070, o23x7234, o23x7209, o23x7241, o23x1975, o23x2558, o23x7280, o23x2030, o23x7328,
   o23x1980, o23x7399, o23x7235, o23x7351, o23x7236, o23x2136, o23x7220, o23x2054, o23x7240,
   o23x1985, o23x7249, o23x7195, o23x7342, o23x2693, o23x7671, o23x7250, o23x7197, o23x7251,
   o23x2853, o23x1995, o23x7672, o23x7223, o23x7252, o23x7200, o23x2343, o23x7202] q23x9f4Part0061
    q23x9f4Part0066 q23x9f4Part0071 q23x9f4Part0076)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0078 : Tree := (.leaf [o23x7214,
   o23x7190, o23x7223])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0079 : Tree := (.leaf [o23x2522,o23x7256])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0080 : Tree := (.leaf [o23x2522,o23x7351,o23x2827,o23x7190])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0081 : Tree := (.leaf [o23x2522,o23x7256,o23x2827])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0082 : Tree := (.split [o23x7216, o23x7177, o23x2143,
    o23x7210, o23x7328,
   o23x7236, o23x1945, o23x7249, o23x2693, o23x2509, o23x1995, o23x7672] q23x9f4Part0078
    q23x9f4Part0079 q23x9f4Part0080 q23x9f4Part0081)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0083 : Tree := (.leaf [o23x7177, o23x2200])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0084 : Tree := (.leaf [o23x7177,o23x2081,o23x2200,o23x2019])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0085 : Tree := (.leaf [o23x7177,o23x2809,o23x7672])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0086 : Tree := (.leaf [o23x2200,o23x2809,o23x2019])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0087 : Tree := (.split [o23x2522, o23x7256, o23x7595,
    o23x2143, o23x2803, o23x7236, o23x2827, o23x2137,
   o23x7249, o23x7269] q23x9f4Part0083 q23x9f4Part0084 q23x9f4Part0085 q23x9f4Part0086)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0088 : Tree := (.leaf [o23x2332, o23x2143, o23x7351])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0089 : Tree := (.leaf [o23x7256,o23x2143])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0090 : Tree := (.leaf [o23x2332,o23x7351])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0091 : Tree := (.leaf [o23x7256,o23x2143,o23x7351])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0092 : Tree := (.split [o23x2522, o23x7216, o23x7177,
    o23x7595, o23x2803, o23x7236, o23x2827, o23x7249,
   o23x7269, o23x2392, o23x1995, o23x7672] q23x9f4Part0088 q23x9f4Part0089 q23x9f4Part0090
    q23x9f4Part0091)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0093 : Tree := (.leaf [o23x7177, o23x2137, o23x7249,
    o23x7269, o23x7672])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0094 : Tree := (.leaf
    [o23x2137,o23x2019,o23x7607,o23x7249,o23x7269])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0095 : Tree := (.leaf
    [o23x7529,o23x7236,o23x7607,o23x7249,o23x7672])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0096 : Tree := (.leaf [o23x7529,o23x2634,o23x7607,o23x2653])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0097 : Tree := (.split [o23x2522, o23x7256, o23x7595,
    o23x2143, o23x2809, o23x2803, o23x2827, o23x2392] q23x9f4Part0093 q23x9f4Part0094
    q23x9f4Part0095 q23x9f4Part0096)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0098 : Tree := (.split [o23x7215, o23x2174, o23x7230,
    o23x7176, o23x2070, o23x2077, o23x7234, o23x7209,
   o23x7241, o23x7307, o23x1975, o23x7280, o23x7412, o23x7219, o23x2013, o23x2030, o23x7396,
   o23x2633, o23x7407, o23x7235, o23x7183, o23x2136, o23x7419, o23x2177, o23x2862, o23x7240,
   o23x7421, o23x2307, o23x2220, o23x7408, o23x7342, o23x2812, o23x2573, o23x7403, o23x2235,
   o23x7250, o23x7197, o23x7251, o23x2853, o23x2518, o23x7271, o23x2338, o23x7252, o23x2040,
   o23x2866, o23x2343, o23x7202] q23x9f4Part0082 q23x9f4Part0087 q23x9f4Part0092
    q23x9f4Part0097)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0099 : Tree := (.leaf [o23x7207, o23x2426, o23x7250,
    o23x7198, o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0100 : Tree := (.leaf [o23x2077,o23x7280,o23x7250,o23x7198])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0101 : Tree := (.leaf
    [o23x2366,o23x2426,o23x1949,o23x7198,o23x2758])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0102 : Tree := (.leaf [o23x7604,o23x2426,o23x7250,o23x2758])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0103 : Tree := (.split [o23x7205, o23x1964, o23x7230,
    o23x7249, o23x2387, o23x2222, o23x7358, o23x7571,
   o23x2327, o23x2855] q23x9f4Part0099 q23x9f4Part0100 q23x9f4Part0101 q23x9f4Part0102)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0104 : Tree := (.leaf [o23x7216, o23x7220, o23x7358,
   o23x7672, o23x7271, o23x7200, o23x2866])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0105 : Tree := (.leaf
    [o23x7216,o23x7595,o23x7219,o23x7407,o23x7220,o23x7672,o23x2866])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0106 : Tree := (.leaf
    [o23x2002,o23x7533,o23x7635,o23x7358,o23x2758])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0107 : Tree := (.leaf [o23x7469,o23x2002,o23x7635,o23x7675])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0108 : Tree := (.split [o23x1964, o23x2174, o23x7230,
    o23x7604, o23x7241, o23x7280, o23x7183, o23x2136,
   o23x2177, o23x7249, o23x7250, o23x1995, o23x7202] q23x9f4Part0104 q23x9f4Part0105
    q23x9f4Part0106 q23x9f4Part0107)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0109 : Tree := (.leaf [o23x1991, o23x1949, o23x7198])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0110 : Tree := (.leaf [o23x7469])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0111 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0112 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0113 : Tree := (.split [o23x7205, o23x2007, o23x2366,
    o23x1932, o23x7249, o23x2426, o23x2387, o23x2222,
   o23x7571, o23x2758, o23x2855] q23x9f4Part0109 q23x9f4Part0110 q23x9f4Part0111
    q23x9f4Part0112)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0114 : Tree := (.leaf [o23x1964, o23x1932, o23x2136,
    o23x2177])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0115 : Tree := (.leaf [o23x1964,o23x2136,o23x2177])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0116 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0117 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0118 : Tree := (.split [o23x7469, o23x7604, o23x7595,
    o23x2002, o23x7596, o23x7232, o23x7640, o23x7635,
   o23x7675, o23x2220, o23x7557] q23x9f4Part0114 q23x9f4Part0115 q23x9f4Part0116
    q23x9f4Part0117)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0119 : Tree := (.split [o23x2522, o23x7611, o23x1924,
    o23x7177, o23x2332, o23x2070, o23x7234, o23x7555,
   o23x7451, o23x7209, o23x7668, o23x2558, o23x2633, o23x7351, o23x7236, o23x7639, o23x2827,
   o23x7419, o23x7673, o23x1940, o23x7674, o23x7240, o23x2864, o23x7638, o23x2848, o23x2653,
   o23x7357, o23x2392, o23x7197, o23x2853, o23x7223, o23x7437, o23x7439, o23x2745, o23x7634]
    q23x9f4Part0103 q23x9f4Part0108 q23x9f4Part0113 q23x9f4Part0118)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0120 : Tree := (.leaf [o23x7216, o23x2332, o23x7219,
   o23x7407, o23x7249])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0121 : Tree := (.leaf
    [o23x2143,o23x7307,o23x7219,o23x7407,o23x2307,o23x2848,o23x7249,o23x1995])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0122 : Tree := (.leaf [o23x7469,o23x2332,o23x7635])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0123 : Tree := (.leaf [o23x7469,o23x7635])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0124 : Tree := (.split [o23x1964, o23x7230, o23x7176,
    o23x7177, o23x7234, o23x7451, o23x1975, o23x7351,
   o23x7236, o23x2136, o23x2235, o23x7197, o23x7202] q23x9f4Part0120 q23x9f4Part0121
    q23x9f4Part0122 q23x9f4Part0123)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0125 : Tree := (.leaf [o23x7469, o23x1964, o23x2013,
    o23x7407])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0126 : Tree := (.leaf [o23x1964,o23x7311,o23x2013])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0127 : Tree := (.leaf [o23x7469,o23x7311,o23x7351,o23x7635])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0128 : Tree := (.leaf [o23x7469,o23x7311,o23x7314,o23x7559])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0129 : Tree := (.split [o23x7256, o23x7424, o23x7176,
    o23x7234, o23x2143, o23x7529, o23x7596, o23x7639,
   o23x2167, o23x7607, o23x7403, o23x2770, o23x7357, o23x2235, o23x7197, o23x7253, o23x7202]
    q23x9f4Part0125 q23x9f4Part0126 q23x9f4Part0127 q23x9f4Part0128)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0130 : Tree := (.leaf [o23x2136, o23x7557])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0131 : Tree := (.leaf [o23x2136,o23x2235])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0132 : Tree := (.leaf [o23x7425])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0133 : Tree := (.leaf [o23x7311])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0134 : Tree := (.split [o23x7469, o23x7290, o23x7234,
    o23x7451, o23x7529, o23x7596, o23x7559, o23x7676,
   o23x7635, o23x7607, o23x2449, o23x7677, o23x7357] q23x9f4Part0130 q23x9f4Part0131
    q23x9f4Part0132 q23x9f4Part0133)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0135 : Tree := (.leaf [o23x7234])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0136 : Tree := (.leaf [o23x7234])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0137 : Tree := (.leaf [o23x7234])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0139 : Tree := (.split [o23x7469, o23x7461, o23x7311,
    o23x7290, o23x7451, o23x2557, o23x7529, o23x7596,
   o23x7559, o23x7635, o23x7677, o23x2235] q23x9f4Part0135 q23x9f4Part0136 q23x9f4Part0137
    q23x9f4Part0138)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0140 : Tree := (.split [o23x2522, o23x2174, o23x2070,
    o23x7604, o23x7595, o23x7209, o23x7241, o23x2002,
   o23x7668, o23x2558, o23x7280, o23x7412, o23x7338, o23x2809, o23x2803, o23x2633, o23x7183,
   o23x7597, o23x2822, o23x7413, o23x2827, o23x7419, o23x7232, o23x2177, o23x7640, o23x7240,
   o23x7649, o23x7659, o23x2381, o23x7599, o23x7638, o23x2768, o23x2653, o23x7629, o23x2392,
   o23x7250, o23x2853, o23x2518, o23x7271, o23x7437, o23x2866, o23x2193, o23x7623, o23x7634]
    q23x9f4Part0124 q23x9f4Part0129 q23x9f4Part0134 q23x9f4Part0139)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0141 : Tree := (.split [o23x1963, o23x7255, o23x2159,
    o23x7402, o23x2765, o23x2267, o23x7669, o23x7398,
   o23x7605, o23x7300, o23x2000, o23x2776, o23x2422, o23x7565, o23x1982, o23x2780, o23x7393,
   o23x2425, o23x7303, o23x2218, o23x2560, o23x2858, o23x1946, o23x7405, o23x7628, o23x2675,
   o23x2805, o23x7222, o23x7670, o23x7401, o23x7620, o23x7420, o23x7660, o23x2807, o23x7294,
   o23x7331] q23x9f4Part0077 q23x9f4Part0098 q23x9f4Part0119 q23x9f4Part0140)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0142 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0143 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0144 : Tree := (.leaf [o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0145 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0146 : Tree := (.split [o23x2410,
   o23x7508, o23x7176, o23x2332, o23x2415, o23x7455] q23x9f4Part0142 q23x9f4Part0143
    q23x9f4Part0144 q23x9f4Part0145)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0147 : Tree := (.leaf [o23x2410])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0148 : Tree := (.leaf [o23x2678])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0149 : Tree := (.leaf [o23x2410])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0150 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0151 : Tree := (.split
    [o23x1963,o23x2007,o23x2332,o23x7568,o23x7308] q23x9f4Part0147 q23x9f4Part0148
    q23x9f4Part0149 q23x9f4Part0150)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0152 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0153 : Tree := (.leaf [o23x1963,o23x2332])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0154 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0155 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0156 : Tree := (.split
    [o23x2410,o23x7508,o23x2360,o23x2415,o23x7455,o23x7443,o23x7446] q23x9f4Part0152
    q23x9f4Part0153 q23x9f4Part0154 q23x9f4Part0155)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0157 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0158 : Tree := (.split [o23x2411, o23x2349, o23x2712,
    o23x7177,
   o23x2414, o23x7450, o23x7208, o23x2562, o23x1932, o23x7593, o23x7185, o23x2060, o23x7559,
   o23x2781, o23x2137, o23x7558, o23x1991, o23x2426, o23x7194, o23x7246, o23x7243, o23x7245,
   o23x7679, o23x2437, o23x7471, o23x7680, o23x2745, o23x7581, o23x7444] q23x9f4Part0146
    q23x9f4Part0151 q23x9f4Part0156 q23x9f4Part0157)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0160 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0161 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0162 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0163 : Tree := (.split [o23x2007, o23x1924, o23x7450,
    o23x2558, o23x1976, o23x2137, o23x7558,
   o23x7245] q23x9f4Part0159 q23x9f4Part0160 q23x9f4Part0161 q23x9f4Part0162)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0164 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0165 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0166 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0167 : Tree := (.split [o23x1963, o23x2332, o23x7208,
    o23x1932, o23x7668, o23x7605, o23x7531, o23x7596,
   o23x2780, o23x1991, o23x2426, o23x7620, o23x2392, o23x7679, o23x7308, o23x2758, o23x1956,
   o23x2745] q23x9f4Part0163 q23x9f4Part0164 q23x9f4Part0165 q23x9f4Part0166)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0168 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0169 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0170 : Tree := (.split [o23x7205, o23x2522, o23x2412,
    o23x7449, o23x2765, o23x7254, o23x2416, o23x7464,
   o23x2002, o23x7418, o23x2733, o23x7542, o23x7454, o23x2422, o23x7592, o23x7184, o23x7457,
   o23x2867, o23x2512, o23x2387, o23x7567, o23x7667, o23x7498, o23x7472, o23x2855, o23x2869,
   o23x2762, o23x7678, o23x2405, o23x7548] q23x9f4Part0158 q23x9f4Part0167 q23x9f4Part0168
    q23x9f4Part0169)
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0171 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4Part0172 : Tree := (.split [] q23x9f4Part0056 q23x9f4Part0141
    q23x9f4Part0170 q23x9f4Part0171)

/-- Generated certificate tree. -/
noncomputable def q23x9f4 : Tree := q23x9f4Part0172
theorem okq23x9f4 : (covered 23 dirs23 (4, 1, 2) (0, 0, 1) (1, 1, 0) q23x9f4 |||
  (sunMask% [
      "808z27/8z107/8000000004z139/2z126/89z136/180001z31/4008z26/104000000002z267/8z",
      "72/100004z58/8000000004z333/1010000000008z86/1z110/804z37/10042z339/2z1131/2e0",
      "0c54z15/10000002z38/1z93/2z112/120008000490000000080104024z25/8z224/aa008z18/5",
      "04000000800001z169/4z159/442z16/1z913/40003z14/3z42/4z1173/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
