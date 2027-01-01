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
noncomputable def q23x9f4_part_0000 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0001 : Tree := (.leaf [o23x2651])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0002 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0003 : Tree := (.leaf [o23x2651])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0004 : Tree := (.split [o23x1963, o23x2006, o23x1966,
    o23x7255,
    o23x1973, o23x7207, o23x7208, o23x7179, o23x2002, o23x7210, o23x2000, o23x1979, o23x2678,
    o23x7211, o23x2137, o23x7194, o23x7666, o23x1950, o23x2693, o23x7213, o23x2437, o23x7549,
    o23x2723, o23x2855] q23x9f4_part_0000 q23x9f4_part_0001 q23x9f4_part_0002 q23x9f4_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0005 : Tree := (.leaf [o23x1926, o23x7401, o23x7250])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0006 : Tree := (.leaf [o23x7401,o23x7250])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0007 : Tree := (.leaf [o23x2002,o23x2733,o23x7571])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0008 : Tree := (.leaf [o23x7401,o23x7250,o23x7571])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0009 : Tree := (.split [o23x2651, o23x7219, o23x2437,
    o23x2025] q23x9f4_part_0005 q23x9f4_part_0006 q23x9f4_part_0007 q23x9f4_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0010 : Tree := (.leaf [o23x2013])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0011 : Tree := (.leaf [o23x7218,o23x2013])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0012 : Tree := (.leaf [o23x2853,o23x7571])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0013 : Tree := (.leaf [o23x2013,o23x2853])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0014 : Tree := (.split
    [o23x7214,o23x2012,o23x7219,o23x7401,o23x7250,o23x2025] q23x9f4_part_0010 q23x9f4_part_0011
    q23x9f4_part_0012 q23x9f4_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0015 : Tree := (.leaf [o23x2002,
   o23x2733, o23x7558])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0016 : Tree := (.leaf [o23x2012,o23x7401])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0017 : Tree := (.leaf [o23x2002,o23x2733,o23x7558])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0018 : Tree := (.leaf [o23x2002,o23x2733,o23x7558])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0019 : Tree := (.split [o23x2651, o23x1976, o23x2426,
    o23x2853, o23x7571, o23x2758, o23x2855] q23x9f4_part_0015 q23x9f4_part_0016 q23x9f4_part_0017
    q23x9f4_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0020 : Tree := (.leaf [o23x2012, o23x7219, o23x2426,
   o23x7250])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0021 : Tree := (.leaf [o23x2012,o23x7219,o23x7250])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0022 : Tree := (.leaf [o23x1976,o23x2426,o23x2758])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0023 : Tree := (.leaf [o23x2426,o23x7250])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0024 : Tree := (.split [o23x2651, o23x7401, o23x2853,
    o23x7571, o23x2855] q23x9f4_part_0020 q23x9f4_part_0021 q23x9f4_part_0022 q23x9f4_part_0023)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0025 : Tree := (.split [o23x1963, o23x2006, o23x7230,
    o23x7255, o23x2332, o23x2070, o23x1973, o23x7207,
   o23x1975, o23x2000, o23x2136, o23x2137, o23x7222, o23x2693, o23x2235, o23x1995, o23x7549,
   o23x7252, o23x2343, o23x2723] q23x9f4_part_0009 q23x9f4_part_0014 q23x9f4_part_0019
    q23x9f4_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0026 : Tree := (.leaf [o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0027 : Tree := (.leaf [o23x1966])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0028 : Tree := (.leaf [o23x7179,o23x2853])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0029 : Tree := (.leaf [o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0030 : Tree := (.leaf [o23x2853])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0031 : Tree := (.split [o23x1963,o23x7255,o23x7667]
    q23x9f4_part_0027 q23x9f4_part_0028 q23x9f4_part_0029 q23x9f4_part_0030)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0032 : Tree := (.leaf [o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0033 : Tree := (.leaf [o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0034 : Tree := (.leaf [o23x2853])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0035 : Tree := (.leaf [o23x2411])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0036 : Tree := (.leaf [o23x2411])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0037 : Tree := (.split [o23x2412,o23x7454,o23x7667]
    q23x9f4_part_0033 q23x9f4_part_0034 q23x9f4_part_0035 q23x9f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0038 : Tree := (.split [o23x2522, o23x2006, o23x2349,
    o23x2332, o23x7207, o23x7208, o23x2002, o23x7568,
   o23x2733, o23x1976, o23x7542, o23x7592, o23x7566, o23x2678, o23x7211, o23x2137, o23x7558,
   o23x2426, o23x7286, o23x7567, o23x7245, o23x2758, o23x7438, o23x2855, o23x7546, o23x7444]
    q23x9f4_part_0026 q23x9f4_part_0031 q23x9f4_part_0032 q23x9f4_part_0037)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0039 : Tree := (.leaf [o23x2006, o23x7179, o23x2002,
    o23x2733, o23x1976, o23x2678, o23x2137,
   o23x7558])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0040 : Tree := (.leaf [o23x1976])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0041 : Tree := (.leaf [o23x2392])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0042 : Tree := (.leaf [o23x2002,o23x1976,o23x7558])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0043 : Tree := (.leaf [o23x2392])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0044 : Tree := (.split
    [o23x2006,o23x7230,o23x7207,o23x7401,o23x7660,o23x7331] q23x9f4_part_0040 q23x9f4_part_0041
    q23x9f4_part_0042 q23x9f4_part_0043)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0045 : Tree := (.leaf [o23x7207])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0046 : Tree := (.leaf [o23x7207])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0047 : Tree := (.leaf [o23x2678])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0049 : Tree := (.split
    [o23x2412,o23x2002,o23x2733,o23x1976,o23x2137,o23x7558,o23x2392] q23x9f4_part_0045
    q23x9f4_part_0046 q23x9f4_part_0047 q23x9f4_part_0048)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0050 : Tree := (.leaf [o23x2137,o23x7558])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0051 : Tree := (.leaf [o23x2366,o23x7660])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0052 : Tree := (.leaf [o23x2366,o23x2137])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0053 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0054 : Tree := (.split
    [o23x2412,o23x2733,o23x1976,o23x7667,o23x2392,o23x7331] q23x9f4_part_0050 q23x9f4_part_0051
    q23x9f4_part_0052 q23x9f4_part_0053)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0055 : Tree := (.split [o23x1963, o23x2522, o23x7255,
    o23x2332, o23x2070, o23x7208, o23x7668, o23x2558,
   o23x7236, o23x2136, o23x2426, o23x7567, o23x2222, o23x2853, o23x7571, o23x2758, o23x2723,
   o23x2855] q23x9f4_part_0039 q23x9f4_part_0044 q23x9f4_part_0049 q23x9f4_part_0054)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0056 : Tree := (.split [o23x7205, o23x1964, o23x2712,
    o23x7449, o23x1924, o23x7177, o23x7209,
    o23x7254, o23x2267, o23x7418, o23x1977, o23x7328, o23x2776, o23x7351, o23x7456, o23x7184,
    o23x2512, o23x2805, o23x1991, o23x7249, o23x2387, o23x7620, o23x1949, o23x2464, o23x7358,
    o23x7198, o23x7223, o23x7664, o23x7591, o23x7294, o23x7200, o23x2467, o23x2850, o23x7665,
    o23x7547, o23x2798, o23x1960, o23x2775] q23x9f4_part_0004 q23x9f4_part_0025 q23x9f4_part_0038
    q23x9f4_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0057 : Tree := (.leaf [o23x7214, o23x2006, o23x2077,
    o23x7664])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0058 : Tree := (.leaf [o23x7214,o23x2077,o23x2177,o23x7403])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0059 : Tree := (.leaf [o23x7205,o23x7214,o23x2006])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0060 : Tree := (.leaf
    [o23x2077,o23x7451,o23x2177,o23x2812,o23x7664])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0061 : Tree := (.split [o23x7207, o23x2012, o23x1933,
    o23x7219, o23x2013, o23x7190, o23x7358, o23x7198, o23x7271,
   o23x2040, o23x2723] q23x9f4_part_0057 q23x9f4_part_0058 q23x9f4_part_0059 q23x9f4_part_0060)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0062 : Tree := (.leaf [o23x7214])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0063 : Tree := (.leaf [o23x7214,o23x2143,o23x7307,o23x2866])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0064 : Tree := (.leaf [o23x2522])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0065 : Tree := (.leaf [o23x2522,o23x7307,o23x2392,o23x2866])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0066 : Tree := (.split [o23x2077, o23x7207, o23x7219,
    o23x2013, o23x7419, o23x2177, o23x7190, o23x2812,
   o23x7403, o23x7358, o23x7198, o23x7271, o23x2040] q23x9f4_part_0062 q23x9f4_part_0063
    q23x9f4_part_0064 q23x9f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0067 : Tree := (.leaf [o23x7205, o23x2006, o23x2012,
    o23x7219, o23x2025, o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0068 : Tree := (.leaf
    [o23x2077,o23x7219,o23x2177,o23x2392,o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0069 : Tree := (.leaf
    [o23x7205,o23x2006,o23x7219,o23x2392,o23x2723,o23x2855])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0070 : Tree := (.leaf
    [o23x2077,o23x7219,o23x2827,o23x2177,o23x2392,o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0071 : Tree := (.split [o23x2522, o23x7451, o23x7668,
    o23x1933, o23x7190, o23x7358, o23x7198, o23x7571] q23x9f4_part_0067 q23x9f4_part_0068
    q23x9f4_part_0069 q23x9f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0072 : Tree := (.leaf [o23x2013, o23x7190, o23x7358,
    o23x7198])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0073 : Tree := (.leaf [o23x7307,o23x2013,o23x7190,o23x2866])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0074 : Tree := (.leaf [o23x7358])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0075 : Tree := (.leaf [o23x7595,o23x2866])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0076 : Tree := (.split [o23x2522, o23x2077, o23x7451,
    o23x7668, o23x7219, o23x2827, o23x7419, o23x2177,
   o23x2392] q23x9f4_part_0072 q23x9f4_part_0073 q23x9f4_part_0074 q23x9f4_part_0075)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0077 : Tree := (.split [o23x7215, o23x7216, o23x2174,
    o23x7230, o23x1924, o23x7177, o23x2332,
   o23x2070, o23x7234, o23x7209, o23x7241, o23x1975, o23x2558, o23x7280, o23x2030, o23x7328,
   o23x1980, o23x7399, o23x7235, o23x7351, o23x7236, o23x2136, o23x7220, o23x2054, o23x7240,
   o23x1985, o23x7249, o23x7195, o23x7342, o23x2693, o23x7671, o23x7250, o23x7197, o23x7251,
   o23x2853, o23x1995, o23x7672, o23x7223, o23x7252, o23x7200, o23x2343, o23x7202] q23x9f4_part_0061
    q23x9f4_part_0066 q23x9f4_part_0071 q23x9f4_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0078 : Tree := (.leaf [o23x7214,
   o23x7190, o23x7223])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0079 : Tree := (.leaf [o23x2522,o23x7256])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0080 : Tree := (.leaf [o23x2522,o23x7351,o23x2827,o23x7190])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0081 : Tree := (.leaf [o23x2522,o23x7256,o23x2827])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0082 : Tree := (.split [o23x7216, o23x7177, o23x2143,
    o23x7210, o23x7328,
   o23x7236, o23x1945, o23x7249, o23x2693, o23x2509, o23x1995, o23x7672] q23x9f4_part_0078
    q23x9f4_part_0079 q23x9f4_part_0080 q23x9f4_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0083 : Tree := (.leaf [o23x7177, o23x2200])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0084 : Tree := (.leaf [o23x7177,o23x2081,o23x2200,o23x2019])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0085 : Tree := (.leaf [o23x7177,o23x2809,o23x7672])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0086 : Tree := (.leaf [o23x2200,o23x2809,o23x2019])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0087 : Tree := (.split [o23x2522, o23x7256, o23x7595,
    o23x2143, o23x2803, o23x7236, o23x2827, o23x2137,
   o23x7249, o23x7269] q23x9f4_part_0083 q23x9f4_part_0084 q23x9f4_part_0085 q23x9f4_part_0086)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0088 : Tree := (.leaf [o23x2332, o23x2143, o23x7351])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0089 : Tree := (.leaf [o23x7256,o23x2143])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0090 : Tree := (.leaf [o23x2332,o23x7351])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0091 : Tree := (.leaf [o23x7256,o23x2143,o23x7351])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0092 : Tree := (.split [o23x2522, o23x7216, o23x7177,
    o23x7595, o23x2803, o23x7236, o23x2827, o23x7249,
   o23x7269, o23x2392, o23x1995, o23x7672] q23x9f4_part_0088 q23x9f4_part_0089 q23x9f4_part_0090
    q23x9f4_part_0091)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0093 : Tree := (.leaf [o23x7177, o23x2137, o23x7249,
    o23x7269, o23x7672])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0094 : Tree := (.leaf
    [o23x2137,o23x2019,o23x7607,o23x7249,o23x7269])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0095 : Tree := (.leaf
    [o23x7529,o23x7236,o23x7607,o23x7249,o23x7672])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0096 : Tree := (.leaf [o23x7529,o23x2634,o23x7607,o23x2653])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0097 : Tree := (.split [o23x2522, o23x7256, o23x7595,
    o23x2143, o23x2809, o23x2803, o23x2827, o23x2392] q23x9f4_part_0093 q23x9f4_part_0094
    q23x9f4_part_0095 q23x9f4_part_0096)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0098 : Tree := (.split [o23x7215, o23x2174, o23x7230,
    o23x7176, o23x2070, o23x2077, o23x7234, o23x7209,
   o23x7241, o23x7307, o23x1975, o23x7280, o23x7412, o23x7219, o23x2013, o23x2030, o23x7396,
   o23x2633, o23x7407, o23x7235, o23x7183, o23x2136, o23x7419, o23x2177, o23x2862, o23x7240,
   o23x7421, o23x2307, o23x2220, o23x7408, o23x7342, o23x2812, o23x2573, o23x7403, o23x2235,
   o23x7250, o23x7197, o23x7251, o23x2853, o23x2518, o23x7271, o23x2338, o23x7252, o23x2040,
   o23x2866, o23x2343, o23x7202] q23x9f4_part_0082 q23x9f4_part_0087 q23x9f4_part_0092
    q23x9f4_part_0097)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0099 : Tree := (.leaf [o23x7207, o23x2426, o23x7250,
    o23x7198, o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0100 : Tree := (.leaf [o23x2077,o23x7280,o23x7250,o23x7198])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0101 : Tree := (.leaf
    [o23x2366,o23x2426,o23x1949,o23x7198,o23x2758])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0102 : Tree := (.leaf [o23x7604,o23x2426,o23x7250,o23x2758])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0103 : Tree := (.split [o23x7205, o23x1964, o23x7230,
    o23x7249, o23x2387, o23x2222, o23x7358, o23x7571,
   o23x2327, o23x2855] q23x9f4_part_0099 q23x9f4_part_0100 q23x9f4_part_0101 q23x9f4_part_0102)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0104 : Tree := (.leaf [o23x7216, o23x7220, o23x7358,
   o23x7672, o23x7271, o23x7200, o23x2866])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0105 : Tree := (.leaf
    [o23x7216,o23x7595,o23x7219,o23x7407,o23x7220,o23x7672,o23x2866])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0106 : Tree := (.leaf
    [o23x2002,o23x7533,o23x7635,o23x7358,o23x2758])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0107 : Tree := (.leaf [o23x7469,o23x2002,o23x7635,o23x7675])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0108 : Tree := (.split [o23x1964, o23x2174, o23x7230,
    o23x7604, o23x7241, o23x7280, o23x7183, o23x2136,
   o23x2177, o23x7249, o23x7250, o23x1995, o23x7202] q23x9f4_part_0104 q23x9f4_part_0105
    q23x9f4_part_0106 q23x9f4_part_0107)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0109 : Tree := (.leaf [o23x1991, o23x1949, o23x7198])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0110 : Tree := (.leaf [o23x7469])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0111 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0112 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0113 : Tree := (.split [o23x7205, o23x2007, o23x2366,
    o23x1932, o23x7249, o23x2426, o23x2387, o23x2222,
   o23x7571, o23x2758, o23x2855] q23x9f4_part_0109 q23x9f4_part_0110 q23x9f4_part_0111
    q23x9f4_part_0112)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0114 : Tree := (.leaf [o23x1964, o23x1932, o23x2136,
    o23x2177])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0115 : Tree := (.leaf [o23x1964,o23x2136,o23x2177])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0116 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0117 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0118 : Tree := (.split [o23x7469, o23x7604, o23x7595,
    o23x2002, o23x7596, o23x7232, o23x7640, o23x7635,
   o23x7675, o23x2220, o23x7557] q23x9f4_part_0114 q23x9f4_part_0115 q23x9f4_part_0116
    q23x9f4_part_0117)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0119 : Tree := (.split [o23x2522, o23x7611, o23x1924,
    o23x7177, o23x2332, o23x2070, o23x7234, o23x7555,
   o23x7451, o23x7209, o23x7668, o23x2558, o23x2633, o23x7351, o23x7236, o23x7639, o23x2827,
   o23x7419, o23x7673, o23x1940, o23x7674, o23x7240, o23x2864, o23x7638, o23x2848, o23x2653,
   o23x7357, o23x2392, o23x7197, o23x2853, o23x7223, o23x7437, o23x7439, o23x2745, o23x7634]
    q23x9f4_part_0103 q23x9f4_part_0108 q23x9f4_part_0113 q23x9f4_part_0118)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0120 : Tree := (.leaf [o23x7216, o23x2332, o23x7219,
   o23x7407, o23x7249])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0121 : Tree := (.leaf
    [o23x2143,o23x7307,o23x7219,o23x7407,o23x2307,o23x2848,o23x7249,o23x1995])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0122 : Tree := (.leaf [o23x7469,o23x2332,o23x7635])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0123 : Tree := (.leaf [o23x7469,o23x7635])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0124 : Tree := (.split [o23x1964, o23x7230, o23x7176,
    o23x7177, o23x7234, o23x7451, o23x1975, o23x7351,
   o23x7236, o23x2136, o23x2235, o23x7197, o23x7202] q23x9f4_part_0120 q23x9f4_part_0121
    q23x9f4_part_0122 q23x9f4_part_0123)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0125 : Tree := (.leaf [o23x7469, o23x1964, o23x2013,
    o23x7407])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0126 : Tree := (.leaf [o23x1964,o23x7311,o23x2013])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0127 : Tree := (.leaf [o23x7469,o23x7311,o23x7351,o23x7635])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0128 : Tree := (.leaf [o23x7469,o23x7311,o23x7314,o23x7559])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0129 : Tree := (.split [o23x7256, o23x7424, o23x7176,
    o23x7234, o23x2143, o23x7529, o23x7596, o23x7639,
   o23x2167, o23x7607, o23x7403, o23x2770, o23x7357, o23x2235, o23x7197, o23x7253, o23x7202]
    q23x9f4_part_0125 q23x9f4_part_0126 q23x9f4_part_0127 q23x9f4_part_0128)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0130 : Tree := (.leaf [o23x2136, o23x7557])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0131 : Tree := (.leaf [o23x2136,o23x2235])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0132 : Tree := (.leaf [o23x7425])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0133 : Tree := (.leaf [o23x7311])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0134 : Tree := (.split [o23x7469, o23x7290, o23x7234,
    o23x7451, o23x7529, o23x7596, o23x7559, o23x7676,
   o23x7635, o23x7607, o23x2449, o23x7677, o23x7357] q23x9f4_part_0130 q23x9f4_part_0131
    q23x9f4_part_0132 q23x9f4_part_0133)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0135 : Tree := (.leaf [o23x7234])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0136 : Tree := (.leaf [o23x7234])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0137 : Tree := (.leaf [o23x7234])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0139 : Tree := (.split [o23x7469, o23x7461, o23x7311,
    o23x7290, o23x7451, o23x2557, o23x7529, o23x7596,
   o23x7559, o23x7635, o23x7677, o23x2235] q23x9f4_part_0135 q23x9f4_part_0136 q23x9f4_part_0137
    q23x9f4_part_0138)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0140 : Tree := (.split [o23x2522, o23x2174, o23x2070,
    o23x7604, o23x7595, o23x7209, o23x7241, o23x2002,
   o23x7668, o23x2558, o23x7280, o23x7412, o23x7338, o23x2809, o23x2803, o23x2633, o23x7183,
   o23x7597, o23x2822, o23x7413, o23x2827, o23x7419, o23x7232, o23x2177, o23x7640, o23x7240,
   o23x7649, o23x7659, o23x2381, o23x7599, o23x7638, o23x2768, o23x2653, o23x7629, o23x2392,
   o23x7250, o23x2853, o23x2518, o23x7271, o23x7437, o23x2866, o23x2193, o23x7623, o23x7634]
    q23x9f4_part_0124 q23x9f4_part_0129 q23x9f4_part_0134 q23x9f4_part_0139)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0141 : Tree := (.split [o23x1963, o23x7255, o23x2159,
    o23x7402, o23x2765, o23x2267, o23x7669, o23x7398,
   o23x7605, o23x7300, o23x2000, o23x2776, o23x2422, o23x7565, o23x1982, o23x2780, o23x7393,
   o23x2425, o23x7303, o23x2218, o23x2560, o23x2858, o23x1946, o23x7405, o23x7628, o23x2675,
   o23x2805, o23x7222, o23x7670, o23x7401, o23x7620, o23x7420, o23x7660, o23x2807, o23x7294,
   o23x7331] q23x9f4_part_0077 q23x9f4_part_0098 q23x9f4_part_0119 q23x9f4_part_0140)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0142 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0143 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0144 : Tree := (.leaf [o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0145 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0146 : Tree := (.split [o23x2410,
   o23x7508, o23x7176, o23x2332, o23x2415, o23x7455] q23x9f4_part_0142 q23x9f4_part_0143
    q23x9f4_part_0144 q23x9f4_part_0145)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0147 : Tree := (.leaf [o23x2410])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0148 : Tree := (.leaf [o23x2678])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0149 : Tree := (.leaf [o23x2410])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0150 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0151 : Tree := (.split
    [o23x1963,o23x2007,o23x2332,o23x7568,o23x7308] q23x9f4_part_0147 q23x9f4_part_0148
    q23x9f4_part_0149 q23x9f4_part_0150)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0152 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0153 : Tree := (.leaf [o23x1963,o23x2332])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0154 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0155 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0156 : Tree := (.split
    [o23x2410,o23x7508,o23x2360,o23x2415,o23x7455,o23x7443,o23x7446] q23x9f4_part_0152
    q23x9f4_part_0153 q23x9f4_part_0154 q23x9f4_part_0155)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0157 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0158 : Tree := (.split [o23x2411, o23x2349, o23x2712,
    o23x7177,
   o23x2414, o23x7450, o23x7208, o23x2562, o23x1932, o23x7593, o23x7185, o23x2060, o23x7559,
   o23x2781, o23x2137, o23x7558, o23x1991, o23x2426, o23x7194, o23x7246, o23x7243, o23x7245,
   o23x7679, o23x2437, o23x7471, o23x7680, o23x2745, o23x7581, o23x7444] q23x9f4_part_0146
    q23x9f4_part_0151 q23x9f4_part_0156 q23x9f4_part_0157)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0160 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0161 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0162 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0163 : Tree := (.split [o23x2007, o23x1924, o23x7450,
    o23x2558, o23x1976, o23x2137, o23x7558,
   o23x7245] q23x9f4_part_0159 q23x9f4_part_0160 q23x9f4_part_0161 q23x9f4_part_0162)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0164 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0165 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0166 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0167 : Tree := (.split [o23x1963, o23x2332, o23x7208,
    o23x1932, o23x7668, o23x7605, o23x7531, o23x7596,
   o23x2780, o23x1991, o23x2426, o23x7620, o23x2392, o23x7679, o23x7308, o23x2758, o23x1956,
   o23x2745] q23x9f4_part_0163 q23x9f4_part_0164 q23x9f4_part_0165 q23x9f4_part_0166)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0168 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0169 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0170 : Tree := (.split [o23x7205, o23x2522, o23x2412,
    o23x7449, o23x2765, o23x7254, o23x2416, o23x7464,
   o23x2002, o23x7418, o23x2733, o23x7542, o23x7454, o23x2422, o23x7592, o23x7184, o23x7457,
   o23x2867, o23x2512, o23x2387, o23x7567, o23x7667, o23x7498, o23x7472, o23x2855, o23x2869,
   o23x2762, o23x7678, o23x2405, o23x7548] q23x9f4_part_0158 q23x9f4_part_0167 q23x9f4_part_0168
    q23x9f4_part_0169)
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0171 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f4_part_0172 : Tree := (.split [] q23x9f4_part_0056 q23x9f4_part_0141
    q23x9f4_part_0170 q23x9f4_part_0171)

/-- Generated certificate tree. -/
noncomputable def q23x9f4 : Tree := q23x9f4_part_0172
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
