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


/-- Subdivision tree `q23x9f2` for the tripleq23x9face2 case. -/
noncomputable def q23x9f2_part_0000 : Tree := (.leaf [o23x2855])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0001 : Tree := (.leaf [o23x2133])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0002 : Tree := (.leaf [o23x7254])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0003 : Tree := (.leaf [o23x2133])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0004 : Tree := (.leaf [o23x7254])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0005 : Tree := (.leaf [o23x7254])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0006 : Tree := (.split [] q23x9f2_part_0002 q23x9f2_part_0003
    q23x9f2_part_0004 q23x9f2_part_0005)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0007 : Tree := (.leaf [o23x7254])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0008 : Tree := (.split [o23x1963,
    o23x1964, o23x2006, o23x7449, o23x7176, o23x1973, o23x7208, o23x2267, o23x1977, o23x7328,
    o23x2374, o23x7211, o23x2137, o23x1950, o23x2693, o23x7213, o23x7549] q23x9f2_part_0000
    q23x9f2_part_0001 q23x9f2_part_0006 q23x9f2_part_0007)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0009 : Tree := (.leaf [o23x1963, o23x1964,
   o23x2133, o23x2693])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0010 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0013 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0014 : Tree := (.split
    [o23x1963,o23x2267,o23x2133,o23x2507,o23x2067,o23x2253,o23x7552] q23x9f2_part_0010
    q23x9f2_part_0011 q23x9f2_part_0012 q23x9f2_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0015 : Tree := (.leaf [o23x1963,o23x1964,o23x2133,o23x2693])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0016 : Tree := (.leaf [o23x2133])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0017 : Tree := (.leaf [o23x2133])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0018 : Tree := (.leaf [o23x2133])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0019 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0020 : Tree := (.split [o23x1963,o23x1964,o23x7450]
    q23x9f2_part_0016 q23x9f2_part_0017 q23x9f2_part_0018 q23x9f2_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0021 : Tree := (.split [o23x2006, o23x7175, o23x2258,
    o23x7176, o23x7177, o23x7242, o23x1926, o23x1973,
   o23x7207, o23x1928, o23x7208, o23x2417, o23x7259, o23x7365, o23x7550, o23x1977, o23x7328,
   o23x7247, o23x7183, o23x7185, o23x2214, o23x7371, o23x2136, o23x7551, o23x7186, o23x2137,
   o23x7244, o23x1950, o23x7243, o23x1953, o23x1958, o23x2723] q23x9f2_part_0009 q23x9f2_part_0014
    q23x9f2_part_0015 q23x9f2_part_0020)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0022 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0023 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0024 : Tree := (.leaf [o23x2438])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0025 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0026 : Tree := (.split [o23x1964, o23x2006, o23x7176,
    o23x7555,
   o23x1926, o23x1973, o23x7207, o23x7208, o23x7365, o23x7328, o23x2705, o23x7211, o23x7551,
   o23x2137, o23x7556, o23x2296] q23x9f2_part_0022 q23x9f2_part_0023 q23x9f2_part_0024
    q23x9f2_part_0025)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0027 : Tree := (.leaf [o23x1963, o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0028 : Tree := (.leaf [o23x1963,o23x7356])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0029 : Tree := (.leaf
    [o23x2438,o23x7185,o23x2154,o23x7356,o23x2494])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0030 : Tree := (.leaf [o23x2438,o23x7558,o23x7200])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0031 : Tree := (.split [o23x2006, o23x2280, o23x7176,
    o23x1926, o23x1973, o23x7207, o23x1928, o23x7365,
   o23x7550, o23x2133, o23x7328, o23x2376, o23x2214, o23x2136, o23x7551, o23x2137, o23x7557,
   o23x7243, o23x2296, o23x1958] q23x9f2_part_0027 q23x9f2_part_0028 q23x9f2_part_0029
    q23x9f2_part_0030)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0032 : Tree := (.leaf [o23x7176,
   o23x7555, o23x2422, o23x7559, o23x7558, o23x2388, o23x7557, o23x7200])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0033 : Tree := (.leaf
    [o23x7176,o23x2733,o23x2422,o23x2376,o23x1958])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0034 : Tree := (.leaf
    [o23x2415,o23x2733,o23x7379,o23x2422,o23x2636,o23x7560,o23x2663])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0035 : Tree := (.leaf
    [o23x7555,o23x2415,o23x2733,o23x2422,o23x7559,o23x7558,o23x2388,o23x2636])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0036 : Tree := (.split [o23x2438, o23x2280, o23x7350,
    o23x2360, o23x1926, o23x1973, o23x2510, o23x7550,
   o23x7504, o23x7196, o23x7356, o23x7243, o23x2494, o23x7443, o23x2743] q23x9f2_part_0032
    q23x9f2_part_0033 q23x9f2_part_0034 q23x9f2_part_0035)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0037 : Tree := (.leaf [o23x1964,
   o23x2006])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0038 : Tree := (.leaf [o23x2006,o23x7243])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0039 : Tree := (.leaf [o23x2410,o23x7350,o23x2510,o23x7519])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0040 : Tree := (.leaf [o23x2410,o23x2006,o23x7243,o23x7564])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0041 : Tree := (.split [o23x2438, o23x7176, o23x2360,
    o23x7555, o23x1973, o23x7207, o23x7365, o23x7504,
   o23x7328, o23x7561, o23x2422, o23x7559, o23x2214, o23x2705, o23x7211, o23x2137, o23x7558,
   o23x7195, o23x2388, o23x7557, o23x7562, o23x7549, o23x7563, o23x7200] q23x9f2_part_0037
    q23x9f2_part_0038 q23x9f2_part_0039 q23x9f2_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0042 : Tree := (.split [o23x2258, o23x7508, o23x7242,
    o23x7450, o23x7427, o23x1977, o23x2374, o23x2244,
   o23x7456, o23x7371, o23x7186, o23x2691, o23x7553, o23x2509, o23x1953, o23x2398, o23x7438,
   o23x2723, o23x2756, o23x7480, o23x7554] q23x9f2_part_0026 q23x9f2_part_0031 q23x9f2_part_0036
    q23x9f2_part_0041)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0043 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0044 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0045 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0046 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0047 : Tree := (.leaf [o23x7350,o23x2867])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0048 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0049 : Tree := (.split
    [o23x2438,o23x2258,o23x2360,o23x7242,o23x2422,o23x1953] q23x9f2_part_0045 q23x9f2_part_0046
    q23x9f2_part_0047 q23x9f2_part_0048)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0050 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0051 : Tree := (.split [o23x2006, o23x2712, o23x7449,
    o23x7508, o23x7176, o23x7450, o23x1973, o23x7207,
   o23x7208, o23x7254, o23x1977, o23x7328, o23x2374, o23x7565, o23x7566, o23x7185, o23x7559,
   o23x7211, o23x2512, o23x7186, o23x2137, o23x7558, o23x7195, o23x7567, o23x7213, o23x2315,
   o23x7243, o23x7549, o23x2717, o23x7438, o23x7506, o23x7564] q23x9f2_part_0043 q23x9f2_part_0044
    q23x9f2_part_0049 q23x9f2_part_0050)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0052 : Tree := (.split [o23x7205, o23x1998, o23x7501,
    o23x7364, o23x2069, o23x7179, o23x1974,
    o23x7491, o23x2130, o23x7542, o23x1979, o23x7543, o23x7236, o23x1982, o23x2060, o23x7388,
    o23x2678, o23x7238, o23x7495, o23x2683, o23x1951, o23x7544, o23x7545, o23x7245, o23x7359,
    o23x2684, o23x7546, o23x7547, o23x2266, o23x2125, o23x7548, o23x7348] q23x9f2_part_0008
    q23x9f2_part_0021 q23x9f2_part_0042 q23x9f2_part_0051)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0053 : Tree := (.leaf [o23x2678, o23x2137, o23x7287])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0054 : Tree := (.leaf [o23x2735,o23x2263,o23x7287])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0055 : Tree := (.leaf [o23x2735,o23x7287])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0056 : Tree := (.leaf [o23x2678,o23x2137])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0057 : Tree := (.split [o23x1998, o23x2006, o23x7175,
   o23x7177, o23x7259, o23x7181, o23x7235, o23x7236, o23x2277, o23x7186, o23x7289, o23x7367]
    q23x9f2_part_0053 q23x9f2_part_0054 q23x9f2_part_0055 q23x9f2_part_0056)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0058 : Tree := (.leaf [o23x7175, o23x7278])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0059 : Tree := (.leaf [o23x7278,o23x7281])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0060 : Tree := (.leaf [o23x7278,o23x2310,o23x7367])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0061 : Tree := (.leaf [o23x1998,o23x1976])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0062 : Tree := (.split [o23x2006, o23x7218, o23x7259,
    o23x2342, o23x7181, o23x7368, o23x7235, o23x2735,
   o23x2263, o23x2277, o23x7263, o23x7186, o23x2067, o23x7287, o23x7198, o23x7289, o23x2701]
    q23x9f2_part_0058 q23x9f2_part_0059 q23x9f2_part_0060 q23x9f2_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0063 : Tree := (.leaf [o23x2006, o23x7177, o23x7186])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0064 : Tree := (.leaf [o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0065 : Tree := (.leaf [o23x7387,o23x2942])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0066 : Tree := (.leaf [o23x2006])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0067 : Tree := (.split [o23x1998, o23x7508, o23x7350,
    o23x2128, o23x7542, o23x7235, o23x2293, o23x2735,
   o23x2277, o23x2212, o23x2067, o23x7287, o23x2398, o23x7289, o23x2701, o23x7367] q23x9f2_part_0063
    q23x9f2_part_0064 q23x9f2_part_0065 q23x9f2_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0068 : Tree := (.leaf [o23x7175, o23x7365, o23x2678,
    o23x2137, o23x7438])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0069 : Tree := (.leaf [o23x7235,o23x2735,o23x7287,o23x7289])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0070 : Tree := (.leaf [o23x2735,o23x2678,o23x7438,o23x7289])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0071 : Tree := (.leaf [o23x2678,o23x2398,o23x7438])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0072 : Tree := (.split [o23x1998, o23x2006, o23x7508,
    o23x7177, o23x7259, o23x7542, o23x7236, o23x2277,
   o23x7186, o23x2067, o23x7367] q23x9f2_part_0068 q23x9f2_part_0069 q23x9f2_part_0070
    q23x9f2_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0073 : Tree := (.split [o23x2922, o23x1966, o23x7364,
    o23x2258, o23x7242, o23x2069, o23x1973, o23x1928, o23x7377,
   o23x7328, o23x2016, o23x7185, o23x7388, o23x2136, o23x7495, o23x7356, o23x2507, o23x7243,
   o23x7358, o23x1995, o23x2437, o23x7572, o23x7359, o23x7573, o23x7201, o23x2296, o23x2253,
   o23x1958, o23x2728, o23x2255, o23x7552, o23x2256, o23x7344, o23x2323, o23x7547, o23x2257,
   o23x2266, o23x7548, o23x7348, o23x7349, o23x7574] q23x9f2_part_0057 q23x9f2_part_0062
    q23x9f2_part_0067 q23x9f2_part_0072)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0074 : Tree := (.leaf [o23x7364, o23x2342])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0075 : Tree := (.leaf [o23x7277,o23x2342])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0076 : Tree := (.leaf [o23x7277,o23x2152])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0077 : Tree := (.leaf [o23x7364])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0078 : Tree := (.split [o23x7387, o23x7378, o23x7377,
    o23x7278, o23x7235, o23x2016,
   o23x7548, o23x7574] q23x9f2_part_0074 q23x9f2_part_0075 q23x9f2_part_0076 q23x9f2_part_0077)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0079 : Tree := (.leaf [o23x2200])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0080 : Tree := (.leaf [o23x2200,o23x2275])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0083 : Tree := (.split [o23x7387, o23x7304, o23x7277,
    o23x7378, o23x7278, o23x7235, o23x2016, o23x2152] q23x9f2_part_0079 q23x9f2_part_0080
    q23x9f2_part_0081 q23x9f2_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0084 : Tree := (.leaf [o23x7235, o23x7324,
   o23x7548])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0085 : Tree := (.leaf [o23x7235,o23x7324])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0086 : Tree := (.leaf [o23x2525,o23x7324,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0087 : Tree := (.leaf [o23x7324,o23x7548,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0088 : Tree := (.split [o23x7387, o23x7304, o23x7378,
    o23x7278, o23x2903, o23x7554] q23x9f2_part_0084 q23x9f2_part_0085 q23x9f2_part_0086
    q23x9f2_part_0087)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0089 : Tree := (.leaf [o23x7364, o23x7377,
   o23x7235])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0090 : Tree := (.leaf [o23x7377,o23x7278,o23x7235])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0091 : Tree := (.leaf [o23x7278,o23x7235])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0092 : Tree := (.leaf [o23x7364,o23x7377,o23x7235])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0093 : Tree := (.split [o23x7387, o23x7378, o23x2398,
    o23x7554, o23x7548, o23x7574] q23x9f2_part_0089 q23x9f2_part_0090 q23x9f2_part_0091
    q23x9f2_part_0092)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0094 : Tree := (.split [o23x1998, o23x1966, o23x2258,
    o23x7350, o23x7242, o23x2282, o23x2128, o23x7369,
   o23x7297, o23x1928, o23x7328, o23x2293, o23x2735, o23x7185, o23x2277, o23x2212, o23x7356,
   o23x7575, o23x7287, o23x2310, o23x7576, o23x7572, o23x2296, o23x2728, o23x7361, o23x7289,
   o23x2255, o23x7552, o23x2323, o23x2195, o23x2335, o23x2227, o23x2257, o23x7392, o23x2701,
   o23x7349, o23x7367] q23x9f2_part_0078 q23x9f2_part_0083 q23x9f2_part_0088 q23x9f2_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0095 : Tree := (.leaf [o23x7364, o23x2896, o23x7574])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0096 : Tree := (.leaf [o23x7378,o23x7278,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0097 : Tree := (.leaf [o23x7378,o23x2574,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0098 : Tree := (.leaf [o23x7364,o23x2896,o23x7574])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0099 : Tree := (.split [o23x1928, o23x7328, o23x7289,
    o23x7548] q23x9f2_part_0095 q23x9f2_part_0096 q23x9f2_part_0097 q23x9f2_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0100 : Tree := (.leaf [o23x7328])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0101 : Tree := (.leaf [o23x7328,o23x7324])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0103 : Tree := (.leaf [o23x7328])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0104 : Tree := (.split
    [o23x2525,o23x1928,o23x7378,o23x7278,o23x2903,o23x2896] q23x9f2_part_0100 q23x9f2_part_0101
    q23x9f2_part_0102 q23x9f2_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0105 : Tree := (.leaf [o23x2574])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0106 : Tree := (.leaf [o23x7278])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0108 : Tree := (.leaf [o23x2574])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0109 : Tree := (.split [o23x2525,o23x7378,o23x2896]
    q23x9f2_part_0105 q23x9f2_part_0106 q23x9f2_part_0107 q23x9f2_part_0108)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0110 : Tree := (.leaf [o23x7364,o23x1928,o23x7574])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0111 : Tree := (.leaf [o23x1928,o23x7378])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0113 : Tree := (.leaf [o23x7364,o23x7186])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0114 : Tree := (.split [o23x2525,o23x2574,o23x2896,o23x2702]
    q23x9f2_part_0110 q23x9f2_part_0111 q23x9f2_part_0112 q23x9f2_part_0113)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0115 : Tree := (.split [o23x7387, o23x1998, o23x7501,
    o23x2258, o23x2211, o23x7502, o23x2510, o23x2445,
   o23x2293, o23x7566, o23x2735, o23x7388, o23x2212, o23x2398, o23x2296, o23x2728, o23x7577,
   o23x2255, o23x7552, o23x2942, o23x7578, o23x2195, o23x7554, o23x7487, o23x7349, o23x7367]
    q23x9f2_part_0099 q23x9f2_part_0104 q23x9f2_part_0109 q23x9f2_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0116 : Tree := (.leaf [o23x2006, o23x7450, o23x7259])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0117 : Tree := (.leaf
    [o23x7177,o23x2510,o23x2733,o23x2293,o23x2212,o23x7572,o23x7349,o23x7363])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0118 : Tree := (.leaf
    [o23x7450,o23x2510,o23x2733,o23x2293,o23x2212,o23x7572,o23x7443,o23x7487,o23x7349])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0119 : Tree := (.leaf [o23x7450,o23x2510,o23x2733])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0120 : Tree := (.split [o23x1973, o23x7207, o23x1928,
    o23x7427, o23x7377,
   o23x7543, o23x7236, o23x7185, o23x2678, o23x2136, o23x7186, o23x1951, o23x7563, o23x7201,
   o23x7438, o23x1958, o23x7552, o23x2323] q23x9f2_part_0116 q23x9f2_part_0117 q23x9f2_part_0118
    q23x9f2_part_0119)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0121 : Tree := (.leaf [o23x7377, o23x7235, o23x7236,
    o23x7580, o23x1951,
   o23x7289])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0122 : Tree := (.leaf [o23x7387,o23x7289,o23x2942])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0123 : Tree := (.leaf [o23x7387,o23x7289,o23x2942])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0124 : Tree := (.leaf [o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0125 : Tree := (.split [o23x7350, o23x2128, o23x1973,
    o23x1928, o23x2510, o23x2293, o23x7185, o23x2212,
   o23x2136, o23x7287, o23x7576, o23x7563, o23x7201, o23x1958, o23x2255, o23x7552, o23x7579,
   o23x2323, o23x7487, o23x7349] q23x9f2_part_0121 q23x9f2_part_0122 q23x9f2_part_0123
    q23x9f2_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0126 : Tree := (.leaf [o23x1928])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0127 : Tree := (.leaf [o23x1928,o23x2942,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0128 : Tree := (.leaf [o23x2525,o23x2942,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0129 : Tree := (.leaf [o23x2525,o23x7427,o23x2942])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0130 : Tree := (.split
    [o23x7387,o23x7502,o23x2212,o23x7581,o23x7552,o23x7487,o23x7349] q23x9f2_part_0126
    q23x9f2_part_0127 q23x9f2_part_0128 q23x9f2_part_0129)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0131 : Tree := (.leaf [o23x2438, o23x7543, o23x2494,
    o23x1958, o23x2743])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0132 : Tree := (.leaf
    [o23x1928,o23x2293,o23x7185,o23x2136,o23x7572,o23x7552,o23x2256,o23x7487])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0133 : Tree := (.leaf [o23x7387,o23x7502,o23x7552,o23x7487])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0134 : Tree := (.leaf
    [o23x2438,o23x2360,o23x7543,o23x2636,o23x2494,o23x7560,o23x2743])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0135 : Tree := (.split [o23x7350, o23x7450, o23x7427,
    o23x2733, o23x7236, o23x2212, o23x2678, o23x7186,
   o23x7238, o23x7580, o23x2389, o23x1951, o23x7582, o23x7563, o23x7438, o23x7443] q23x9f2_part_0131
    q23x9f2_part_0132 q23x9f2_part_0133 q23x9f2_part_0134)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0136 : Tree := (.split [o23x1998, o23x7501, o23x7364,
    o23x2258, o23x7508, o23x7242, o23x2069, o23x2574,
   o23x7542, o23x7456, o23x2735, o23x2277, o23x7388, o23x7495, o23x7196, o23x2693, o23x7356,
   o23x7359, o23x2398, o23x2296, o23x2728, o23x7547, o23x2266, o23x7554, o23x2701, o23x7548,
   o23x7348, o23x7367, o23x7574] q23x9f2_part_0120 q23x9f2_part_0125 q23x9f2_part_0130
    q23x9f2_part_0135)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0137 : Tree := (.split [o23x1997, o23x2280, o23x1926,
    o23x7178, o23x7206, o23x1974, o23x7180, o23x7550,
   o23x7366, o23x2420, o23x7568, o23x2268, o23x2133, o23x7370, o23x7247, o23x1979, o23x2244,
   o23x2060, o23x2214, o23x7371, o23x7372, o23x7551, o23x7244, o23x7212, o23x7355, o23x7569,
   o23x2309, o23x2154, o23x2523, o23x2491, o23x2592, o23x1953, o23x7245, o23x7570, o23x7571,
   o23x2619, o23x7549, o23x2698, o23x2723, o23x7546, o23x2271, o23x2502, o23x2727] q23x9f2_part_0073
    q23x9f2_part_0094 q23x9f2_part_0115 q23x9f2_part_0136)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0138 : Tree := (.leaf [o23x2410, o23x7449, o23x2060,
    o23x7372, o23x7196])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0139 : Tree := (.leaf [o23x7387,o23x7502,o23x2266,o23x7487])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0140 : Tree := (.leaf [o23x7387,o23x7449,o23x7502])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0141 : Tree := (.leaf
    [o23x2410,o23x7449,o23x7502,o23x2060,o23x2388])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0142 : Tree := (.split [o23x2438, o23x1926, o23x7450,
    o23x7427, o23x7365, o23x2244, o23x2448, o23x7580,
   o23x1951, o23x2636, o23x7586, o23x2494, o23x7245, o23x7560, o23x2619, o23x7359, o23x7438,
   o23x2756, o23x2125] q23x9f2_part_0138 q23x9f2_part_0139 q23x9f2_part_0140 q23x9f2_part_0141)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0143 : Tree := (.leaf [o23x7427, o23x2293, o23x7349])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0144 : Tree := (.leaf [o23x2293,o23x7349])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0145 : Tree := (.leaf [o23x2410,o23x7427,o23x2293,o23x7349])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0146 : Tree := (.leaf [o23x2410,o23x7427])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0147 : Tree := (.split [o23x7387, o23x2525, o23x2211,
    o23x7502, o23x1974, o23x2244, o23x7552, o23x7487,
   o23x2896] q23x9f2_part_0143 q23x9f2_part_0144 q23x9f2_part_0145 q23x9f2_part_0146)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0148 : Tree := (.leaf [o23x7450, o23x2756])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0149 : Tree := (.leaf [o23x7387,o23x2293,o23x7349])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0150 : Tree := (.leaf [o23x7489,o23x7587])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0151 : Tree := (.leaf [o23x7450,o23x7587])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0152 : Tree := (.split [o23x2410, o23x7499, o23x7449,
    o23x2525, o23x7502, o23x7427, o23x2463, o23x7182,
   o23x7505, o23x2896] q23x9f2_part_0148 q23x9f2_part_0149 q23x9f2_part_0150 q23x9f2_part_0151)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0153 : Tree := (.leaf [o23x2411, o23x2244, o23x2060,
    o23x2388, o23x7587, o23x7588])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0154 : Tree := (.leaf [o23x7499,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0155 : Tree := (.leaf [o23x7499,o23x2060,o23x7587,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0156 : Tree := (.leaf [o23x7499,o23x2375,o23x2060])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0157 : Tree := (.split [o23x2410, o23x7449, o23x7473,
    o23x7450, o23x7502, o23x7427, o23x7492, o23x2463,
   o23x2448, o23x7372, o23x7575, o23x1951, o23x7586, o23x7359, o23x2717, o23x7438, o23x2756]
    q23x9f2_part_0153 q23x9f2_part_0154 q23x9f2_part_0155 q23x9f2_part_0156)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0158 : Tree := (.split [o23x1998, o23x7364,
   o23x2280, o23x2258, o23x7508, o23x2360, o23x7550, o23x7511, o23x7542, o23x7504, o23x7493,
   o23x7456, o23x7388, o23x2212, o23x7186, o23x7495, o23x2309, o23x2523, o23x7498, o23x1953,
   o23x7549, o23x2042, o23x7563, o23x2321, o23x2723, o23x7554, o23x2701, o23x7367, o23x2702]
    q23x9f2_part_0142 q23x9f2_part_0147 q23x9f2_part_0152 q23x9f2_part_0157)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0159 : Tree := (.leaf [o23x7364])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0160 : Tree := (.leaf [o23x2258])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0161 : Tree := (.leaf [o23x7490,o23x7493,o23x7456])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0162 : Tree := (.leaf [o23x7364,o23x7490])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0163 : Tree := (.split [o23x1974,
   o23x7186, o23x2455, o23x2702] q23x9f2_part_0159 q23x9f2_part_0160 q23x9f2_part_0161
    q23x9f2_part_0162)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0165 : Tree := (.leaf [o23x7490])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0166 : Tree := (.leaf [o23x7490,o23x7493,o23x7282])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0167 : Tree := (.leaf [o23x7493,o23x7186,o23x2455])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0168 : Tree := (.split [o23x1974,o23x7378] q23x9f2_part_0164
    q23x9f2_part_0165 q23x9f2_part_0166 q23x9f2_part_0167)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0169 : Tree := (.leaf [o23x1974,o23x2455])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0170 : Tree := (.leaf [o23x1974])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0171 : Tree := (.leaf [o23x2410,o23x2463,o23x2454])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0172 : Tree := (.leaf [o23x2410,o23x2463,o23x2454])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0173 : Tree := (.split [o23x2304,o23x7490,o23x7493,o23x7186]
    q23x9f2_part_0169 q23x9f2_part_0170 q23x9f2_part_0171 q23x9f2_part_0172)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0174 : Tree := (.leaf [o23x7364])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0176 : Tree := (.leaf [o23x2304,o23x2454])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0177 : Tree := (.leaf [o23x7427])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0178 : Tree := (.split [o23x2410,o23x2463,o23x7493,o23x7456]
    q23x9f2_part_0174 q23x9f2_part_0175 q23x9f2_part_0176 q23x9f2_part_0177)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0179 : Tree := (.split [o23x7387, o23x1998, o23x2280,
    o23x2525, o23x2211, o23x7502, o23x7180, o23x7550,
   o23x2133, o23x2445, o23x1979, o23x7182, o23x1981, o23x2293, o23x2212, o23x2619, o23x2321,
   o23x7552, o23x7578, o23x2195, o23x7554, o23x7487, o23x2896, o23x7349] q23x9f2_part_0163
    q23x9f2_part_0168 q23x9f2_part_0173 q23x9f2_part_0178)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0180 : Tree := (.leaf [o23x2258, o23x7427,
   o23x7550, o23x7182])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0181 : Tree := (.leaf
    [o23x7387,o23x2304,o23x7182,o23x2293,o23x2195])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0182 : Tree := (.leaf [o23x7427,o23x2304,o23x2195])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0183 : Tree := (.leaf [o23x2258,o23x7427,o23x2304,o23x7494])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0184 : Tree := (.split [o23x1998, o23x7180, o23x7492,
    o23x1981, o23x7456, o23x7495] q23x9f2_part_0180 q23x9f2_part_0181 q23x9f2_part_0182
    q23x9f2_part_0183)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0185 : Tree := (.leaf [o23x7387,o23x7182])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0186 : Tree := (.leaf [o23x7387,o23x7182])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0187 : Tree := (.leaf [o23x7387,o23x7182])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0188 : Tree := (.leaf [o23x7492,o23x7495])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0189 : Tree := (.split
    [o23x1998,o23x2304,o23x7180,o23x1981,o23x2293,o23x2195] q23x9f2_part_0185 q23x9f2_part_0186
    q23x9f2_part_0187 q23x9f2_part_0188)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0190 : Tree := (.leaf [o23x2293,o23x2195])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0191 : Tree := (.leaf [o23x2293,o23x2195])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0192 : Tree := (.leaf [o23x7510])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0193 : Tree := (.leaf
    [o23x7463,o23x7427,o23x7467,o23x2608,o23x2610])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0194 : Tree := (.split
    [o23x1998,o23x2304,o23x7492,o23x1981,o23x7495] q23x9f2_part_0190 q23x9f2_part_0191
    q23x9f2_part_0192 q23x9f2_part_0193)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0195 : Tree := (.leaf [o23x1998,
   o23x2360, o23x7467, o23x2610])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0196 : Tree := (.leaf [o23x1998,o23x1981])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0197 : Tree := (.leaf [o23x1998,o23x7467,o23x2608,o23x2610])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0198 : Tree := (.leaf [o23x2360,o23x7467,o23x2610])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0199 : Tree := (.split [o23x7463, o23x7427, o23x2304,
    o23x7492, o23x7494, o23x7495, o23x7506] q23x9f2_part_0195 q23x9f2_part_0196 q23x9f2_part_0197
    q23x9f2_part_0198)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0200 : Tree := (.split [o23x2410, o23x7489, o23x7499,
    o23x7481, o23x2280, o23x2525, o23x2211, o23x7502,
   o23x7490, o23x7483, o23x7452, o23x2613, o23x2480, o23x7511, o23x7542, o23x2463, o23x2445,
   o23x7493, o23x2602, o23x2448, o23x7513, o23x7372, o23x2905, o23x7523, o23x2644, o23x2523,
   o23x2619, o23x2042, o23x7505, o23x2454, o23x2176, o23x7554, o23x7347, o23x2896] q23x9f2_part_0184
    q23x9f2_part_0189 q23x9f2_part_0194 q23x9f2_part_0199)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0201 : Tree := (.leaf [o23x2411, o23x2717, o23x2846])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0202 : Tree := (.leaf [o23x2717,o23x2756,o23x2896])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0203 : Tree := (.leaf [o23x7489,o23x2846])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0204 : Tree := (.leaf [o23x2411,o23x2717,o23x7437])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0205 : Tree := (.split [o23x1998, o23x7499, o23x7502,
   o23x7542, o23x2060, o23x7438, o23x7554] q23x9f2_part_0201 q23x9f2_part_0202 q23x9f2_part_0203
    q23x9f2_part_0204)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0207 : Tree := (.leaf [o23x7182])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0209 : Tree := (.leaf [o23x7438])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0210 : Tree := (.split
    [o23x1998,o23x7489,o23x7499,o23x7502,o23x7464,o23x2896] q23x9f2_part_0206 q23x9f2_part_0207
    q23x9f2_part_0208 q23x9f2_part_0209)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0211 : Tree := (.leaf [o23x1998,
   o23x7438])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0212 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0213 : Tree := (.leaf [o23x2304])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0214 : Tree := (.leaf [o23x7569,o23x7438])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0215 : Tree := (.split [o23x7489, o23x7499, o23x7502,
    o23x7464, o23x7505, o23x7467, o23x2896] q23x9f2_part_0211 q23x9f2_part_0212 q23x9f2_part_0213
    q23x9f2_part_0214)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0216 : Tree := (.leaf [o23x7502, o23x2509, o23x2717])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0217 : Tree := (.leaf [o23x7502])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0218 : Tree := (.leaf [o23x7502])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0219 : Tree := (.leaf [o23x2509,o23x2717])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0220 : Tree := (.split [o23x7489, o23x7499, o23x7464,
    o23x2060, o23x7569, o23x2486, o23x7438, o23x7488] q23x9f2_part_0216 q23x9f2_part_0217
    q23x9f2_part_0218 q23x9f2_part_0219)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0221 : Tree := (.split [o23x2410, o23x7481, o23x7364,
    o23x7449, o23x2280, o23x7473, o23x2258, o23x2360,
   o23x2211, o23x7427, o23x7366, o23x7483, o23x7452, o23x2480, o23x7492, o23x7504, o23x2463,
   o23x7493, o23x7456, o23x2448, o23x7372, o23x7495, o23x7575, o23x7478, o23x7466, o23x2636,
   o23x7498, o23x2042, o23x7359, o23x7224, o23x7587] q23x9f2_part_0205 q23x9f2_part_0210
    q23x9f2_part_0215 q23x9f2_part_0220)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0222 : Tree := (.split [o23x1997, o23x7501, o23x7350,
    o23x7242, o23x2069, o23x2415, o23x7491, o23x2510,
   o23x2574, o23x2749, o23x2462, o23x2733, o23x7370, o23x7379, o23x2735, o23x2737, o23x2691,
   o23x7558, o23x7583, o23x7582, o23x7584, o23x2296, o23x2728, o23x7391, o23x7581, o23x7375,
   o23x7344, o23x7585, o23x2323, o23x7442, o23x7443, o23x7362] q23x9f2_part_0158 q23x9f2_part_0179
    q23x9f2_part_0200 q23x9f2_part_0221)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0223 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0224 : Tree := (.leaf [o23x2006])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0225 : Tree := (.leaf [o23x7561])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0226 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0227 : Tree := (.split [o23x7205, o23x2412, o23x7208,
    o23x7592, o23x7565, o23x7185, o23x7243, o23x7549, o23x2846] q23x9f2_part_0223 q23x9f2_part_0224
    q23x9f2_part_0225 q23x9f2_part_0226)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0228 : Tree := (.leaf [o23x7205, o23x2006])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0229 : Tree := (.leaf [o23x7205,o23x2006])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0230 : Tree := (.leaf [o23x1997,o23x2574,o23x2636])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0231 : Tree := (.leaf [o23x7205,o23x2412,o23x2414])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0232 : Tree := (.split [o23x7350, o23x2069, o23x7208,
    o23x7561, o23x7187, o23x7545, o23x7243, o23x7549] q23x9f2_part_0228 q23x9f2_part_0229
    q23x9f2_part_0230 q23x9f2_part_0231)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0233 : Tree := (.leaf [o23x2412, o23x7208, o23x7185])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0234 : Tree := (.leaf [o23x2280,o23x2574])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0235 : Tree := (.leaf [o23x2280,o23x2574,o23x2463])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0236 : Tree := (.leaf [o23x2412,o23x7208,o23x7185])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0237 : Tree := (.split [o23x1997, o23x7350, o23x2414,
    o23x2416, o23x7561, o23x2448, o23x2683, o23x2491,
   o23x7563, o23x7446] q23x9f2_part_0233 q23x9f2_part_0234 q23x9f2_part_0235 q23x9f2_part_0236)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0238 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0239 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0240 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0241 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0242 : Tree := (.split
    [o23x7205,o23x2522,o23x2412,o23x7177,o23x2414,o23x7561,o23x7592,o23x7446] q23x9f2_part_0238
    q23x9f2_part_0239 q23x9f2_part_0240 q23x9f2_part_0241)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0243 : Tree := (.split [o23x1998,
   o23x2624, o23x2411, o23x7501, o23x2258, o23x7508, o23x7337, o23x7450, o23x7451, o23x7254,
   o23x2733, o23x7542, o23x7396, o23x1979, o23x2422, o23x7236, o23x7566, o23x1982, o23x7457,
   o23x7559, o23x2867, o23x2757, o23x7590, o23x7591, o23x7360, o23x7440, o23x7361] q23x9f2_part_0227
    q23x9f2_part_0232 q23x9f2_part_0237 q23x9f2_part_0242)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0244 : Tree := (.leaf [o23x2411, o23x1973, o23x2867,
    o23x7549])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0245 : Tree := (.leaf [o23x2411,o23x7493,o23x7549])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0246 : Tree := (.leaf [o23x2411,o23x7493])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0247 : Tree := (.leaf [o23x2411,o23x2867])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0248 : Tree := (.split [o23x1977, o23x2244, o23x2422,
   o23x1982, o23x7388, o23x1949, o23x2683, o23x1953, o23x7200, o23x7440, o23x7519] q23x9f2_part_0244
    q23x9f2_part_0245 q23x9f2_part_0246 q23x9f2_part_0247)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0249 : Tree := (.leaf [o23x7519])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0250 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0251 : Tree := (.leaf [o23x2411,o23x7519])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0252 : Tree := (.leaf [o23x2411,o23x7519])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0253 : Tree := (.split [o23x7550, o23x1977, o23x7493,
    o23x2244, o23x7379, o23x2422, o23x7388, o23x1953,
   o23x7549, o23x2296, o23x7554] q23x9f2_part_0249 q23x9f2_part_0250 q23x9f2_part_0251
    q23x9f2_part_0252)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0254 : Tree := (.leaf [o23x7550, o23x2422, o23x7388,
    o23x1953])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0255 : Tree := (.leaf
    [o23x7550,o23x2735,o23x7388,o23x1953,o23x7549])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0256 : Tree := (.leaf
    [o23x7473,o23x7550,o23x2735,o23x7388,o23x1953,o23x7437])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0257 : Tree := (.leaf [o23x2422,o23x1982,o23x7437])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0258 : Tree := (.split [o23x2411, o23x2463, o23x7493,
    o23x7379, o23x2375, o23x7457, o23x2296, o23x7440] q23x9f2_part_0254 q23x9f2_part_0255
    q23x9f2_part_0256 q23x9f2_part_0257)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0259 : Tree := (.leaf [o23x7254])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0260 : Tree := (.leaf [o23x1953,o23x2846])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0261 : Tree := (.leaf [o23x2389,o23x7437,o23x7446])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0262 : Tree := (.leaf [o23x7254,o23x7446])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0263 : Tree := (.split [o23x2411, o23x2463, o23x1979,
    o23x2422, o23x1982, o23x7457, o23x2867, o23x2683,
   o23x7440, o23x7361] q23x9f2_part_0259 q23x9f2_part_0260 q23x9f2_part_0261 q23x9f2_part_0262)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0264 : Tree := (.split [o23x1997, o23x1998, o23x7501,
    o23x2280, o23x2258, o23x7508, o23x7350, o23x7242,
   o23x7450, o23x2069, o23x2510, o23x2574, o23x2733, o23x7542, o23x7236, o23x2448, o23x7495,
   o23x2636, o23x2042, o23x7563, o23x7588, o23x2745] q23x9f2_part_0248 q23x9f2_part_0253
    q23x9f2_part_0258 q23x9f2_part_0263)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0265 : Tree := (.leaf [o23x1998, o23x2416, o23x1979,
    o23x2072])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0266 : Tree := (.leaf [o23x1998,o23x1979,o23x2683,o23x2389])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0267 : Tree := (.leaf [o23x7473,o23x2416,o23x2507])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0268 : Tree := (.leaf
    [o23x2416,o23x1979,o23x1982,o23x2072,o23x7459])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0269 : Tree := (.split [o23x2922,
   o23x7501, o23x2422, o23x7236, o23x2867, o23x2042, o23x7445, o23x7446, o23x2611] q23x9f2_part_0265
    q23x9f2_part_0266 q23x9f2_part_0267 q23x9f2_part_0268)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0270 : Tree := (.leaf [o23x2422, o23x7446])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0271 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0272 : Tree := (.leaf [o23x7497])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0273 : Tree := (.leaf [o23x2422,o23x7446])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0274 : Tree := (.split [o23x2922, o23x7501, o23x7481,
    o23x7473, o23x7379, o23x7372, o23x2507, o23x2042,
   o23x2701] q23x9f2_part_0270 q23x9f2_part_0271 q23x9f2_part_0272 q23x9f2_part_0273)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0275 : Tree := (.leaf [o23x2922, o23x2422])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0276 : Tree := (.leaf [o23x2922])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0277 : Tree := (.leaf [o23x7461,o23x7423])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0278 : Tree := (.leaf [o23x7423,o23x2922,o23x2422])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0279 : Tree := (.split [o23x7501, o23x7481, o23x7473,
    o23x7483, o23x7372, o23x2389, o23x2507, o23x2296,
   o23x7446, o23x7462] q23x9f2_part_0275 q23x9f2_part_0276 q23x9f2_part_0277 q23x9f2_part_0278)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0280 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0281 : Tree := (.leaf [o23x7473])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0282 : Tree := (.leaf [o23x7473])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0283 : Tree := (.leaf [o23x7473])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0284 : Tree := (.split [o23x7423, o23x2922, o23x7424,
    o23x2422, o23x7372, o23x2507, o23x7571, o23x7446,
   o23x7462] q23x9f2_part_0280 q23x9f2_part_0281 q23x9f2_part_0282 q23x9f2_part_0283)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0285 : Tree := (.split [o23x1997, o23x2411, o23x2280,
    o23x2258, o23x7350, o23x7242, o23x2414, o23x7428,
   o23x2510, o23x2574, o23x7366, o23x2462, o23x7453, o23x2733, o23x7492, o23x7370, o23x2463,
   o23x7493, o23x2375, o23x7457, o23x2448, o23x2491, o23x7498, o23x2391, o23x2437, o23x2606,
   o23x7437, o23x7439, o23x7588, o23x7440, o23x2728, o23x2745, o23x7458] q23x9f2_part_0269
    q23x9f2_part_0274 q23x9f2_part_0279 q23x9f2_part_0284)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0286 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0287 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0288 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0289 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0290 : Tree := (.split [o23x2522, o23x2922, o23x1982,
    o23x7243] q23x9f2_part_0286 q23x9f2_part_0287 q23x9f2_part_0288 q23x9f2_part_0289)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0291 : Tree := (.leaf [o23x2660])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0292 : Tree := (.leaf [o23x2574,o23x7361])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0293 : Tree := (.leaf [o23x7423,o23x2574])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0294 : Tree := (.leaf [o23x7423])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0295 : Tree := (.split
    [o23x2922,o23x2280,o23x7236,o23x1982,o23x2448,o23x2606] q23x9f2_part_0291 q23x9f2_part_0292
    q23x9f2_part_0293 q23x9f2_part_0294)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0296 : Tree := (.leaf [o23x2366])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0297 : Tree := (.leaf [o23x2574,o23x2507])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0298 : Tree := (.leaf [o23x2366,o23x2574])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0299 : Tree := (.leaf [o23x2366,o23x2507])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0300 : Tree := (.split
    [o23x7423,o23x2922,o23x7424,o23x2280,o23x7236,o23x2611] q23x9f2_part_0296 q23x9f2_part_0297
    q23x9f2_part_0298 q23x9f2_part_0299)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0301 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0302 : Tree := (.split [o23x1997, o23x2411, o23x2412,
    o23x7508, o23x2414, o23x7450, o23x7451, o23x7206,
   o23x7179, o23x7254, o23x2416, o23x2369, o23x2548, o23x2002, o23x2462, o23x7593, o23x7453,
   o23x2733, o23x7492, o23x2268, o23x1979, o23x7561, o23x7465, o23x7457, o23x7559, o23x2867,
   o23x2491, o23x2437, o23x7571, o23x2072, o23x7440, o23x2728, o23x2745, o23x7458, o23x7459,
   o23x7446, o23x2432] q23x9f2_part_0290 q23x9f2_part_0295 q23x9f2_part_0300 q23x9f2_part_0301)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0303 : Tree := (.split [o23x2410, o23x7589, o23x7364,
    o23x7449, o23x2360, o23x2415, o23x7427, o23x7365,
   o23x7491, o23x2749, o23x2420, o23x7455, o23x7504, o23x7456, o23x2060, o23x2750, o23x1987,
   o23x2751, o23x2379, o23x2752, o23x7524, o23x7569, o23x7238, o23x2064, o23x2509, o23x2315,
   o23x2388, o23x7478, o23x1951, o23x7471, o23x7479, o23x2620, o23x7359, o23x2717, o23x7224,
   o23x7438, o23x7577, o23x7375, o23x2467, o23x2685, o23x2756, o23x7443] q23x9f2_part_0243
    q23x9f2_part_0264 q23x9f2_part_0285 q23x9f2_part_0302)
/-- Generated certificate helper. -/
noncomputable def q23x9f2_part_0304 : Tree := (.split [] q23x9f2_part_0052 q23x9f2_part_0137
    q23x9f2_part_0222 q23x9f2_part_0303)

/-- Generated certificate tree. -/
noncomputable def q23x9f2 : Tree := q23x9f2_part_0304
theorem okq23x9f2 : (covered 23 dirs23 (4, 1, 2) (0, 1, 0) (1, 0, 1) q23x9f2 |||
  (sunMask% [
      "2058z37/bz11/18z511/24z17/401001z18/8z14/10001a00200200cz37/4z23/11z11/2z21/2z",
      "30/100000200000000080000004z60/22z44/4z22/804z408/801z20/8z57/808z10/4z13/80az",
      "39/38z17/184000008044z38/1z21/8z215/42003z10/2a00328000000048000000003z22/4z35",
      "/48020000001000000001z14/4210000000005z22/48z186/300002000000202z30/1z101/2z35",
      "1/8z11/280000000080000000008z35/6a00000000015000000001z63/11z15/2z17/a00812000",
      "8400210800000684200004012108000210000000001000022008z12/40008z15/42z42/40208z2",
      "0/82000000002z15/400000"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
