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


/-- Subdivision tree `q23x9f0` for the tripleq23x9face0 case. -/
noncomputable def q23x9f0Part0000 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0001 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0002 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0003 : Tree := (.leaf [o23x7214])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0004 : Tree := (.split [o23x7205,
    o23x1963, o23x1964, o23x2006, o23x1966, o23x7206, o23x1973, o23x7207, o23x7208, o23x7209,
    o23x2267, o23x1975, o23x7210, o23x2133, o23x1979, o23x7211, o23x7212, o23x1993, o23x2693,
    o23x7213, o23x2723] q23x9f0Part0000 q23x9f0Part0001 q23x9f0Part0002 q23x9f0Part0003)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0005 : Tree := (.leaf [o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0008 : Tree := (.leaf [o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0009 : Tree := (.split [o23x7205, o23x1966] q23x9f0Part0005
    q23x9f0Part0006 q23x9f0Part0007 q23x9f0Part0008)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0010 : Tree := (.leaf [o23x7230, o23x1995, o23x2042])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0011 : Tree := (.leaf [o23x2076,o23x7231,o23x7232,o23x2042])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0012 : Tree := (.leaf [o23x2076,o23x7231,o23x7232,o23x2042])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0013 : Tree := (.leaf [o23x7230,o23x2076,o23x7231,o23x7233])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0014 : Tree := (.split [o23x1966, o23x2070, o23x7225,
    o23x2031, o23x7226, o23x2209, o23x7227, o23x7228,
   o23x7229] q23x9f0Part0010 q23x9f0Part0011 q23x9f0Part0012 q23x9f0Part0013)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0015 : Tree := (.leaf [o23x7205])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0016 : Tree := (.leaf [o23x2128,o23x7232])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0017 : Tree := (.leaf [o23x7205,o23x2128])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0019 : Tree := (.split [o23x1966, o23x2070, o23x2031,
    o23x7234, o23x1974, o23x7235, o23x7236, o23x2209,
   o23x2028, o23x1995, o23x7229] q23x9f0Part0015 q23x9f0Part0016 q23x9f0Part0017
    q23x9f0Part0018)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0020 : Tree := (.leaf [o23x2055, o23x7240, o23x2248,
   o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0021 : Tree := (.leaf [o23x2076,o23x7241,o23x7227])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0022 : Tree := (.leaf [o23x1966,o23x1974,o23x7227,o23x7229])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0023 : Tree := (.leaf [o23x2055,o23x7241,o23x7240])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0024 : Tree := (.split [o23x7230, o23x2070, o23x7225,
    o23x2031, o23x2267, o23x1975, o23x2000, o23x7236,
   o23x1985, o23x7237, o23x7238, o23x1995, o23x7239] q23x9f0Part0020 q23x9f0Part0021
    q23x9f0Part0022 q23x9f0Part0023)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0025 : Tree := (.split [o23x1963, o23x7215, o23x7216,
    o23x7214, o23x2006, o23x7217, o23x1970, o23x1973,
   o23x7208, o23x7218, o23x2200, o23x2010, o23x2011, o23x7210, o23x2012, o23x7219, o23x2013,
   o23x2133, o23x7220, o23x7221, o23x2019, o23x7212, o23x7222, o23x2025, o23x7223, o23x7224]
    q23x9f0Part0009 q23x9f0Part0014 q23x9f0Part0019 q23x9f0Part0024)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0026 : Tree := (.leaf [o23x1998, o23x1964, o23x1977,
    o23x7244, o23x2693, o23x7245])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0027 : Tree := (.leaf [o23x7215,o23x2005])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0028 : Tree := (.leaf [o23x2007,o23x2005])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0029 : Tree := (.leaf [o23x2263])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0030 : Tree := (.leaf [o23x7215,o23x7209])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0031 : Tree := (.split
    [o23x2128,o23x2200,o23x7210,o23x7244,o23x7246,o23x2619] q23x9f0Part0027 q23x9f0Part0028
    q23x9f0Part0029 q23x9f0Part0030)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0032 : Tree := (.leaf [o23x1998,o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0033 : Tree := (.leaf [o23x2922,o23x2263])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0034 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0035 : Tree := (.leaf [o23x1998,o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0036 : Tree := (.split
    [o23x2128,o23x2200,o23x1977,o23x7247,o23x7244,o23x7246] q23x9f0Part0032 q23x9f0Part0033
    q23x9f0Part0034 q23x9f0Part0035)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0037 : Tree := (.leaf [o23x1998,o23x2000,o23x7213])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0038 : Tree := (.leaf [o23x7214])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0039 : Tree := (.leaf [o23x7244,o23x7245])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0040 : Tree := (.leaf [o23x7214,o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0041 : Tree := (.split
    [o23x7215,o23x7209,o23x1975,o23x7210,o23x2693] q23x9f0Part0037 q23x9f0Part0038
    q23x9f0Part0039 q23x9f0Part0040)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0042 : Tree := (.split [o23x7205, o23x1963, o23x2006,
    o23x1966, o23x7242, o23x1973, o23x7207, o23x7208,
   o23x7218, o23x2267, o23x2133, o23x1979, o23x2060, o23x2021, o23x7212, o23x7222, o23x7243,
   o23x2067, o23x2253] q23x9f0Part0026 q23x9f0Part0031 q23x9f0Part0036 q23x9f0Part0041)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0043 : Tree := (.leaf [o23x7254])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0044 : Tree := (.leaf [o23x7218,o23x2013])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0045 : Tree := (.leaf [o23x1966])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0046 : Tree := (.leaf [o23x7254,o23x7218,o23x2013])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0047 : Tree := (.split [o23x7205] q23x9f0Part0043
    q23x9f0Part0044 q23x9f0Part0045 q23x9f0Part0046)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0048 : Tree := (.leaf [o23x7205])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0049 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0052 : Tree := (.split
    [o23x7230,o23x2055,o23x7218,o23x7241,o23x2013,o23x2422,o23x2040] q23x9f0Part0048
    q23x9f0Part0049 q23x9f0Part0050 q23x9f0Part0051)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0053 : Tree := (.leaf [o23x1966])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0054 : Tree := (.leaf [o23x1966])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0055 : Tree := (.leaf [o23x1966])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0056 : Tree := (.leaf [o23x2013])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0057 : Tree := (.split [o23x7205,o23x7218] q23x9f0Part0053
    q23x9f0Part0054 q23x9f0Part0055 q23x9f0Part0056)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0058 : Tree := (.leaf [o23x7205,
   o23x2332, o23x7254])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0059 : Tree := (.leaf [o23x2807])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0060 : Tree := (.leaf [o23x7205])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0061 : Tree := (.leaf [o23x7205,o23x2332,o23x2807])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0062 : Tree := (.split [o23x7230, o23x7255, o23x7218,
    o23x7241, o23x2013, o23x2422, o23x2040] q23x9f0Part0058 q23x9f0Part0059 q23x9f0Part0060
    q23x9f0Part0061)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0063 : Tree := (.split [o23x1963, o23x7215, o23x7216,
    o23x7214, o23x2006, o23x2070, o23x7217, o23x7225,
   o23x7234, o23x1970, o23x1973, o23x7209, o23x2011, o23x1975, o23x7210, o23x2012, o23x7219,
   o23x2000, o23x1980, o23x7236, o23x2136, o23x7220, o23x7240, o23x2248, o23x1985, o23x7248,
   o23x7249, o23x1993, o23x7250, o23x7251, o23x1995, o23x2025, o23x7223, o23x7252, o23x7253,
   o23x2723] q23x9f0Part0047 q23x9f0Part0052 q23x9f0Part0057 q23x9f0Part0062)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0064 : Tree := (.split [o23x7175, o23x7176, o23x7177,
    o23x1926, o23x7178, o23x1928, o23x7179,
    o23x7180, o23x7181, o23x1932, o23x1933, o23x7182, o23x7183, o23x7184, o23x7185, o23x7186,
    o23x2137, o23x1940, o23x1941, o23x7187, o23x7188, o23x7189, o23x1945, o23x1946, o23x7190,
    o23x7191, o23x7192, o23x2884, o23x7193, o23x7194, o23x7195, o23x1949, o23x1950, o23x7196,
    o23x1951, o23x1953, o23x2235, o23x7197, o23x7198, o23x2437, o23x7199, o23x1956, o23x7200,
    o23x7201, o23x1958, o23x7202, o23x1961, o23x7203, o23x7204, o23x2112] q23x9f0Part0004
    q23x9f0Part0025 q23x9f0Part0042 q23x9f0Part0063)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0065 : Tree := (.leaf [o23x1966, o23x7177, o23x2241,
   o23x1928, o23x7190, o23x7296])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0066 : Tree := (.leaf [o23x2141,o23x7297,o23x7244])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0067 : Tree := (.leaf [o23x2141,o23x1966,o23x7177,o23x2241])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0068 : Tree := (.leaf [o23x2141,o23x7177,o23x2070,o23x1928])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0069 : Tree := (.split [o23x7290, o23x2128, o23x7178,
    o23x7218, o23x7241, o23x7291, o23x2129,
   o23x7292, o23x2130, o23x2013, o23x2133, o23x2137, o23x2054, o23x2209, o23x1946, o23x7193,
   o23x7293, o23x7294, o23x7200, o23x7295, o23x2139] q23x9f0Part0065 q23x9f0Part0066
    q23x9f0Part0067 q23x9f0Part0068)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0070 : Tree := (.leaf [o23x2128,
   o23x2582, o23x2130, o23x7303, o23x2176])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0071 : Tree := (.leaf
    [o23x2829,o23x2947,o23x2163,o23x2164,o23x2130])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0072 : Tree := (.leaf [o23x2829,o23x7304,o23x2947,o23x2163])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0073 : Tree := (.leaf
    [o23x2163,o23x2164,o23x7180,o23x7303,o23x7305])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0074 : Tree := (.split [o23x2141, o23x2148, o23x7291,
    o23x7298, o23x2013, o23x7299, o23x7300, o23x2168,
   o23x2152, o23x7244, o23x2209, o23x2153, o23x7293, o23x7301, o23x7302] q23x9f0Part0070
    q23x9f0Part0071 q23x9f0Part0072 q23x9f0Part0073)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0076 : Tree := (.leaf [o23x7304,o23x2947,o23x7298,o23x2168])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0077 : Tree := (.leaf [o23x7304,o23x2947,o23x7301])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0078 : Tree := (.leaf [o23x7298,o23x7292,o23x7301,o23x2139])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0079 : Tree := (.split [o23x2141, o23x1966, o23x2148,
    o23x2241, o23x2128, o23x7297, o23x2582, o23x7291,
   o23x2130, o23x2152, o23x7306, o23x7293, o23x7295, o23x2176] q23x9f0Part0075 q23x9f0Part0076
    q23x9f0Part0077 q23x9f0Part0078)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0080 : Tree := (.leaf [o23x2174, o23x7230, o23x2128,
   o23x1932, o23x7309, o23x7202])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0081 : Tree := (.leaf
    [o23x2234,o23x2168,o23x2152,o23x2153,o23x2155,o23x7202,o23x7310])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0082 : Tree := (.leaf
    [o23x2128,o23x7291,o23x2168,o23x2152,o23x2209,o23x7301,o23x2176])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0083 : Tree := (.leaf
    [o23x2174,o23x7230,o23x2168,o23x2155,o23x7202])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0084 : Tree := (.split [o23x2141, o23x2070, o23x2148,
    o23x7290, o23x7218, o23x7292, o23x7180, o23x7307,
   o23x2013, o23x7300, o23x7303, o23x7308, o23x2139] q23x9f0Part0080 q23x9f0Part0081
    q23x9f0Part0082 q23x9f0Part0083)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0085 : Tree := (.split [o23x1964, o23x7214, o23x7175,
    o23x1924, o23x1970,
   o23x1973, o23x2200, o23x7277, o23x2010, o23x2342, o23x7278, o23x7279, o23x2011, o23x7231,
   o23x7280, o23x1933, o23x7281, o23x2244, o23x7235, o23x2016, o23x7282, o23x7183, o23x7211,
   o23x2019, o23x7283, o23x2046, o23x7227, o23x7284, o23x2885, o23x7285, o23x7222, o23x7286,
   o23x2796, o23x7287, o23x7288, o23x2191, o23x2854, o23x7289, o23x1961, o23x2227, o23x2125,
   o23x2226] q23x9f0Part0069 q23x9f0Part0074 q23x9f0Part0079 q23x9f0Part0084)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0086 : Tree := (.leaf [o23x7214, o23x2199, o23x1924,
    o23x2209])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0087 : Tree := (.leaf [o23x1924])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0088 : Tree := (.leaf [o23x7322])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0089 : Tree := (.leaf [o23x7322])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0090 : Tree := (.leaf [o23x1924])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0091 : Tree := (.split
    [o23x7214,o23x2199,o23x7291,o23x7300,o23x2209] q23x9f0Part0087 q23x9f0Part0088
    q23x9f0Part0089 q23x9f0Part0090)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0092 : Tree := (.leaf
    [o23x2201,o23x2199,o23x1924,o23x2216,o23x2209])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0093 : Tree := (.leaf [o23x7214,o23x2199,o23x1924,o23x2143])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0094 : Tree := (.split [o23x2141, o23x7215, o23x2829,
    o23x7175, o23x7311, o23x2181, o23x7312, o23x2148,
   o23x2282, o23x7313, o23x2183, o23x7314, o23x2162, o23x2947, o23x2164, o23x7277, o23x2165,
   o23x7279, o23x7315, o23x7299, o23x2168, o23x7316, o23x2046, o23x7317, o23x7305, o23x2796,
   o23x7318, o23x7319, o23x7287, o23x7320, o23x2191, o23x2192, o23x7301, o23x7321, o23x2195,
   o23x2225] q23x9f0Part0086 q23x9f0Part0091 q23x9f0Part0092 q23x9f0Part0093)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0095 : Tree := (.leaf [o23x7214, o23x7328])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0096 : Tree := (.leaf [o23x2199,o23x2821])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0097 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0098 : Tree := (.leaf [o23x7214,o23x7298,o23x2168])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0099 : Tree := (.split [o23x2201,
   o23x2148, o23x2241, o23x2200, o23x2130, o23x7285, o23x7222, o23x7327, o23x7289] q23x9f0Part0095
    q23x9f0Part0096 q23x9f0Part0097 q23x9f0Part0098)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0100 : Tree := (.leaf
    [o23x2201,o23x2199,o23x2148,o23x7314,o23x2821,o23x2162,o23x2163,o23x2168,o23x7319])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0101 : Tree := (.leaf
    [o23x2201,o23x2199,o23x2258,o23x7314,o23x2821,o23x2163,o23x2231,o23x7319])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0103 : Tree := (.leaf [o23x2199])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0104 : Tree := (.leaf [o23x2199])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0105 : Tree := (.leaf [o23x2164])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0106 : Tree := (.split [o23x2829, o23x7214, o23x7311,
    o23x7314, o23x2162, o23x2163, o23x2200, o23x2130,
   o23x2168] q23x9f0Part0102 q23x9f0Part0103 q23x9f0Part0104 q23x9f0Part0105)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0107 : Tree := (.split [o23x2141, o23x7215, o23x7175,
    o23x7304, o23x1924, o23x7312, o23x2282, o23x7323,
   o23x2242, o23x1970, o23x2947, o23x7277, o23x2010, o23x7291, o23x7278, o23x7279, o23x2219,
   o23x7211, o23x2152, o23x7244, o23x7324, o23x2019, o23x2046, o23x2209, o23x2166, o23x2189,
   o23x7286, o23x7305, o23x2796, o23x2153, o23x7325, o23x7318, o23x7287, o23x2191, o23x7306,
   o23x2854, o23x7293, o23x1961, o23x7326, o23x2195, o23x2225, o23x2226] q23x9f0Part0099
    q23x9f0Part0100 q23x9f0Part0101 q23x9f0Part0106)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0108 : Tree := (.leaf [o23x7290, o23x1970])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0109 : Tree := (.leaf [o23x2181,o23x1970,o23x2152])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0110 : Tree := (.leaf
    [o23x7311,o23x7290,o23x1970,o23x2152,o23x2226])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0111 : Tree := (.leaf [o23x7311,o23x7290,o23x2152])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0112 : Tree := (.split [o23x7175, o23x2070, o23x7211,
    o23x2326, o23x7222, o23x7250, o23x7202] q23x9f0Part0108 q23x9f0Part0109 q23x9f0Part0110
    q23x9f0Part0111)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0113 : Tree := (.leaf [o23x2829,
   o23x7175])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0114 : Tree := (.leaf [o23x2829,o23x7175])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0115 : Tree := (.leaf [o23x2829,o23x7175])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0116 : Tree := (.leaf [o23x2240,o23x7230])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0117 : Tree := (.split [o23x2181, o23x2162, o23x2165,
    o23x2809, o23x7333, o23x7316, o23x7321] q23x9f0Part0113 q23x9f0Part0114 q23x9f0Part0115
    q23x9f0Part0116)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0118 : Tree := (.leaf [o23x2829])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0119 : Tree := (.leaf [o23x2829])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0120 : Tree := (.leaf [o23x2829])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0121 : Tree := (.leaf [o23x2829])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0122 : Tree := (.split [o23x7175, o23x2181, o23x1970,
    o23x2162, o23x7211, o23x7316, o23x2191, o23x7334] q23x9f0Part0118 q23x9f0Part0119
    q23x9f0Part0120 q23x9f0Part0121)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0123 : Tree := (.leaf [o23x2174, o23x2181,
   o23x7333, o23x7336, o23x7222, o23x7250])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0124 : Tree := (.leaf [o23x2240,o23x2181,o23x7333])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0125 : Tree := (.leaf
    [o23x7175,o23x2181,o23x2070,o23x7211,o23x7222])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0126 : Tree := (.leaf
    [o23x2240,o23x2174,o23x2181,o23x7333,o23x7222])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0127 : Tree := (.split [o23x7311, o23x7230, o23x7209,
    o23x2809, o23x7335, o23x2152] q23x9f0Part0123 q23x9f0Part0124 q23x9f0Part0125
    q23x9f0Part0126)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0128 : Tree := (.split [o23x2141, o23x7215, o23x7214,
    o23x2199, o23x1924, o23x7312, o23x2148, o23x2159,
   o23x2242, o23x7314, o23x2143, o23x2164, o23x7218, o23x2200, o23x7277, o23x7298, o23x7278,
   o23x7279, o23x2013, o23x7299, o23x7329, o23x7300, o23x2234, o23x7303, o23x2168, o23x2019,
   o23x7330, o23x7286, o23x2796, o23x2155, o23x7288, o23x2235, o23x2854, o23x7331, o23x2158,
   o23x7332] q23x9f0Part0112 q23x9f0Part0117 q23x9f0Part0122 q23x9f0Part0127)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0129 : Tree := (.split [o23x7256, o23x2006, o23x7257,
    o23x2076, o23x2077, o23x7217, o23x7226, o23x2080,
   o23x7258, o23x2081, o23x7207, o23x7259, o23x7260, o23x2057, o23x7261, o23x2030, o23x7262,
   o23x2086, o23x7263, o23x7188, o23x7264, o23x7265, o23x7266, o23x7267, o23x2090, o23x2307,
   o23x7268, o23x2021, o23x7269, o23x7270, o23x7228, o23x7229, o23x7271, o23x2098, o23x2099,
   o23x7252, o23x7272, o23x2040, o23x7273, o23x7253, o23x2100, o23x2102, o23x2105, o23x7274,
   o23x7275, o23x2335, o23x7276] q23x9f0Part0085 q23x9f0Part0094 q23x9f0Part0107
    q23x9f0Part0128)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0130 : Tree := (.leaf [o23x2235, o23x7367])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0131 : Tree := (.leaf [o23x7368,o23x2735,o23x2191])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0132 : Tree := (.leaf [o23x7368,o23x2735])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0133 : Tree := (.leaf [o23x2235,o23x2191,o23x7367])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0134 : Tree := (.split [o23x7205,
   o23x2922, o23x7364, o23x7176, o23x1974, o23x7365, o23x7366, o23x7236, o23x2137, o23x2507,
   o23x2723] q23x9f0Part0130 q23x9f0Part0131 q23x9f0Part0132 q23x9f0Part0133)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0135 : Tree := (.leaf [o23x7205, o23x7364,
   o23x1974, o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0136 : Tree := (.leaf
    [o23x2922,o23x1924,o23x1974,o23x7219,o23x2212,o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0137 : Tree := (.leaf [o23x7205,o23x1974,o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0138 : Tree := (.leaf
    [o23x7364,o23x7176,o23x7219,o23x7193,o23x7376,o23x2743])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0139 : Tree := (.split [o23x7369, o23x7291, o23x2275,
    o23x2276, o23x7368, o23x7366, o23x7231, o23x2115,
   o23x7281, o23x7370, o23x2735, o23x7371, o23x2277, o23x7372, o23x2118, o23x2046, o23x7373,
   o23x2307, o23x7374, o23x2191, o23x7375, o23x2195, o23x2226] q23x9f0Part0135 q23x9f0Part0136
    q23x9f0Part0137 q23x9f0Part0138)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0140 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0144 : Tree := (.split [o23x7205, o23x2922, o23x7364,
    o23x1974, o23x7377, o23x7368, o23x7366, o23x2735,
   o23x2277, o23x2191, o23x2723] q23x9f0Part0140 q23x9f0Part0141 q23x9f0Part0142
    q23x9f0Part0143)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0145 : Tree := (.leaf [o23x7365, o23x7366,
   o23x7236, o23x2235, o23x7200])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0146 : Tree := (.leaf
    [o23x7368,o23x7366,o23x2735,o23x2277,o23x7229,o23x7375])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0147 : Tree := (.leaf
    [o23x2922,o23x7365,o23x7368,o23x7366,o23x2735,o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0148 : Tree := (.leaf
    [o23x7365,o23x7236,o23x2235,o23x2005,o23x7229,o23x7200])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0149 : Tree := (.split [o23x7205, o23x7364, o23x7176,
    o23x1974, o23x2137, o23x2191] q23x9f0Part0145 q23x9f0Part0146 q23x9f0Part0147
    q23x9f0Part0148)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0150 : Tree := (.split [o23x7175,
   o23x2258, o23x7350, o23x7177, o23x7242, o23x7323, o23x1926, o23x2128, o23x7178, o23x7208,
   o23x7181, o23x2057, o23x2133, o23x7328, o23x1979, o23x2889, o23x7351, o23x7282, o23x7183,
   o23x7185, o23x2263, o23x2060, o23x7263, o23x2136, o23x7186, o23x7220, o23x7352, o23x7353,
   o23x7354, o23x7192, o23x7212, o23x7355, o23x7222, o23x7194, o23x2320, o23x7356, o23x7246,
   o23x7243, o23x1953, o23x7357, o23x7358, o23x1995, o23x2437, o23x2619, o23x7359, o23x7360,
   o23x2321, o23x7361, o23x7295, o23x1961, o23x7362, o23x2126, o23x7363] q23x9f0Part0134
    q23x9f0Part0139 q23x9f0Part0144 q23x9f0Part0149)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0151 : Tree := (.leaf [o23x1924, o23x7183, o23x2060,
    o23x7371, o23x2619, o23x2723])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0152 : Tree := (.leaf
    [o23x1998,o23x1924,o23x2229,o23x7312,o23x7385])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0153 : Tree := (.leaf
    [o23x1998,o23x2229,o23x7312,o23x2060,o23x7371])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0154 : Tree := (.leaf
    [o23x7256,o23x1924,o23x7312,o23x7261,o23x2060,o23x7386])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0155 : Tree := (.split [o23x7242, o23x1926, o23x7178,
    o23x1974, o23x2133, o23x7328,
   o23x2293, o23x7185, o23x2277, o23x7373, o23x2325, o23x7355, o23x2320, o23x7376, o23x2296,
   o23x7375, o23x7362] q23x9f0Part0151 q23x9f0Part0152 q23x9f0Part0153 q23x9f0Part0154)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0156 : Tree := (.leaf [o23x1924, o23x7242, o23x2133,
    o23x7185])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0157 : Tree := (.leaf [o23x7215,o23x7258])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0158 : Tree := (.leaf [o23x2571,o23x7242,o23x2581,o23x2575])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0159 : Tree := (.leaf [o23x7215,o23x7258])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0160 : Tree := (.split [o23x1998, o23x2201, o23x2229,
    o23x7312, o23x2183, o23x7261, o23x7385, o23x7373,
   o23x7327] q23x9f0Part0156 q23x9f0Part0157 q23x9f0Part0158 q23x9f0Part0159)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0161 : Tree := (.leaf [o23x7185, o23x2296])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0162 : Tree := (.leaf [o23x2581,o23x7185,o23x7327])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0163 : Tree := (.leaf [o23x7387,o23x7388])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0164 : Tree := (.leaf [o23x7185])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0165 : Tree := (.split [o23x1998, o23x2201, o23x2229,
    o23x7312, o23x7242, o23x7261, o23x2133, o23x2293,
   o23x7385, o23x7373] q23x9f0Part0161 q23x9f0Part0162 q23x9f0Part0163 q23x9f0Part0164)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0166 : Tree := (.leaf [o23x7242, o23x7185, o23x7373,
    o23x7295, o23x7375])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0167 : Tree := (.leaf
    [o23x1998,o23x2201,o23x2141,o23x7257,o23x2077,o23x7373,o23x2090,o23x7327])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0168 : Tree := (.leaf
    [o23x1998,o23x2201,o23x7242,o23x7185,o23x7385,o23x7373])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0169 : Tree := (.leaf [o23x2141,o23x7257,o23x2090,o23x7389])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0170 : Tree := (.split [o23x7256, o23x1924, o23x7312,
    o23x7258, o23x7178, o23x7261, o23x2133, o23x7328,
   o23x7386, o23x2320] q23x9f0Part0166 q23x9f0Part0167 q23x9f0Part0168 q23x9f0Part0169)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0171 : Tree := (.split [o23x7175, o23x7304, o23x2258,
    o23x2076, o23x7350, o23x2282, o23x7217, o23x7323,
   o23x2170, o23x2128, o23x7369, o23x7277, o23x7378, o23x7291, o23x2275, o23x2342, o23x7278,
   o23x7181, o23x7368, o23x7231, o23x7262, o23x7379, o23x2212, o23x7263, o23x2152, o23x7324,
   o23x2118, o23x7352, o23x7380, o23x7188, o23x7381, o23x7382, o23x7383, o23x2061, o23x2307,
   o23x7222, o23x2191, o23x7229, o23x7272, o23x7360, o23x7384, o23x1961, o23x2195, o23x2279,
   o23x2224, o23x2226] q23x9f0Part0155 q23x9f0Part0160 q23x9f0Part0165 q23x9f0Part0170)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0172 : Tree := (.leaf [o23x7387, o23x7364, o23x7377])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0173 : Tree := (.leaf [o23x7387,o23x7304,o23x2275])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0174 : Tree := (.leaf [o23x7387,o23x2275,o23x7367])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0175 : Tree := (.leaf [o23x7387,o23x2275])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0176 : Tree := (.split [o23x1997, o23x7378, o23x2342,
    o23x7181,
   o23x2226] q23x9f0Part0172 q23x9f0Part0173 q23x9f0Part0174 q23x9f0Part0175)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0177 : Tree := (.leaf [o23x2280])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0178 : Tree := (.leaf [o23x2229,o23x7188])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0179 : Tree := (.leaf [o23x2280,o23x2229])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0180 : Tree := (.leaf [o23x2229,o23x7188])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0181 : Tree := (.split [o23x7387, o23x7175, o23x7304,
    o23x7312, o23x7378, o23x2275, o23x7181, o23x7385,
   o23x2152, o23x2226] q23x9f0Part0177 q23x9f0Part0178 q23x9f0Part0179 q23x9f0Part0180)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0182 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0186 : Tree := (.split [o23x7387, o23x7175, o23x2280,
    o23x7304, o23x2211, o23x7378, o23x2275, o23x7388,
   o23x2152, o23x2226] q23x9f0Part0182 q23x9f0Part0183 q23x9f0Part0184 q23x9f0Part0185)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0187 : Tree := (.leaf [o23x2280])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0188 : Tree := (.leaf [o23x7304,o23x2170,o23x7380,o23x7188])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0189 : Tree := (.leaf [o23x7387,o23x2280,o23x7304])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0190 : Tree := (.leaf [o23x7304,o23x7188])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0191 : Tree := (.split [o23x7175, o23x1926, o23x7378,
    o23x2275, o23x7181, o23x2152, o23x7353, o23x2226] q23x9f0Part0187 q23x9f0Part0188
    q23x9f0Part0189 q23x9f0Part0190)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0192 : Tree := (.split [o23x1998, o23x2258, o23x7350,
    o23x7242, o23x2282, o23x7323, o23x2128, o23x7369,
   o23x7178, o23x1974, o23x7277, o23x7291, o23x7278, o23x1933, o23x7281, o23x2133, o23x7328,
   o23x1979, o23x2889, o23x2293, o23x7351, o23x2735, o23x7185, o23x2263, o23x2060, o23x7371,
   o23x2277, o23x2212, o23x7263, o23x2046, o23x7354, o23x7373, o23x2061, o23x2307, o23x7374,
   o23x7390, o23x2309, o23x7356, o23x2310, o23x2191, o23x2296, o23x7361, o23x2723, o23x7391,
   o23x1961, o23x2195, o23x7362, o23x7392] q23x9f0Part0176 q23x9f0Part0181 q23x9f0Part0186
    q23x9f0Part0191)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0193 : Tree := (.leaf [o23x7364, o23x1974, o23x2129,
    o23x7368, o23x7354, o23x2785, o23x7246])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0194 : Tree := (.leaf [o23x2076, o23x7217, o23x7369,
    o23x7291, o23x7368, o23x7395, o23x7354, o23x7383,
   o23x2785, o23x7374, o23x7362])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0195 : Tree := (.leaf [o23x7369, o23x7291, o23x7368,
    o23x7395, o23x7354, o23x7373, o23x7383, o23x7374,
   o23x7246, o23x7359, o23x7362])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0196 : Tree := (.leaf
    [o23x2007,o23x7291,o23x2129,o23x7368,o23x2785,o23x7362])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0197 : Tree := (.split [o23x7214, o23x2258, o23x7350,
    o23x7177, o23x7242, o23x2031, o23x7323,
   o23x7208, o23x2011, o23x7328, o23x2889, o23x7184, o23x2060, o23x7393, o23x2322, o23x2137,
   o23x7220, o23x7352, o23x7188, o23x7394, o23x2046, o23x7265, o23x7193, o23x7212, o23x2235,
   o23x2437] q23x9f0Part0193 q23x9f0Part0194 q23x9f0Part0195 q23x9f0Part0196)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0198 : Tree := (.leaf [o23x7257,
   o23x7177, o23x7242, o23x2170, o23x7369, o23x2012, o23x2013, o23x7193, o23x2785])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0199 : Tree := (.leaf
    [o23x1964,o23x7256,o23x7304,o23x2166,o23x2785])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0200 : Tree := (.leaf
    [o23x7256,o23x7304,o23x7242,o23x2170,o23x7369,o23x7386,o23x2166])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0201 : Tree := (.leaf
    [o23x1964,o23x7256,o23x7304,o23x2166,o23x7284])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0202 : Tree := (.split [o23x7214, o23x2258, o23x2076,
    o23x2282, o23x7217, o23x7323, o23x7226, o23x2081,
   o23x2582, o23x7291, o23x2011, o23x7368, o23x7261, o23x7328, o23x7393, o23x2322, o23x7324,
   o23x7352, o23x7188, o23x2046, o23x7354, o23x2778, o23x7268, o23x2224] q23x9f0Part0198
    q23x9f0Part0199 q23x9f0Part0200 q23x9f0Part0201)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0203 : Tree := (.leaf [o23x7214, o23x7208, o23x2735,
    o23x7371, o23x2277, o23x2322, o23x7220, o23x7373, o23x7193,
   o23x2619])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0204 : Tree := (.leaf
    [o23x7304,o23x2076,o23x7217,o23x2170,o23x7261,o23x2322,o23x7373])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0205 : Tree := (.leaf [o23x2076, o23x7217, o23x7208,
    o23x1974, o23x2735, o23x7371, o23x2277, o23x7220,
   o23x7373, o23x2619])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0206 : Tree := (.leaf
    [o23x7214,o23x2076,o23x7217,o23x7208,o23x2011,o23x2322,o23x7373,o23x7193])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0207 : Tree := (.split [o23x2258, o23x7350, o23x7177,
    o23x7242, o23x2282, o23x7323, o23x7369, o23x7291,
   o23x7368, o23x7328, o23x7262, o23x2889, o23x2293, o23x7379, o23x2060, o23x7352, o23x7188,
   o23x7354, o23x2325, o23x7383, o23x2936, o23x7374, o23x7243, o23x7375, o23x7362] q23x9f0Part0203
    q23x9f0Part0204 q23x9f0Part0205 q23x9f0Part0206)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0208 : Tree := (.leaf [o23x7215, o23x7242, o23x7179,
    o23x7368, o23x7328])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0209 : Tree := (.leaf [o23x1964,o23x7256,o23x7368,o23x7328])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0210 : Tree := (.leaf
    [o23x2258,o23x7242,o23x7323,o23x7368,o23x7328,o23x7354,o23x7296])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0211 : Tree := (.leaf
    [o23x7215,o23x2070,o23x7179,o23x7190,o23x2139])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0212 : Tree := (.split [o23x7214, o23x7257, o23x2076,
    o23x7177, o23x7217, o23x7226, o23x2081, o23x7208,
   o23x7291, o23x2129, o23x2011, o23x1932, o23x2012, o23x2013, o23x7261, o23x2030, o23x2322,
   o23x2137, o23x7221, o23x2046, o23x7265, o23x7193, o23x2785, o23x2235, o23x7202] q23x9f0Part0208
    q23x9f0Part0209 q23x9f0Part0210 q23x9f0Part0211)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0213 : Tree := (.split [o23x7175, o23x1924, o23x1926,
    o23x2128, o23x7178, o23x7277, o23x2342, o23x7278,
   o23x7181, o23x7231, o23x7280, o23x7219, o23x7281, o23x2057, o23x2133, o23x7351, o23x7183,
   o23x7185, o23x2263, o23x7263, o23x2136, o23x7186, o23x2118, o23x7353, o23x7264, o23x7192,
   o23x7267, o23x2061, o23x2307, o23x7222, o23x2320, o23x7376, o23x2024, o23x1953, o23x7357,
   o23x2191, o23x7229, o23x7272, o23x7360, o23x2321, o23x7295, o23x1961, o23x2195, o23x2226,
   o23x2743] q23x9f0Part0197 q23x9f0Part0202 q23x9f0Part0207 q23x9f0Part0212)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0214 : Tree := (.split [o23x2006, o23x1966, o23x7337,
    o23x2241, o23x2242, o23x1970, o23x2080, o23x7297,
   o23x1928, o23x7218, o23x2200, o23x2010, o23x7259, o23x7260, o23x2130, o23x7279, o23x7338,
   o23x2131, o23x7339, o23x2244, o23x7235, o23x2016, o23x7244, o23x7340, o23x2019, o23x2247,
   o23x2248, o23x2209, o23x7227, o23x7341, o23x2089, o23x2167, o23x2251, o23x2221, o23x2021,
   o23x7286, o23x7342, o23x7343, o23x2067, o23x7287, o23x2222, o23x7197, o23x2028, o23x2099,
   o23x2042, o23x2253, o23x7289, o23x2255, o23x2256, o23x7344, o23x7345, o23x2176, o23x2335,
   o23x2227, o23x7346, o23x2257, o23x2125, o23x7347, o23x7348, o23x7349] q23x9f0Part0150
    q23x9f0Part0171 q23x9f0Part0192 q23x9f0Part0213)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0215 : Tree := (.leaf [o23x2332, o23x7402, o23x7351,
    o23x7224])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0216 : Tree := (.leaf [o23x2332,o23x1926,o23x7403])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0217 : Tree := (.leaf [o23x1926,o23x7351,o23x7224])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0218 : Tree := (.leaf [o23x2332,o23x7402,o23x7351,o23x7403])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0219 : Tree := (.split [o23x7216, o23x1970, o23x1932,
    o23x2177, o23x7401, o23x2807, o23x7223, o23x7201,
   o23x2723] q23x9f0Part0215 q23x9f0Part0216 q23x9f0Part0217 q23x9f0Part0218)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0220 : Tree := (.leaf [o23x7216, o23x2807, o23x7201])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0221 : Tree := (.leaf [o23x7216,o23x2076,o23x7406])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0222 : Tree := (.leaf [o23x7216,o23x2076,o23x7201])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0223 : Tree := (.leaf [o23x7216,o23x2076,o23x7406,o23x2807])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0224 : Tree := (.split [o23x7258, o23x2143, o23x7307,
    o23x1932, o23x7404, o23x7405, o23x7401, o23x7403,
   o23x7288] q23x9f0Part0220 q23x9f0Part0221 q23x9f0Part0222 q23x9f0Part0223)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0225 : Tree := (.leaf [o23x1970, o23x7401, o23x7223,
   o23x7224])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0226 : Tree := (.leaf
    [o23x2076,o23x2143,o23x7405,o23x7401,o23x7403])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0227 : Tree := (.leaf [o23x2076,o23x1970])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0228 : Tree := (.leaf [o23x1970,o23x2143,o23x7401,o23x7403])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0229 : Tree := (.split [o23x7216, o23x1926, o23x1932,
    o23x7201, o23x2723] q23x9f0Part0225 q23x9f0Part0226 q23x9f0Part0227 q23x9f0Part0228)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0230 : Tree := (.leaf [o23x2332,
   o23x7358, o23x7223])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0231 : Tree := (.leaf [o23x2143,o23x7307,o23x2866])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0232 : Tree := (.leaf [o23x2332,o23x2143,o23x7307,o23x1932])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0233 : Tree := (.leaf [o23x2143,o23x7307,o23x7358,o23x2866])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0234 : Tree := (.split [o23x7216, o23x2177, o23x7405,
    o23x7401, o23x7403, o23x2807, o23x7201] q23x9f0Part0230 q23x9f0Part0231 q23x9f0Part0232
    q23x9f0Part0233)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0235 : Tree := (.split [o23x1963, o23x7177, o23x2055,
    o23x7234, o23x7178, o23x2267,
   o23x7210, o23x1933, o23x7398, o23x7328, o23x2000, o23x1980, o23x7399, o23x2422, o23x7236,
   o23x1982, o23x2136, o23x2137, o23x7240, o23x7188, o23x1945, o23x7248, o23x7190, o23x2848,
   o23x7249, o23x7195, o23x2845, o23x7251, o23x7198, o23x1995, o23x7239, o23x7400, o23x7331]
    q23x9f0Part0219 q23x9f0Part0224 q23x9f0Part0229 q23x9f0Part0234)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0236 : Tree := (.leaf [o23x7233])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0237 : Tree := (.leaf [o23x2141,o23x2148,o23x7226,o23x7411])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0238 : Tree := (.leaf
    [o23x2141,o23x2148,o23x7226,o23x7290,o23x7411])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0239 : Tree := (.leaf [o23x2148,o23x7412,o23x7233])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0240 : Tree := (.split [o23x2349,
   o23x2712, o23x1980, o23x2136, o23x7240, o23x7188, o23x1945, o23x7401, o23x7309, o23x2338,
   o23x2339, o23x7400, o23x2866, o23x2270, o23x7331, o23x2762, o23x2266, o23x2354] q23x9f0Part0236
    q23x9f0Part0237 q23x9f0Part0238 q23x9f0Part0239)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0241 : Tree := (.leaf [o23x7309, o23x2339,
   o23x2343])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0242 : Tree := (.leaf
    [o23x2240,o23x7262,o23x7263,o23x2168,o23x2778,o23x2158,o23x7332])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0243 : Tree := (.leaf
    [o23x7262,o23x7263,o23x2168,o23x2158,o23x7332])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0244 : Tree := (.leaf [o23x2240,o23x7262,o23x7413,o23x2168])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0245 : Tree := (.split [o23x2141, o23x7311, o23x7312,
    o23x2148, o23x7226, o23x2080, o23x2164, o23x2809,
   o23x7335, o23x7240, o23x7188, o23x7330, o23x7411, o23x7331] q23x9f0Part0241 q23x9f0Part0242
    q23x9f0Part0243 q23x9f0Part0244)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0246 : Tree := (.leaf [o23x7175, o23x7290, o23x2129,
    o23x1933, o23x7309, o23x2339, o23x2343])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0247 : Tree := (.leaf
    [o23x7311,o23x7312,o23x1933,o23x7262,o23x7263,o23x2168,o23x7264,o23x2158,o23x7332])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0248 : Tree := (.leaf
    [o23x7175,o23x7312,o23x7290,o23x1933,o23x7262,o23x7263,o23x7309,o23x2343])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0249 : Tree := (.leaf
    [o23x2349,o23x7240,o23x7401,o23x7309,o23x2338,o23x2339,o23x2343,o23x7331])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0250 : Tree := (.split [o23x2141, o23x2148, o23x7226,
    o23x2080, o23x7414, o23x7211, o23x7188, o23x1945,
   o23x7411] q23x9f0Part0246 q23x9f0Part0247 q23x9f0Part0248 q23x9f0Part0249)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0251 : Tree := (.leaf [o23x7412, o23x1980, o23x2270])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0252 : Tree := (.leaf
    [o23x2141,o23x7311,o23x7312,o23x7226,o23x2809,o23x7411])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0253 : Tree := (.leaf [o23x2141,o23x7311,o23x7226])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0254 : Tree := (.leaf
    [o23x7311,o23x7226,o23x7415,o23x7414,o23x7412,o23x2809,o23x2270])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0255 : Tree := (.split [o23x2349, o23x2712, o23x2148,
    o23x7209, o23x7413, o23x7240, o23x1945, o23x2167,
   o23x7195, o23x7401, o23x7309, o23x2338, o23x2339, o23x2866, o23x7331, o23x2762, o23x7276,
   o23x2354] q23x9f0Part0251 q23x9f0Part0252 q23x9f0Part0253 q23x9f0Part0254)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0256 : Tree := (.split [o23x7256, o23x2199, o23x2174,
    o23x2076, o23x7258, o23x2081, o23x2149, o23x2143,
   o23x2200, o23x7259, o23x7278, o23x2276, o23x7307, o23x7398, o23x7329, o23x7261, o23x7399,
   o23x7407, o23x2218, o23x7404, o23x2019, o23x7405, o23x7374, o23x2021, o23x7285, o23x7286,
   o23x2796, o23x7408, o23x7406, o23x7409, o23x7288, o23x7410, o23x2225] q23x9f0Part0240
    q23x9f0Part0245 q23x9f0Part0250 q23x9f0Part0255)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0257 : Tree := (.leaf [o23x2055, o23x7212,
   o23x7223])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0258 : Tree := (.leaf [o23x2143,o23x7307,o23x7223])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0259 : Tree := (.leaf [o23x1970,o23x2019,o23x7212,o23x7223])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0260 : Tree := (.leaf [o23x2143,o23x7307])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0261 : Tree := (.split [o23x1963, o23x7216, o23x7177,
    o23x7398, o23x2000,
   o23x7240, o23x7190, o23x7233, o23x2845, o23x1995, o23x7201] q23x9f0Part0257 q23x9f0Part0258
    q23x9f0Part0259 q23x9f0Part0260)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0262 : Tree := (.leaf [o23x7177,
   o23x7180, o23x7404, o23x1995])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0263 : Tree := (.leaf
    [o23x2199,o23x2148,o23x7180,o23x7263,o23x7404])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0264 : Tree := (.leaf
    [o23x2148,o23x7180,o23x7281,o23x7263,o23x2226])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0265 : Tree := (.leaf [o23x2199,o23x2148,o23x7404])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0266 : Tree := (.split [o23x2141, o23x7256, o23x2174,
    o23x7226, o23x2080, o23x2081, o23x2143, o23x7414,
   o23x7307, o23x2218, o23x7264, o23x7288, o23x7308, o23x2225, o23x7417] q23x9f0Part0262
    q23x9f0Part0263 q23x9f0Part0264 q23x9f0Part0265)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0267 : Tree := (.leaf [o23x1963,
   o23x7216, o23x7398, o23x7233, o23x7212, o23x1995])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0268 : Tree := (.leaf [o23x2141,o23x7256,o23x7307,o23x7308])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0269 : Tree := (.leaf
    [o23x7337,o23x7231,o23x2046,o23x2209,o23x2099,o23x2042])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0270 : Tree := (.leaf [o23x7256,o23x7307,o23x7233,o23x7308])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0271 : Tree := (.split [o23x7177, o23x7226, o23x1970,
    o23x2081, o23x7180, o23x7281, o23x2133, o23x2086,
   o23x7263, o23x2019, o23x7264, o23x7227, o23x7190, o23x2090, o23x7193, o23x2796, o23x7287,
   o23x7288, o23x7296, o23x7275, o23x1961, o23x2227, o23x2125, o23x2226] q23x9f0Part0267
    q23x9f0Part0268 q23x9f0Part0269 q23x9f0Part0270)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0272 : Tree := (.leaf [o23x1963, o23x7216,
   o23x7401])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0273 : Tree := (.leaf
    [o23x2141,o23x7256,o23x2199,o23x7226,o23x2276])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0274 : Tree := (.leaf
    [o23x2141,o23x7256,o23x7226,o23x7180,o23x2195,o23x7417])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0275 : Tree := (.leaf
    [o23x2141,o23x7256,o23x2199,o23x2712,o23x7401,o23x2338])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0276 : Tree := (.split [o23x2174, o23x7177, o23x2081,
    o23x2143, o23x7307, o23x7418, o23x7182, o23x2177,
   o23x2175, o23x7404, o23x7240, o23x7190, o23x7233, o23x7405, o23x7409, o23x7288, o23x7308,
   o23x1995, o23x2339, o23x2270, o23x7331, o23x2266, o23x2225] q23x9f0Part0272 q23x9f0Part0273
    q23x9f0Part0274 q23x9f0Part0275)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0277 : Tree := (.split [o23x2006, o23x7175, o23x2076,
    o23x7290, o23x7258, o23x2200, o23x2129, o23x7278,
   o23x1932, o23x7210, o23x1933, o23x7261, o23x1980, o23x7399, o23x2136, o23x2137, o23x7188,
   o23x1945, o23x7191, o23x2885, o23x7286, o23x7195, o23x7309, o23x1956, o23x7411, o23x7400,
   o23x2343, o23x7289, o23x7416] q23x9f0Part0261 q23x9f0Part0266 q23x9f0Part0271
    q23x9f0Part0276)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0278 : Tree := (.leaf [o23x7216])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0279 : Tree := (.leaf [o23x7256,o23x2081])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0280 : Tree := (.leaf [o23x7216])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0281 : Tree := (.leaf [o23x7256,o23x7216])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0282 : Tree := (.split [o23x1963, o23x7255, o23x7177,
    o23x1980, o23x2422, o23x7236, o23x7248, o23x7190, o23x7421,
   o23x7249, o23x7251] q23x9f0Part0278 q23x9f0Part0279 q23x9f0Part0280 q23x9f0Part0281)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0283 : Tree := (.leaf [o23x7328, o23x2000, o23x1980,
    o23x2422, o23x7236, o23x1982,
   o23x2807])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0284 : Tree := (.leaf
    [o23x7311,o23x2148,o23x2276,o23x2809,o23x2807])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0285 : Tree := (.leaf [o23x2148,o23x7258,o23x1980,o23x7190])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0286 : Tree := (.leaf
    [o23x2809,o23x7328,o23x2000,o23x2422,o23x2858,o23x2807])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0287 : Tree := (.split [o23x7256, o23x2199, o23x2076,
    o23x2081, o23x7415, o23x7412, o23x7261, o23x7413,
   o23x2019, o23x7406] q23x9f0Part0283 q23x9f0Part0284 q23x9f0Part0285 q23x9f0Part0286)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0288 : Tree := (.leaf [o23x1963, o23x7177, o23x2055,
    o23x7258, o23x7178])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0289 : Tree := (.leaf [o23x7258,o23x7412])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0290 : Tree := (.leaf
    [o23x7177,o23x7258,o23x7178,o23x2000,o23x1982])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0291 : Tree := (.leaf
    [o23x7177,o23x2055,o23x7412,o23x2000,o23x1982,o23x2019])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0292 : Tree := (.split [o23x7256, o23x2076, o23x2081,
    o23x7415, o23x7261, o23x1980, o23x2422, o23x7190,
   o23x7233, o23x7249] q23x9f0Part0288 q23x9f0Part0289 q23x9f0Part0290 q23x9f0Part0291)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0293 : Tree := (.leaf [o23x1963, o23x7255, o23x7177])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0294 : Tree := (.leaf [o23x2076,o23x2809,o23x7261,o23x2019])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0295 : Tree := (.leaf
    [o23x2076,o23x7177,o23x2081,o23x7261,o23x2019])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0296 : Tree := (.leaf
    [o23x7255,o23x7422,o23x2809,o23x7261,o23x2019])
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0297 : Tree := (.split [o23x7256, o23x2055, o23x7415,
    o23x7412, o23x2000, o23x1980, o23x2422, o23x7236,
   o23x1982, o23x7248, o23x7190, o23x7249, o23x2807] q23x9f0Part0293 q23x9f0Part0294
    q23x9f0Part0295 q23x9f0Part0296)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0298 : Tree := (.split [o23x2349, o23x2712, o23x2174,
    o23x7234, o23x2765, o23x7209, o23x2143, o23x2200,
   o23x2267, o23x2350, o23x7278, o23x7307, o23x7398, o23x7329, o23x7399, o23x7407, o23x2137,
   o23x7419, o23x2177, o23x2175, o23x7404, o23x7240, o23x1945, o23x7405, o23x2167, o23x7195,
   o23x7401, o23x7309, o23x7408, o23x7403, o23x7420, o23x7308, o23x2518, o23x1995, o23x2338,
   o23x2339, o23x2866, o23x2270, o23x2343, o23x7331, o23x2850, o23x2762, o23x2354] q23x9f0Part0282
    q23x9f0Part0287 q23x9f0Part0292 q23x9f0Part0297)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0299 : Tree := (.split [o23x7215, o23x7214, o23x7230,
    o23x7176, o23x2070, o23x2077, o23x7217, o23x2159,
   o23x1973, o23x7207, o23x1928, o23x7218, o23x7241, o23x7260, o23x2011, o23x1975, o23x7280,
   o23x7219, o23x2013, o23x2030, o23x7396, o23x7235, o23x2016, o23x7183, o23x7220, o23x2054,
   o23x7187, o23x1946, o23x2307, o23x7268, o23x2326, o23x7222, o23x7269, o23x2235, o23x7250,
   o23x7228, o23x7271, o23x2039, o23x2040, o23x7294, o23x7200, o23x2100, o23x7202, o23x7397,
   o23x2161, o23x2139] q23x9f0Part0235 q23x9f0Part0256 q23x9f0Part0277 q23x9f0Part0298)
/-- Generated certificate helper. -/
noncomputable def q23x9f0Part0300 : Tree := (.split [] q23x9f0Part0064 q23x9f0Part0129
    q23x9f0Part0214 q23x9f0Part0299)

/-- Generated certificate tree. -/
noncomputable def q23x9f0 : Tree := q23x9f0Part0300
theorem okq23x9f0 : (covered 23 dirs23 (4, 1, 2) (1, 0, 0) (0, 1, 1) q23x9f0 |||
  (sunMask% [
      "8z10/180018z12/2z19/4z362/1800000000cz26/4z25/4c028z18/300a0000000002z32/40000",
      "018z14/80008z16/4008z117/2z28/34z157/cz37/1z23/4z22/4008z116/2061z54/2z68/8z14",
      "/8z52/1000800004z70/101080000000a4z25/36000bz26/1z36/260003z90/14z17/5z22/2000",
      "08102z13/29000000001z36/240002z25/408z96/4z28/3002z34/210900000004z21/1z47/1z1",
      "8/8z51/4z83/8z22/208z30/4z56/2z25/800820000000041z40/4z13/800820000000241z32/8",
      "20000004z64/105040000002z162/4z50/81c100000000e484z24/648248490800002000004z11",
      "7/201000002000000400000020000000001z114/8z19/8008280000000414z39/50000002z26/2",
      "20010080008z250/2000120000000030001000000804z154/2z107/20125001000920000000004",
      "8z12/200008z93/2z11/2z56/111z32/200000008z110/4420000004000000001101z30/811z10",
      "/822z20/2z12/14z32/8z15/1z156/1z101/1z276/28z20/8z84/8z306/8z102/4400009z14/40",
      "020000000002z49/380003z63/2000008z46/1c02004z14/3c082702080100800402z20/4z14/8",
      "08z26/1z207/8z40/1z50/2z34/8z43/4000008z14/400220000000022z48/200090001z65/300",
      "1z66/8002z43/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
