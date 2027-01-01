/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x2 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x2f0` for the tripleq23x2face0 case. -/
noncomputable def q23x2f0Part0000 : Tree := (.leaf [o23x1997,
    o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0001 : Tree := (.leaf [o23x1998,o23x1999,o23x2000])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0002 : Tree := (.leaf [o23x1997,o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0003 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0004 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0005 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0006 : Tree := (.leaf [o23x2005])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0007 : Tree := (.split
    [o23x2001,o23x2002,o23x2003,o23x2000,o23x2004] q23x2f0Part0003 q23x2f0Part0004
    q23x2f0Part0005 q23x2f0Part0006)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0008 : Tree := (.split [o23x1963, o23x1964, o23x1965,
    o23x1966, o23x1967, o23x1968, o23x1969, o23x1970, o23x1971,
    o23x1972, o23x1973, o23x1974, o23x1975, o23x1976, o23x1977, o23x1978, o23x1979, o23x1980,
    o23x1981, o23x1982, o23x1983, o23x1984, o23x1985, o23x1986, o23x1987, o23x1988, o23x1989,
    o23x1990, o23x1991, o23x1992, o23x1993, o23x1994, o23x1995, o23x1996] q23x2f0Part0000
    q23x2f0Part0001 q23x2f0Part0002 q23x2f0Part0007)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0009 : Tree := (.leaf [o23x2029, o23x1977])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0010 : Tree := (.leaf [o23x2029])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0011 : Tree := (.leaf [o23x2029])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0012 : Tree := (.leaf [o23x2001,o23x2030])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0013 : Tree := (.split [o23x1964, o23x1966, o23x1967,
    o23x1969, o23x1974, o23x2000,
   o23x1982, o23x1983, o23x1985, o23x1988, o23x1989, o23x1994, o23x2028, o23x1995] q23x2f0Part0009
    q23x2f0Part0010 q23x2f0Part0011 q23x2f0Part0012)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0014 : Tree := (.leaf [o23x1964, o23x1969, o23x2000,
   o23x1989, o23x2041, o23x2042, o23x2043])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0015 : Tree := (.leaf
    [o23x1964,o23x2044,o23x2045,o23x2046,o23x2047,o23x2048,o23x2042])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0016 : Tree := (.leaf [o23x2029,o23x1969,o23x2000,o23x2046])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0017 : Tree := (.leaf
    [o23x2001,o23x2049,o23x2000,o23x1989,o23x2047,o23x1995])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0018 : Tree := (.split [o23x1966, o23x2031, o23x2032,
    o23x2033, o23x2034, o23x2030, o23x2035, o23x2036,
   o23x2037, o23x2038, o23x2028, o23x2039, o23x2040] q23x2f0Part0014 q23x2f0Part0015
    q23x2f0Part0016 q23x2f0Part0017)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0019 : Tree := (.leaf [o23x2051, o23x2036])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0021 : Tree := (.leaf [o23x2051,o23x2052,o23x2053])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0022 : Tree := (.leaf [o23x1989,o23x2036])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0023 : Tree := (.split [o23x2029, o23x1966, o23x2031,
    o23x1969, o23x2032, o23x2034, o23x2050, o23x2043,
   o23x1996] q23x2f0Part0019 q23x2f0Part0020 q23x2f0Part0021 q23x2f0Part0022)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0024 : Tree := (.leaf [o23x2055, o23x1969, o23x1982,
    o23x2028])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0025 : Tree := (.leaf [o23x2056,o23x2057,o23x2028])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0026 : Tree := (.leaf [o23x1966,o23x1969,o23x1974,o23x2028])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0027 : Tree := (.leaf [o23x2055,o23x2058,o23x1982,o23x1996])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0028 : Tree := (.split [o23x2001, o23x2031, o23x2030,
    o23x2049, o23x2000, o23x2054, o23x1989, o23x1995,
   o23x2040] q23x2f0Part0024 q23x2f0Part0025 q23x2f0Part0026 q23x2f0Part0027)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0029 : Tree := (.split [o23x1963, o23x2006, o23x2007,
    o23x2008, o23x1999, o23x1970, o23x2009, o23x1973,
   o23x2010, o23x2011, o23x2003, o23x2012, o23x2013, o23x2014, o23x1980, o23x2015, o23x2016,
   o23x2017, o23x2018, o23x2019, o23x2020, o23x2021, o23x2022, o23x2023, o23x2024, o23x2025,
   o23x2026, o23x2027] q23x2f0Part0013 q23x2f0Part0018 q23x2f0Part0023 q23x2f0Part0028)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0030 : Tree := (.leaf [o23x1997, o23x1998, o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0031 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0032 : Tree := (.leaf [o23x2007,o23x2032,o23x2052])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0033 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0034 : Tree := (.leaf
    [o23x2007,o23x1971,o23x2017,o23x1988,o23x2052])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0035 : Tree := (.split [o23x2029,o23x2068,o23x2069]
    q23x2f0Part0031 q23x2f0Part0032 q23x2f0Part0033 q23x2f0Part0034)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0036 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0039 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0040 : Tree := (.split [o23x1997,o23x2029,o23x2068,o23x2069]
    q23x2f0Part0036 q23x2f0Part0037 q23x2f0Part0038 q23x2f0Part0039)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0041 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0042 : Tree := (.leaf [o23x2029])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0043 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0045 : Tree := (.split
    [o23x1964,o23x2008,o23x2009,o23x2003,o23x1977,o23x1984,o23x1988] q23x2f0Part0041
    q23x2f0Part0042 q23x2f0Part0043 q23x2f0Part0044)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0046 : Tree := (.split [o23x1963, o23x2051, o23x2006,
    o23x1966, o23x1999, o23x1967, o23x1968, o23x1969,
   o23x1970, o23x2059, o23x1973, o23x1974, o23x1979, o23x2060, o23x1986, o23x2061, o23x2062,
   o23x2021, o23x2063, o23x1994, o23x2064, o23x2022, o23x2065, o23x2066, o23x2067, o23x2028,
   o23x1995] q23x2f0Part0030 q23x2f0Part0035 q23x2f0Part0040 q23x2f0Part0045)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0047 : Tree := (.leaf [o23x1969, o23x2030, o23x2072])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0048 : Tree := (.leaf [o23x2073,o23x1969,o23x2030])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0049 : Tree := (.leaf [o23x1966,o23x1969])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0050 : Tree := (.leaf [o23x2073,o23x2030,o23x2072])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0051 : Tree := (.split [o23x2008, o23x2055, o23x1976,
   o23x1986, o23x1990] q23x2f0Part0047 q23x2f0Part0048 q23x2f0Part0049 q23x2f0Part0050)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0052 : Tree := (.leaf [o23x1969,o23x2056])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0053 : Tree := (.leaf [o23x1999,o23x2056])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0054 : Tree := (.leaf [o23x1999,o23x1969])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0055 : Tree := (.leaf [o23x2056])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0056 : Tree := (.split
    [o23x2008,o23x2055,o23x2030,o23x2054,o23x2040,o23x1996] q23x2f0Part0052 q23x2f0Part0053
    q23x2f0Part0054 q23x2f0Part0055)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0057 : Tree := (.leaf [o23x1966])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0058 : Tree := (.leaf [o23x1966,o23x2030])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0059 : Tree := (.leaf [o23x1966])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0060 : Tree := (.leaf [o23x1976,o23x2030])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0061 : Tree := (.split
    [o23x2008,o23x1969,o23x1974,o23x1986,o23x1990] q23x2f0Part0057 q23x2f0Part0058
    q23x2f0Part0059 q23x2f0Part0060)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0062 : Tree := (.leaf [o23x1976,o23x1986])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0063 : Tree := (.leaf [o23x2054])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0064 : Tree := (.leaf [o23x1976,o23x1986])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0065 : Tree := (.leaf [o23x2054])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0066 : Tree := (.split
    [o23x2008,o23x2055,o23x2056,o23x2030,o23x1990,o23x2040] q23x2f0Part0062 q23x2f0Part0063
    q23x2f0Part0064 q23x2f0Part0065)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0067 : Tree := (.split [o23x2001, o23x1963, o23x1964,
    o23x2070, o23x1970, o23x2058, o23x2011, o23x2071,
   o23x1975, o23x2003, o23x2014, o23x2049, o23x1978, o23x2000, o23x1980, o23x1982, o23x1989,
   o23x1995, o23x2025, o23x2026, o23x2027, o23x2004] q23x2f0Part0051 q23x2f0Part0056
    q23x2f0Part0061 q23x2f0Part0066)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0068 : Tree := (.split [o23x1921, o23x1922, o23x1923,
    o23x1924, o23x1925, o23x1926, o23x1927,
    o23x1928, o23x1929, o23x1930, o23x1931, o23x1932, o23x1933, o23x1934, o23x1935, o23x1936,
    o23x1937, o23x1938, o23x1939, o23x1940, o23x1941, o23x1942, o23x1943, o23x1944, o23x1945,
    o23x1946, o23x1947, o23x1948, o23x1949, o23x1950, o23x1951, o23x1952, o23x1953, o23x1954,
    o23x1955, o23x1956, o23x1957, o23x1958, o23x1959, o23x1960, o23x1961, o23x1962]
    q23x2f0Part0008 q23x2f0Part0029 q23x2f0Part0046 q23x2f0Part0067)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0069 : Tree := (.leaf [o23x1921, o23x1966, o23x2003,
    o23x1980, o23x2140])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0070 : Tree := (.leaf
    [o23x2141,o23x2142,o23x2143,o23x2144,o23x2140,o23x2145])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0071 : Tree := (.leaf [o23x2141,o23x1921,o23x1966])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0072 : Tree := (.leaf
    [o23x2141,o23x2146,o23x2143,o23x2140,o23x2145])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0073 : Tree := (.split [o23x1999, o23x2128, o23x2009,
   o23x2129, o23x2130, o23x2013, o23x1935, o23x2131, o23x2132, o23x2133, o23x1936, o23x2134,
   o23x2135, o23x2136, o23x2137, o23x1944, o23x1946, o23x2138, o23x2022, o23x2028, o23x2048,
   o23x2042, o23x2139] q23x2f0Part0069 q23x2f0Part0070 q23x2f0Part0071 q23x2f0Part0072)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0074 : Tree := (.leaf [o23x2159, o23x2128, o23x2160,
    o23x2130, o23x1935, o23x2131, o23x2138,
   o23x2022, o23x2161])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0075 : Tree := (.leaf
    [o23x2159,o23x2162,o23x2163,o23x2164,o23x2165,o23x2130,o23x2138])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0076 : Tree := (.leaf [o23x2128, o23x2160, o23x2163,
    o23x2165, o23x2130, o23x2131, o23x2166, o23x2022,
   o23x2028, o23x2042])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0077 : Tree := (.leaf
    [o23x2159,o23x2163,o23x2164,o23x2165,o23x1935,o23x2138,o23x2022,o23x2161])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0078 : Tree := (.split [o23x2141, o23x2147, o23x2148,
    o23x2142, o23x2149, o23x2143, o23x2150, o23x2013,
   o23x2151, o23x2152, o23x2144, o23x2153, o23x2154, o23x2155, o23x2156, o23x2157, o23x2048,
   o23x2158] q23x2f0Part0074 q23x2f0Part0075 q23x2f0Part0076 q23x2f0Part0077)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0079 : Tree := (.leaf [o23x1921, o23x2013, o23x1935,
    o23x2133])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0080 : Tree := (.leaf
    [o23x2149,o23x2143,o23x2168,o23x2140,o23x2157,o23x2169])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0081 : Tree := (.leaf [o23x1921,o23x2170,o23x2171,o23x2133])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0082 : Tree := (.leaf
    [o23x2149,o23x2143,o23x2013,o23x1935,o23x2136,o23x2144,o23x2172,o23x2140])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0083 : Tree := (.split [o23x2141, o23x1966, o23x2147,
    o23x2148, o23x2142, o23x2128, o23x2160, o23x2130,
   o23x2131, o23x2132, o23x2135, o23x2152, o23x2166, o23x2167, o23x2138, o23x2145, o23x2028,
   o23x2048, o23x2042] q23x2f0Part0079 q23x2f0Part0080 q23x2f0Part0081 q23x2f0Part0082)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0084 : Tree := (.leaf [o23x2146, o23x2174, o23x2128,
    o23x2136, o23x2175,
   o23x2028])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0085 : Tree := (.leaf
    [o23x2152,o23x2175,o23x2041,o23x2153,o23x2156,o23x2157,o23x2158])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0086 : Tree := (.leaf [o23x2128, o23x2130, o23x2152,
    o23x2137, o23x2156, o23x2028, o23x2157, o23x2042,
   o23x2158, o23x2176])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0087 : Tree := (.leaf
    [o23x2174,o23x2129,o23x2137,o23x2177,o23x2175,o23x2041,o23x2178,o23x2158])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0088 : Tree := (.split [o23x2141, o23x2070, o23x2148,
    o23x2142, o23x2159, o23x2149, o23x2143, o23x2013,
   o23x1935, o23x2135, o23x2151, o23x2144, o23x2138, o23x2022, o23x2140, o23x2025, o23x1956,
   o23x2173, o23x2048, o23x2161] q23x2f0Part0084 q23x2f0Part0085 q23x2f0Part0086
    q23x2f0Part0087)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0089 : Tree := (.split [o23x1964, o23x1924, o23x2008,
    o23x1970, o23x1926, o23x1973, o23x2010, o23x2113, o23x2114,
   o23x2011, o23x2115, o23x1933, o23x2034, o23x2014, o23x2116, o23x2016, o23x2117, o23x2118,
   o23x2046, o23x2119, o23x2024, o23x2038, o23x1954, o23x2120, o23x2121, o23x2122, o23x1961,
   o23x2123, o23x2124, o23x2125, o23x2126, o23x2127] q23x2f0Part0073 q23x2f0Part0078
    q23x2f0Part0083 q23x2f0Part0088)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0090 : Tree := (.leaf [o23x2025])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0091 : Tree := (.leaf [o23x2201,o23x2202])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0092 : Tree := (.leaf [o23x2201,o23x2202])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0093 : Tree := (.leaf [o23x2203,o23x2025])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0094 : Tree := (.split [o23x1964, o23x2199,
   o23x1924, o23x2200, o23x2113, o23x2011, o23x1933, o23x2156, o23x1961] q23x2f0Part0090
    q23x2f0Part0091 q23x2f0Part0092 q23x2f0Part0093)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0095 : Tree := (.leaf [o23x1964, o23x2011])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0096 : Tree := (.leaf [o23x2211,o23x2212])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0097 : Tree := (.leaf [o23x2211,o23x2011])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0098 : Tree := (.leaf [o23x2213,o23x2011])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0099 : Tree := (.split [o23x2201, o23x2199, o23x2204,
    o23x2205, o23x2203, o23x2206, o23x2200, o23x2113,
   o23x2207, o23x2208, o23x2209, o23x2050, o23x2202, o23x2210] q23x2f0Part0095 q23x2f0Part0096
    q23x2f0Part0097 q23x2f0Part0098)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0100 : Tree := (.leaf [o23x1964, o23x2215, o23x2156])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0101 : Tree := (.leaf [o23x2215,o23x2203])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0102 : Tree := (.leaf [o23x2215,o23x2156])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0103 : Tree := (.leaf [o23x1964,o23x2207])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0104 : Tree := (.split [o23x2201, o23x2199, o23x2204,
    o23x2205, o23x2211, o23x2011, o23x2208, o23x2214,
   o23x2202, o23x2210] q23x2f0Part0100 q23x2f0Part0101 q23x2f0Part0102 q23x2f0Part0103)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0107 : Tree := (.leaf [o23x2154])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0108 : Tree := (.leaf [o23x2218])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0109 : Tree := (.split
    [o23x2213,o23x1964,o23x2203,o23x2216,o23x2113,o23x2011,o23x2207,o23x2217] q23x2f0Part0105
    q23x2f0Part0106 q23x2f0Part0107 q23x2f0Part0108)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0110 : Tree := (.split [o23x2179, o23x2180, o23x2147,
    o23x2181, o23x2148, o23x2142, o23x2182, o23x2183,
   o23x2162, o23x2149, o23x2164, o23x2165, o23x2114, o23x2150, o23x2184, o23x2017, o23x2185,
   o23x2186, o23x2117, o23x2151, o23x2152, o23x2144, o23x2187, o23x2046, o23x2188, o23x2189,
   o23x2153, o23x2155, o23x2190, o23x2191, o23x2192, o23x2048, o23x2193, o23x2121, o23x2158,
   o23x2194, o23x2169, o23x2195, o23x2196, o23x2197, o23x2198] q23x2f0Part0094 q23x2f0Part0099
    q23x2f0Part0104 q23x2f0Part0109)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0111 : Tree := (.leaf [o23x2029])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0112 : Tree := (.leaf [o23x2199,o23x2215,o23x2162,o23x2165])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0113 : Tree := (.leaf [o23x1998,o23x2215])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0114 : Tree := (.leaf [o23x2163,o23x2168,o23x2228])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0115 : Tree := (.split [o23x2201, o23x1964, o23x2008,
    o23x2148,
   o23x2170, o23x2128, o23x2160, o23x2130, o23x2167, o23x2062, o23x2028, o23x2042, o23x2227]
    q23x2f0Part0111 q23x2f0Part0112 q23x2f0Part0113 q23x2f0Part0114)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0116 : Tree := (.leaf [o23x1964,
   o23x2160, o23x2011])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0117 : Tree := (.leaf [o23x2181,o23x2042])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0118 : Tree := (.leaf [o23x2229,o23x2230])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0119 : Tree := (.leaf [o23x1964,o23x2181,o23x2011])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0120 : Tree := (.split [o23x2201, o23x2199, o23x2215,
    o23x2211, o23x2148, o23x2162, o23x2216, o23x2163,
   o23x2165, o23x2132, o23x2184, o23x2017, o23x2168, o23x2202, o23x2210] q23x2f0Part0116
    q23x2f0Part0117 q23x2f0Part0118 q23x2f0Part0119)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0121 : Tree := (.leaf [o23x1998, o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0122 : Tree := (.leaf [o23x1998,o23x2184])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0123 : Tree := (.leaf [o23x1998,o23x2232])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0124 : Tree := (.leaf [o23x1964,o23x2062])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0125 : Tree := (.split [o23x2201, o23x2199, o23x2215,
    o23x2229, o23x2211, o23x2128, o23x2160, o23x2162,
   o23x2163, o23x2165, o23x2130, o23x2132, o23x2231, o23x2176] q23x2f0Part0121 q23x2f0Part0122
    q23x2f0Part0123 q23x2f0Part0124)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0126 : Tree := (.leaf [o23x1966, o23x2211,
   o23x2128, o23x2160, o23x2228, o23x2028])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0127 : Tree := (.leaf [o23x2201,o23x2199,o23x2215,o23x2202])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0128 : Tree := (.leaf
    [o23x2201,o23x2199,o23x2215,o23x2128,o23x2160])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0129 : Tree := (.leaf [o23x2211,o23x2164])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0130 : Tree := (.split [o23x1964, o23x2148, o23x2162,
    o23x2163, o23x2200, o23x2165, o23x2130, o23x2113,
   o23x2011, o23x2150, o23x2168, o23x2144, o23x2155, o23x2169] q23x2f0Part0126 q23x2f0Part0127
    q23x2f0Part0128 q23x2f0Part0129)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0131 : Tree := (.split [o23x2141, o23x2180, o23x2147,
    o23x1924, o23x1999, o23x2142, o23x1970, o23x1927,
   o23x2149, o23x2171, o23x2010, o23x2114, o23x1933, o23x2219, o23x2208, o23x2185, o23x2152,
   o23x2118, o23x2046, o23x2050, o23x2166, o23x2220, o23x2221, o23x2189, o23x2153, o23x2154,
   o23x2156, o23x2145, o23x2222, o23x2048, o23x2223, o23x2121, o23x2122, o23x2158, o23x1961,
   o23x2195, o23x2224, o23x2225, o23x2226] q23x2f0Part0115 q23x2f0Part0120 q23x2f0Part0125
    q23x2f0Part0130)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0132 : Tree := (.leaf [o23x2174, o23x2046, o23x2022,
    o23x2178])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0133 : Tree := (.leaf
    [o23x2213,o23x1968,o23x2186,o23x2152,o23x2046,o23x2238])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0134 : Tree := (.leaf
    [o23x2165,o23x2186,o23x2152,o23x2046,o23x2153,o23x2022,o23x2156,o23x2048])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0135 : Tree := (.leaf
    [o23x2213,o23x2174,o23x2152,o23x1983,o23x2022])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0136 : Tree := (.split [o23x2008,
   o23x2070, o23x2218, o23x2237, o23x2161] q23x2f0Part0132 q23x2f0Part0133 q23x2f0Part0134
    q23x2f0Part0135)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0137 : Tree := (.leaf [o23x2008])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0139 : Tree := (.leaf [o23x1927])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0140 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0141 : Tree := (.split
    [o23x2213,o23x2203,o23x2059,o23x2162,o23x2239,o23x2186,o23x2046] q23x2f0Part0137
    q23x2f0Part0138 q23x2f0Part0139 q23x2f0Part0140)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0142 : Tree := (.leaf [o23x2237])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0145 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0146 : Tree := (.split [o23x2181, o23x2059, o23x1927,
    o23x2162, o23x2165, o23x2186, o23x2152, o23x2046,
   o23x2153, o23x2156, o23x2048, o23x2161] q23x2f0Part0142 q23x2f0Part0143 q23x2f0Part0144
    q23x2f0Part0145)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0147 : Tree := (.leaf [o23x2070])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0148 : Tree := (.leaf [o23x2240,o23x2046])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0149 : Tree := (.leaf [o23x2070,o23x2046])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0150 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0151 : Tree := (.split [o23x2213, o23x2008, o23x1968,
    o23x2239, o23x2152, o23x2218, o23x1983, o23x2238] q23x2f0Part0147 q23x2f0Part0148
    q23x2f0Part0149 q23x2f0Part0150)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0152 : Tree := (.split [o23x2141, o23x1964, o23x2199,
    o23x1924, o23x2148, o23x2142, o23x2159, o23x2149,
   o23x2143, o23x2164, o23x2200, o23x2113, o23x2114, o23x2011, o23x2034, o23x2013, o23x1934,
   o23x2233, o23x1978, o23x2234, o23x2117, o23x2151, o23x2138, o23x2041, o23x2155, o23x2024,
   o23x2235, o23x2025, o23x2173, o23x2121, o23x2158, o23x2236, o23x2127] q23x2f0Part0136
    q23x2f0Part0141 q23x2f0Part0146 q23x2f0Part0151)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0153 : Tree := (.split [o23x2074, o23x2006, o23x2075,
    o23x2076, o23x2077, o23x2078, o23x2079, o23x1925,
   o23x2080, o23x2044, o23x2081, o23x2082, o23x2056, o23x2083, o23x2084, o23x1931, o23x1975,
   o23x2033, o23x2085, o23x2057, o23x2030, o23x2086, o23x2045, o23x2087, o23x2047, o23x2088,
   o23x1947, o23x2089, o23x2090, o23x2091, o23x2021, o23x2092, o23x2093, o23x2094, o23x2095,
   o23x2096, o23x2097, o23x2098, o23x2099, o23x2100, o23x2101, o23x2102, o23x2103, o23x2104,
   o23x2105, o23x2106, o23x2107, o23x2108, o23x2109, o23x2110, o23x2111, o23x2112] q23x2f0Part0089
    q23x2f0Part0110 q23x2f0Part0131 q23x2f0Part0152)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0154 : Tree := (.leaf [o23x2272])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0155 : Tree := (.leaf [o23x1922,o23x2048])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0156 : Tree := (.leaf [o23x2272,o23x2048])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0157 : Tree := (.leaf [o23x1922])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0158 : Tree := (.split [o23x1997, o23x1924,
   o23x2267, o23x2268, o23x2269, o23x2208, o23x2270, o23x2271] q23x2f0Part0154 q23x2f0Part0155
    q23x2f0Part0156 q23x2f0Part0157)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0159 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0160 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0161 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0162 : Tree := (.leaf [o23x1941])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0163 : Tree := (.split [o23x2273, o23x2274, o23x2275,
    o23x2232, o23x2276, o23x2208, o23x2277, o23x2046,
   o23x1948, o23x2048, o23x2278, o23x2279] q23x2f0Part0159 q23x2f0Part0160 q23x2f0Part0161
    q23x2f0Part0162)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0164 : Tree := (.leaf [o23x2272])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0165 : Tree := (.leaf [o23x2275])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0166 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0167 : Tree := (.leaf [o23x1922])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0168 : Tree := (.split
    [o23x1997,o23x2280,o23x2232,o23x2276,o23x2268,o23x2277,o23x2048] q23x2f0Part0164
    q23x2f0Part0165 q23x2f0Part0166 q23x2f0Part0167)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0169 : Tree := (.leaf [o23x1997, o23x1967, o23x2208,
   o23x2270, o23x1960])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0170 : Tree := (.leaf
    [o23x2274,o23x2208,o23x2277,o23x2046,o23x2048,o23x1960,o23x2278,o23x2279])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0171 : Tree := (.leaf
    [o23x1997,o23x2267,o23x2276,o23x2208,o23x2048,o23x2271])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0172 : Tree := (.leaf [o23x1967,o23x1986,o23x2048,o23x1960])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0173 : Tree := (.split [o23x1922, o23x1924, o23x2269,
    o23x1941, o23x1948] q23x2f0Part0169 q23x2f0Part0170 q23x2f0Part0171 q23x2f0Part0172)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0174 : Tree := (.split [o23x2029, o23x1921, o23x2051,
    o23x2068, o23x2258, o23x2008, o23x2079, o23x2259, o23x1969,
   o23x1926, o23x2128, o23x1929, o23x2260, o23x2261, o23x1935, o23x2057, o23x2262, o23x1979,
   o23x1938, o23x2263, o23x2060, o23x2264, o23x1942, o23x2052, o23x2061, o23x2053, o23x2066,
   o23x1953, o23x1958, o23x2265, o23x2123, o23x2266, o23x1962] q23x2f0Part0158 q23x2f0Part0163
    q23x2f0Part0168 q23x2f0Part0173)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0175 : Tree := (.leaf [o23x2204, o23x2259])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0176 : Tree := (.leaf
    [o23x2297,o23x2051,o23x2229,o23x2114,o23x2298])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0177 : Tree := (.leaf [o23x2297,o23x2051,o23x2229,o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0178 : Tree := (.leaf
    [o23x2074,o23x2204,o23x2114,o23x2298,o23x2047,o23x2210])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0179 : Tree := (.split [o23x1921, o23x2068, o23x2274,
    o23x2079,
   o23x2292, o23x1926, o23x2044, o23x2232, o23x2293, o23x1938, o23x2294, o23x2295, o23x2296,
   o23x2265] q23x2f0Part0175 q23x2f0Part0176 q23x2f0Part0177 q23x2f0Part0178)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0180 : Tree := (.leaf [o23x1921, o23x2126])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0181 : Tree := (.leaf [o23x2179,o23x2162])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0182 : Tree := (.leaf [o23x2179,o23x2302])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0183 : Tree := (.leaf [o23x2179,o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0184 : Tree := (.split [o23x2201, o23x2051, o23x2204,
    o23x2215, o23x2229, o23x2274, o23x2079, o23x2044,
   o23x2232, o23x2114, o23x2298, o23x2300, o23x2086, o23x2301] q23x2f0Part0180 q23x2f0Part0181
    q23x2f0Part0182 q23x2f0Part0183)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0185 : Tree := (.leaf [o23x1921,
   o23x2273, o23x1938])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0186 : Tree := (.leaf [o23x2215,o23x2304])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0187 : Tree := (.leaf [o23x2273,o23x2045])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0188 : Tree := (.leaf [o23x1921,o23x2298,o23x1938])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0189 : Tree := (.split [o23x2201, o23x2051, o23x2204,
    o23x2068, o23x2229, o23x2274, o23x2292, o23x2303,
   o23x2232, o23x2086, o23x2294, o23x2136, o23x2302, o23x2228, o23x2299] q23x2f0Part0185
    q23x2f0Part0186 q23x2f0Part0187 q23x2f0Part0188)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0190 : Tree := (.leaf [o23x2292, o23x2294, o23x2210])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0191 : Tree := (.leaf [o23x2179,o23x2229])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0192 : Tree := (.leaf [o23x2051,o23x2229,o23x2274,o23x2232])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0193 : Tree := (.leaf [o23x2141])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0194 : Tree := (.split [o23x2297, o23x1921, o23x2068,
    o23x1924, o23x2044, o23x2171, o23x2114, o23x2298,
   o23x2045, o23x2047, o23x2094, o23x2103, o23x2126] q23x2f0Part0190 q23x2f0Part0191
    q23x2f0Part0192 q23x2f0Part0193)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0195 : Tree := (.split [o23x2029, o23x2281, o23x2258,
    o23x2076, o23x2008, o23x2282, o23x2078, o23x2170,
   o23x2128, o23x2056, o23x2260, o23x2275, o23x2283, o23x2014, o23x2208, o23x2212, o23x2152,
   o23x2284, o23x2046, o23x2050, o23x2061, o23x2053, o23x2285, o23x2038, o23x2066, o23x2286,
   o23x2145, o23x2048, o23x2120, o23x2287, o23x2288, o23x2122, o23x2289, o23x2278, o23x2279,
   o23x2108, o23x2290, o23x2110, o23x2291] q23x2f0Part0179 q23x2f0Part0184 q23x2f0Part0189
    q23x2f0Part0194)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0196 : Tree := (.leaf [o23x2269])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0197 : Tree := (.leaf [o23x2289])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0198 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0200 : Tree := (.split [o23x1997, o23x1921,
   o23x2280, o23x1926, o23x2303, o23x2314, o23x1938, o23x2315] q23x2f0Part0196 q23x2f0Part0197
    q23x2f0Part0198 q23x2f0Part0199)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0201 : Tree := (.leaf [o23x1921, o23x2314])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0202 : Tree := (.leaf [o23x2229,o23x2279])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0203 : Tree := (.leaf [o23x2280,o23x2229])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0204 : Tree := (.leaf [o23x1921,o23x2229,o23x2279])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0205 : Tree := (.split [o23x2297, o23x2051, o23x2204,
    o23x2008, o23x2211, o23x1938, o23x2316, o23x2152,
   o23x2228, o23x2299] q23x2f0Part0201 q23x2f0Part0202 q23x2f0Part0203 q23x2f0Part0204)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0206 : Tree := (.leaf [o23x1997, o23x1938])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0207 : Tree := (.leaf [o23x2204,o23x1938])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0208 : Tree := (.leaf [o23x2204,o23x2185])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0209 : Tree := (.leaf [o23x1921,o23x1938])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0210 : Tree := (.split [o23x2297, o23x2051, o23x2280,
    o23x2317, o23x2211, o23x2079, o23x2318, o23x1926,
   o23x2314, o23x2152, o23x2228, o23x2315, o23x2319, o23x2122] q23x2f0Part0206 q23x2f0Part0207
    q23x2f0Part0208 q23x2f0Part0209)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0211 : Tree := (.leaf [o23x2280, o23x1942])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0212 : Tree := (.leaf [o23x2297,o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0213 : Tree := (.leaf [o23x2297,o23x2315])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0214 : Tree := (.leaf [o23x1942])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0215 : Tree := (.split [o23x1921, o23x2051, o23x2008,
    o23x2079, o23x1926, o23x2014, o23x1938, o23x2038,
   o23x2279] q23x2f0Part0211 q23x2f0Part0212 q23x2f0Part0213 q23x2f0Part0214)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0216 : Tree := (.split [o23x1998, o23x2281, o23x2068,
    o23x2258, o23x2273, o23x2282, o23x2274, o23x2259,
   o23x2128, o23x1974, o23x2260, o23x2232, o23x2305, o23x2293, o23x2208, o23x2263, o23x2060,
   o23x2277, o23x2212, o23x2136, o23x2302, o23x2046, o23x2306, o23x2061, o23x2307, o23x2308,
   o23x2309, o23x2295, o23x2053, o23x2285, o23x2310, o23x2191, o23x2311, o23x2048, o23x2312,
   o23x2296, o23x2265, o23x2278, o23x2313, o23x2290, o23x2197] q23x2f0Part0200 q23x2f0Part0205
    q23x2f0Part0210 q23x2f0Part0215)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0217 : Tree := (.leaf [o23x1967, o23x2009, o23x2324,
    o23x1986, o23x2053, o23x2043, o23x1996, o23x2266])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0218 : Tree := (.leaf [o23x2044, o23x2114, o23x2208,
    o23x2324, o23x2045, o23x2325, o23x2047, o23x2053,
   o23x2301, o23x2279])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0219 : Tree := (.leaf
    [o23x2208,o23x2325,o23x2053,o23x2043,o23x2278,o23x2279,o23x2266])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0220 : Tree := (.leaf
    [o23x2007,o23x1967,o23x2114,o23x2017,o23x2047,o23x2043])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0221 : Tree := (.split [o23x2029, o23x2068,
   o23x1922, o23x2258, o23x1969, o23x1929, o23x2260, o23x2013, o23x1935, o23x2060, o23x2322,
   o23x2018, o23x1942, o23x2046, o23x2052, o23x1948, o23x2296, o23x1958, o23x2323, o23x1960]
    q23x2f0Part0217 q23x2f0Part0218 q23x2f0Part0219 q23x2f0Part0220)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0222 : Tree := (.leaf [o23x1969, o23x2260, o23x2013,
    o23x1935, o23x2017, o23x2325,
   o23x2296, o23x2323])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0223 : Tree := (.leaf [o23x1964,o23x2170,o23x2171,o23x2035])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0224 : Tree := (.leaf
    [o23x1969,o23x2260,o23x2294,o23x2325,o23x2295,o23x2323])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0225 : Tree := (.leaf [o23x1964,o23x2013,o23x1935,o23x2035])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0226 : Tree := (.split [o23x2029, o23x2074, o23x2068,
    o23x2258, o23x2282, o23x2044, o23x2114, o23x2298,
   o23x2085, o23x2086, o23x2208, o23x2322, o23x2045, o23x2046, o23x2047, o23x1958, o23x2103,
   o23x2288, o23x2291] q23x2f0Part0222 q23x2f0Part0223 q23x2f0Part0224 q23x2f0Part0225)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0227 : Tree := (.leaf [o23x2274, o23x2259, o23x2292,
    o23x1929, o23x2013, o23x1948, o23x1958,
   o23x1960])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0228 : Tree := (.leaf
    [o23x2274,o23x2292,o23x2044,o23x2114,o23x2298,o23x2085,o23x2045,o23x2047,o23x2288])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0229 : Tree := (.leaf
    [o23x2274,o23x2259,o23x2292,o23x2044,o23x1929,o23x2232,o23x1958])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0230 : Tree := (.leaf [o23x2044, o23x1929, o23x2114,
    o23x2298, o23x2085, o23x2013, o23x1942, o23x2047,
   o23x1948, o23x1958])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0231 : Tree := (.split [o23x2029, o23x2068, o23x2258,
    o23x2282, o23x1969, o23x2260, o23x1935, o23x2293,
   o23x2208, o23x2060, o23x2046, o23x2325, o23x2053, o23x2296, o23x2289, o23x2265, o23x2278,
   o23x2279] q23x2f0Part0227 q23x2f0Part0228 q23x2f0Part0229 q23x2f0Part0230)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0232 : Tree := (.leaf [o23x2029, o23x2007,
   o23x1969, o23x2323, o23x2224])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0233 : Tree := (.leaf [o23x2029,o23x1964,o23x2074])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0234 : Tree := (.leaf
    [o23x2029,o23x2258,o23x1969,o23x2296,o23x2323,o23x2224])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0235 : Tree := (.leaf
    [o23x1964,o23x2074,o23x2003,o23x1980,o23x2323])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0236 : Tree := (.split [o23x2076, o23x2044, o23x2009,
    o23x2129, o23x2114, o23x2012, o23x2085, o23x2013,
   o23x1935, o23x2030, o23x2086, o23x2035, o23x2324, o23x2017, o23x2322, o23x1942, o23x2045,
   o23x2046, o23x2047, o23x1952, o23x1954, o23x2040, o23x1958] q23x2f0Part0232 q23x2f0Part0233
    q23x2f0Part0234 q23x2f0Part0235)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0237 : Tree := (.split [o23x1921, o23x1924, o23x2008,
    o23x2078, o23x1926, o23x2128, o23x2056, o23x1930,
   o23x2113, o23x1931, o23x2115, o23x1933, o23x2014, o23x2057, o23x2116, o23x1938, o23x2263,
   o23x2118, o23x1946, o23x2050, o23x2061, o23x2062, o23x2092, o23x2320, o23x2024, o23x2038,
   o23x2286, o23x2048, o23x2120, o23x2321, o23x1961, o23x2123] q23x2f0Part0221 q23x2f0Part0226
    q23x2f0Part0231 q23x2f0Part0236)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0238 : Tree := (.split [o23x2006, o23x1966, o23x2075,
    o23x1923, o23x1999, o23x2241, o23x2242, o23x1970,
   o23x2080, o23x1928, o23x2200, o23x2010, o23x2243, o23x2130, o23x2084, o23x2034, o23x2131,
   o23x2132, o23x1936, o23x2244, o23x1937, o23x2016, o23x2245, o23x2019, o23x2246, o23x2247,
   o23x2248, o23x2087, o23x2249, o23x2089, o23x2250, o23x2167, o23x2251, o23x2221, o23x2021,
   o23x2063, o23x1950, o23x2252, o23x2067, o23x2222, o23x2028, o23x2099, o23x2042, o23x2253,
   o23x2254, o23x2104, o23x2255, o23x2256, o23x2227, o23x2257, o23x2125, o23x2109] q23x2f0Part0174
    q23x2f0Part0195 q23x2f0Part0216 q23x2f0Part0237)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0239 : Tree := (.leaf [o23x1955])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0240 : Tree := (.leaf [o23x2331,o23x2178])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0241 : Tree := (.leaf [o23x1955])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0242 : Tree := (.leaf [o23x2331,o23x2178])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0243 : Tree := (.split [o23x1924, o23x1970, o23x2058,
    o23x1936, o23x2177,
   o23x1944] q23x2f0Part0239 q23x2f0Part0240 q23x2f0Part0241 q23x2f0Part0242)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0244 : Tree := (.leaf [o23x2331,o23x1936])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0245 : Tree := (.leaf [o23x2074])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0246 : Tree := (.leaf [o23x2074,o23x1936])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0247 : Tree := (.leaf [o23x2074])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0248 : Tree := (.split
    [o23x1924,o23x2182,o23x2143,o23x2177,o23x2178] q23x2f0Part0244 q23x2f0Part0245
    q23x2f0Part0246 q23x2f0Part0247)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0249 : Tree := (.leaf [o23x1970])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0250 : Tree := (.leaf [o23x2076,o23x2143])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0251 : Tree := (.leaf [o23x2076,o23x1970])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0252 : Tree := (.leaf [o23x1970,o23x2143])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0253 : Tree := (.split
    [o23x1924,o23x2182,o23x1936,o23x2177,o23x1944,o23x1955] q23x2f0Part0249 q23x2f0Part0250
    q23x2f0Part0251 q23x2f0Part0252)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0254 : Tree := (.leaf [o23x2332,o23x1936,o23x2333])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0255 : Tree := (.leaf [o23x2074,o23x2143])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0256 : Tree := (.leaf [o23x2332,o23x2143,o23x1936])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0257 : Tree := (.leaf [o23x2143,o23x1936,o23x2333])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0258 : Tree := (.split
    [o23x1924,o23x2182,o23x2331,o23x2177,o23x2178] q23x2f0Part0254 q23x2f0Part0255
    q23x2f0Part0256 q23x2f0Part0257)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0259 : Tree := (.split [o23x2001,
   o23x1963, o23x1921, o23x1922, o23x2055, o23x2056, o23x2071, o23x2003, o23x1933, o23x2262,
   o23x2049, o23x2000, o23x1980, o23x1937, o23x1938, o23x1982, o23x2330, o23x1940, o23x1942,
   o23x1945, o23x1989, o23x1995] q23x2f0Part0243 q23x2f0Part0248 q23x2f0Part0253
    q23x2f0Part0258)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0260 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0261 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0262 : Tree := (.leaf [o23x2141])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0263 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0264 : Tree := (.split [o23x1921, o23x1924, o23x2129,
    o23x2337, o23x1980, o23x2338, o23x2339] q23x2f0Part0260 q23x2f0Part0261 q23x2f0Part0262
    q23x2f0Part0263)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0265 : Tree := (.leaf [o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0266 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0267 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0268 : Tree := (.leaf [o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0269 : Tree := (.split [o23x2213,o23x2141,o23x2148,o23x2340]
    q23x2f0Part0265 q23x2f0Part0266 q23x2f0Part0267 q23x2f0Part0268)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0270 : Tree := (.leaf
    [o23x2146,o23x2341,o23x2136,o23x2173,o23x2339])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0271 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0272 : Tree := (.leaf [o23x2146,o23x2342,o23x2173])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0273 : Tree := (.leaf [o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0274 : Tree := (.split [o23x2141,o23x2148,o23x2340]
    q23x2f0Part0270 q23x2f0Part0271 q23x2f0Part0272 q23x2f0Part0273)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0275 : Tree := (.leaf [o23x2213,o23x2179,o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0276 : Tree := (.split [o23x2001, o23x2074, o23x2199,
    o23x2075, o23x2174, o23x2076, o23x2182, o23x2056,
   o23x2143, o23x2267, o23x1930, o23x2276, o23x2233, o23x2151, o23x1989, o23x2047, o23x2178,
   o23x2121, o23x1960, o23x2334, o23x2335, o23x2107, o23x2336, o23x2126, o23x2109, o23x2111,
   o23x2236] q23x2f0Part0264 q23x2f0Part0269 q23x2f0Part0274 q23x2f0Part0275)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0277 : Tree := (.leaf [o23x2182, o23x2055, o23x2071,
    o23x2177])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0278 : Tree := (.leaf [o23x2074,o23x2182,o23x2143,o23x2177])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0279 : Tree := (.leaf [o23x1970,o23x2034,o23x2047])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0280 : Tree := (.leaf [o23x2182,o23x2143,o23x2071,o23x2177])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0281 : Tree := (.split [o23x1963, o23x2345, o23x2049,
    o23x2000, o23x1936, o23x1944,
   o23x1989, o23x1995, o23x1955] q23x2f0Part0277 q23x2f0Part0278 q23x2f0Part0279
    q23x2f0Part0280)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0282 : Tree := (.leaf [o23x1995, o23x2346])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0283 : Tree := (.leaf [o23x2199,o23x2173,o23x2158])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0284 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0285 : Tree := (.leaf [o23x2199,o23x2346])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0286 : Tree := (.split [o23x2141, o23x2074, o23x2143,
    o23x2345, o23x2342, o23x2057, o23x2177, o23x2175,
   o23x2122] q23x2f0Part0282 q23x2f0Part0283 q23x2f0Part0284 q23x2f0Part0285)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0287 : Tree := (.leaf [o23x1963, o23x2049, o23x2000,
   o23x1989, o23x2028, o23x1995])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0288 : Tree := (.leaf
    [o23x2141,o23x2143,o23x2049,o23x2028,o23x2048])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0289 : Tree := (.leaf
    [o23x1921,o23x2130,o23x2045,o23x2046,o23x2028,o23x2048,o23x2042])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0290 : Tree := (.leaf
    [o23x1921,o23x2143,o23x2049,o23x2175,o23x2045,o23x1995,o23x2266])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0291 : Tree := (.split [o23x2074, o23x2345, o23x2342,
    o23x2057, o23x2133, o23x1936, o23x2244, o23x1943,
   o23x1944, o23x2047, o23x2346, o23x1961, o23x2347] q23x2f0Part0287 q23x2f0Part0288
    q23x2f0Part0289 q23x2f0Part0290)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0292 : Tree := (.leaf [o23x1963,
   o23x1936])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0293 : Tree := (.leaf [o23x2141])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0294 : Tree := (.leaf [o23x2141])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0295 : Tree := (.leaf [o23x2141,o23x2337])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0296 : Tree := (.split [o23x1921, o23x2074, o23x2174,
    o23x2182, o23x2143, o23x2071, o23x2049, o23x2177,
   o23x2175, o23x1989, o23x1995, o23x2348, o23x2339, o23x2270, o23x2336] q23x2f0Part0292
    q23x2f0Part0293 q23x2f0Part0294 q23x2f0Part0295)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0297 : Tree := (.split [o23x2001, o23x2146, o23x2075,
    o23x2076, o23x1924, o23x2078, o23x2056, o23x1930,
   o23x2129, o23x1931, o23x1932, o23x2003, o23x1933, o23x1935, o23x1980, o23x2134, o23x1938,
   o23x2136, o23x1940, o23x1942, o23x1945, o23x1956, o23x2097, o23x2343, o23x1960, o23x2344,
   o23x2123, o23x2109] q23x2f0Part0281 q23x2f0Part0286 q23x2f0Part0291 q23x2f0Part0296)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0298 : Tree := (.leaf [o23x2357])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0299 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0300 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0301 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0302 : Tree := (.split [o23x1963, o23x2049, o23x1980,
    o23x2356, o23x2330] q23x2f0Part0298 q23x2f0Part0299 q23x2f0Part0300 q23x2f0Part0301)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0303 : Tree := (.leaf [o23x2213,o23x2179])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0304 : Tree := (.leaf [o23x2179,o23x2076,o23x2049])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0305 : Tree := (.leaf [o23x2213,o23x2179])
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0306 : Tree := (.split [o23x2001, o23x1921, o23x2074,
    o23x2349, o23x2174, o23x2182, o23x2056, o23x2143,
   o23x2341, o23x2267, o23x1930, o23x2350, o23x2071, o23x2003, o23x2351, o23x2331, o23x2233,
   o23x2262, o23x2337, o23x1937, o23x2177, o23x2175, o23x1989, o23x2352, o23x1995, o23x2348,
   o23x2338, o23x2339, o23x2178, o23x2270, o23x2336, o23x2353, o23x2354, o23x2355] q23x2f0Part0302
    q23x2f0Part0303 q23x2f0Part0304 q23x2f0Part0305)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0307 : Tree := (.split [o23x1964, o23x2008, o23x2070,
    o23x2077, o23x2159, o23x1925, o23x1973, o23x1928,
   o23x2275, o23x2113, o23x2011, o23x1975, o23x2261, o23x2013, o23x2014, o23x2030, o23x2015,
   o23x2016, o23x2018, o23x2054, o23x1946, o23x2307, o23x2138, o23x2326, o23x2022, o23x2038,
   o23x2235, o23x1954, o23x2025, o23x2237, o23x2026, o23x2039, o23x2040, o23x2327, o23x2027,
   o23x2255, o23x2328, o23x2161, o23x2329, o23x2106, o23x2127, o23x2139] q23x2f0Part0259
    q23x2f0Part0276 q23x2f0Part0297 q23x2f0Part0306)
/-- Generated certificate helper. -/
noncomputable def q23x2f0Part0308 : Tree := (.split [] q23x2f0Part0068 q23x2f0Part0153
    q23x2f0Part0238 q23x2f0Part0307)

/-- Generated certificate tree. -/
noncomputable def q23x2f0 : Tree := q23x2f0Part0308
theorem okq23x2f0 : (covered 23 dirs23 (1, 0, 3) (1, 0, 0) (0, 1, 1) q23x2f0 |||
  (sunMask% [
      "2z22/8z19/1808z163/802z13/800008z15/400008z23/208z46/4z76/2011z214/4c24z33/c24",
      "000010809z21/2z278/2004z20/2z43/224680400000000022z24/20204z26/8z141/100000011",
      "az16/8800000000az25/a108400000000080200000084z14/42000000004z15/108z40/4z156/8",
      "00100000000c084z26/800040004820000001z63/8z15/1z68/100080000008814z27/48000000",
      "001z499/1001z68/5z56/1z11/5z56/1z77/1001z38/8z24/1000800044z85/1z45/8048z39/24",
      "z15/8z164/201000000008z67/18z22/8z172/40500028z24/8z47/8z22/8z172/201000000008",
      "z159/1z56/2400000000010002z570/4844z20/1z10/448z10/10000008z75/8z87/2z126/452z",
      "34/420000000008z11/2z22/442z17/840000000001z569/8008z26/1z198/8z28/40002z13/18",
      "09z35/4z32/8z85/6420221z12/4840840000001z19/108z15/a004z35/4z140/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
