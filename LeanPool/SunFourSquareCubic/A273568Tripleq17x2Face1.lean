/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x2 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x2f1` for the tripleq17x2face1 case. -/
noncomputable def q17x2f1Part0000 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0001 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0002 : Tree := (.leaf [o17x1932])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0003 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0004 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0005 : Tree := (.split [o17x1931] q17x2f1Part0001
    q17x2f1Part0002 q17x2f1Part0003 q17x2f1Part0004)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0006 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0007 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0008 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0009 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0010 : Tree := (.split [o17x1933,o17x1931] q17x2f1Part0006
    q17x2f1Part0007 q17x2f1Part0008 q17x2f1Part0009)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0011 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0012 : Tree := (.split [o17x1589, o17x1917, o17x1918,
    o17x1919, o17x1920,
    o17x1921, o17x1922, o17x1817, o17x1923, o17x1924, o17x1925, o17x1926, o17x1651, o17x1927,
    o17x1928, o17x1929, o17x1930] q17x2f1Part0000 q17x2f1Part0005 q17x2f1Part0010
    q17x2f1Part0011)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0013 : Tree := (.leaf [o17x1927, o17x1959])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0014 : Tree := (.leaf [o17x1960,o17x1959])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0015 : Tree := (.leaf [o17x1960,o17x1961])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0016 : Tree := (.leaf [o17x1927,o17x1959])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0017 : Tree := (.split [o17x1918, o17x1920, o17x1921,
    o17x1953, o17x1923, o17x1954,
   o17x1925, o17x1955, o17x1956, o17x1931, o17x1957, o17x1958] q17x2f1Part0013 q17x2f1Part0014
    q17x2f1Part0015 q17x2f1Part0016)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0018 : Tree := (.leaf [o17x1923])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0019 : Tree := (.leaf [o17x1966,o17x1967])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0020 : Tree := (.leaf [o17x1968,o17x1923,o17x1969])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0021 : Tree := (.leaf [o17x1970,o17x1923,o17x1967])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0022 : Tree := (.split [o17x1920, o17x1960, o17x1953,
    o17x1954, o17x1962, o17x1963, o17x1931, o17x1957,
   o17x1964, o17x1958, o17x1965] q17x2f1Part0018 q17x2f1Part0019 q17x2f1Part0020
    q17x2f1Part0021)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0023 : Tree := (.leaf [o17x1925, o17x1971, o17x1961,
    o17x1969])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0024 : Tree := (.leaf [o17x1968,o17x1969])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0025 : Tree := (.leaf [o17x1968,o17x1969])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0026 : Tree := (.leaf [o17x1920,o17x1964])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0027 : Tree := (.split [o17x1918, o17x1846, o17x1960,
    o17x1966, o17x1923, o17x1954, o17x1962, o17x1931,
   o17x1957] q17x2f1Part0023 q17x2f1Part0024 q17x2f1Part0025 q17x2f1Part0026)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0028 : Tree := (.leaf [o17x1921, o17x1956, o17x1975])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0029 : Tree := (.leaf [o17x1953,o17x1976,o17x1957,o17x1975])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0030 : Tree := (.leaf
    [o17x1921,o17x1976,o17x1956,o17x1931,o17x1957])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0031 : Tree := (.leaf [o17x1976,o17x1977,o17x1956,o17x1975])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0032 : Tree := (.split [o17x1920, o17x1970, o17x1972,
    o17x1923, o17x1973, o17x1955, o17x1974, o17x1959,
   o17x1964, o17x1958, o17x1965] q17x2f1Part0028 q17x2f1Part0029 q17x2f1Part0030
    q17x2f1Part0031)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0033 : Tree := (.split [o17x1589, o17x1919, o17x1934,
    o17x1935, o17x1936, o17x1922, o17x1937, o17x1817,
   o17x1938, o17x1939, o17x1932, o17x1924, o17x1940, o17x1941, o17x1942, o17x1943, o17x1928,
   o17x1944, o17x1945, o17x1946, o17x1947, o17x1948, o17x1949, o17x1950, o17x1929, o17x1930,
   o17x1951, o17x1952] q17x2f1Part0017 q17x2f1Part0022 q17x2f1Part0027 q17x2f1Part0032)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0034 : Tree := (.leaf [o17x1984])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0037 : Tree := (.leaf [o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0038 : Tree := (.split [o17x1625, o17x1917, o17x1841,
    o17x1925] q17x2f1Part0034 q17x2f1Part0035 q17x2f1Part0036 q17x2f1Part0037)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0039 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0040 : Tree := (.leaf [o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0041 : Tree := (.leaf [o17x1917,o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0042 : Tree := (.leaf [o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0043 : Tree := (.split
    [o17x1841,o17x1966,o17x1924,o17x1940,o17x1928,o17x1969,o17x1930] q17x2f1Part0039
    q17x2f1Part0040 q17x2f1Part0041 q17x2f1Part0042)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0046 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0048 : Tree := (.split [o17x1625,o17x1917,o17x1841,o17x1925]
    q17x2f1Part0044 q17x2f1Part0045 q17x2f1Part0046 q17x2f1Part0047)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0049 : Tree := (.leaf [o17x1917,o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0050 : Tree := (.leaf [o17x1920,o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0051 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0052 : Tree := (.leaf [o17x1920,o17x1935,o17x1927])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0053 : Tree := (.split
    [o17x1924,o17x1925,o17x1928,o17x1946,o17x1985,o17x1930] q17x2f1Part0049 q17x2f1Part0050
    q17x2f1Part0051 q17x2f1Part0052)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0054 : Tree := (.split [o17x1589, o17x1918, o17x1919,
    o17x1846, o17x1960, o17x1978, o17x1936, o17x1922,
   o17x1817, o17x1923, o17x1954, o17x1941, o17x1942, o17x1651, o17x1979, o17x1956, o17x1980,
   o17x1931, o17x1949, o17x1961, o17x1981, o17x1957, o17x1929, o17x1982, o17x1983] q17x2f1Part0038
    q17x2f1Part0043 q17x2f1Part0048 q17x2f1Part0053)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0055 : Tree := (.leaf [o17x1596, o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0056 : Tree := (.leaf [o17x1596, o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0057 : Tree := (.leaf [o17x1934,o17x1972])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0058 : Tree := (.leaf [o17x1934,o17x1921,o17x1937,o17x1996])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0059 : Tree := (.leaf [o17x1596,o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0060 : Tree := (.split [o17x1936, o17x1922, o17x1994,
    o17x1940, o17x1963, o17x1977, o17x1948, o17x1950,
   o17x1995, o17x1965, o17x1951] q17x2f1Part0056 q17x2f1Part0057 q17x2f1Part0058
    q17x2f1Part0059)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0061 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0062 : Tree := (.leaf [o17x1977,o17x1950])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0063 : Tree := (.leaf [o17x1998,o17x1931,o17x1950])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0064 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0065 : Tree := (.split
    [o17x1918,o17x1936,o17x1921,o17x1922,o17x1997,o17x1948,o17x1996] q17x2f1Part0061
    q17x2f1Part0062 q17x2f1Part0063 q17x2f1Part0064)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0066 : Tree := (.leaf [o17x1596,o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0067 : Tree := (.split [o17x1589, o17x1919, o17x1920,
    o17x1935, o17x1978, o17x1970, o17x1986, o17x1817,
   o17x1938, o17x1923, o17x1924, o17x1925, o17x1973, o17x1927, o17x1987, o17x1988, o17x1955,
   o17x1989, o17x1944, o17x1945, o17x1974, o17x1956, o17x1990, o17x1949, o17x1959, o17x1991,
   o17x1992, o17x1993, o17x1964, o17x1958, o17x1930] q17x2f1Part0055 q17x2f1Part0060
    q17x2f1Part0065 q17x2f1Part0066)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0068 : Tree := (.split [o17x1880, o17x1881, o17x1882,
    o17x1883, o17x1884, o17x1885, o17x1886,
    o17x1887, o17x1888, o17x1889, o17x1890, o17x1891, o17x1892, o17x1893, o17x1894, o17x1895,
    o17x1896, o17x1897, o17x1898, o17x1899, o17x1900, o17x1901, o17x1902, o17x1903, o17x1904,
    o17x1905, o17x1906, o17x1907, o17x1908, o17x1909, o17x1910, o17x1911, o17x1912, o17x1913,
    o17x1914, o17x1915, o17x1916] q17x2f1Part0012 q17x2f1Part0033 q17x2f1Part0054
    q17x2f1Part0067)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0069 : Tree := (.leaf [o17x1920, o17x1960, o17x2033,
    o17x2034, o17x1969])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0070 : Tree := (.leaf [o17x1754,o17x1767,o17x1973])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0071 : Tree := (.leaf [o17x1754,o17x1960,o17x2035,o17x2036])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0072 : Tree := (.leaf [o17x1768,o17x1767,o17x1922])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0073 : Tree := (.split [o17x1978, o17x1762, o17x2030,
   o17x1936, o17x1966, o17x1972, o17x1895, o17x1954, o17x1897, o17x1898, o17x1903, o17x2031,
   o17x2032, o17x1911] q17x2f1Part0069 q17x2f1Part0070 q17x2f1Part0071 q17x2f1Part0072)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0074 : Tree := (.leaf [o17x1941, o17x1973])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0075 : Tree := (.leaf [o17x2042,o17x1973,o17x2043])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0076 : Tree := (.leaf [o17x2042,o17x2043])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0077 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0078 : Tree := (.split [o17x1754, o17x1767, o17x1978,
    o17x1741, o17x2037, o17x1762, o17x1966, o17x1972,
   o17x2038, o17x1954, o17x2039, o17x2040, o17x2041, o17x1957] q17x2f1Part0074 q17x2f1Part0075
    q17x2f1Part0076 q17x2f1Part0077)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0079 : Tree := (.leaf [o17x1960, o17x1978, o17x1897,
    o17x2032])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0080 : Tree := (.leaf [o17x2045,o17x1713,o17x2039,o17x2043])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0081 : Tree := (.leaf [o17x2045,o17x1960,o17x1897])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0082 : Tree := (.leaf [o17x1978,o17x1897,o17x2032])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0083 : Tree := (.split [o17x1754, o17x1767, o17x2037,
    o17x1966, o17x2038, o17x1954, o17x1941, o17x2044,
   o17x2041, o17x1957] q17x2f1Part0079 q17x2f1Part0080 q17x2f1Part0081 q17x2f1Part0082)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0084 : Tree := (.leaf [o17x2046,
   o17x1898, o17x2031])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0085 : Tree := (.leaf [o17x1741,o17x1966])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0086 : Tree := (.leaf [o17x1741,o17x1966,o17x1898])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0087 : Tree := (.leaf [o17x1741,o17x2046,o17x1898])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0088 : Tree := (.split [o17x1768, o17x1767, o17x1762,
    o17x2030, o17x1972, o17x1973, o17x1897] q17x2f1Part0084 q17x2f1Part0085 q17x2f1Part0086
    q17x2f1Part0087)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0089 : Tree := (.split [o17x1918, o17x1881,
   o17x1882, o17x1935, o17x2019, o17x1886, o17x1887, o17x1939, o17x1932, o17x1924, o17x1940,
   o17x2020, o17x2021, o17x1962, o17x1942, o17x1896, o17x1899, o17x2022, o17x2023, o17x2024,
   o17x2025, o17x2026, o17x2027, o17x2028, o17x2029] q17x2f1Part0073 q17x2f1Part0078
    q17x2f1Part0083 q17x2f1Part0088)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0090 : Tree := (.leaf [o17x1973])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0091 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0093 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0094 : Tree := (.split [o17x1918, o17x1932,
   o17x1924, o17x2020] q17x2f1Part0090 q17x2f1Part0091 q17x2f1Part0092 q17x2f1Part0093)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0095 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0097 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0099 : Tree := (.split [o17x1710,o17x2060] q17x2f1Part0095
    q17x2f1Part0096 q17x2f1Part0097 q17x2f1Part0098)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0104 : Tree := (.split
    [o17x2045,o17x1686,o17x1932,o17x2060,o17x1775,o17x2061] q17x2f1Part0100 q17x2f1Part0101
    q17x2f1Part0102 q17x2f1Part0103)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0105 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0107 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0108 : Tree := (.leaf [o17x2062])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0109 : Tree := (.split [o17x1710,o17x2060] q17x2f1Part0105
    q17x2f1Part0106 q17x2f1Part0107 q17x2f1Part0108)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0110 : Tree := (.split [o17x1754, o17x1792, o17x2042,
    o17x2047, o17x2048, o17x1882, o17x1767, o17x2019,
   o17x1741, o17x2037, o17x1762, o17x2049, o17x1757, o17x1786, o17x2050, o17x2051, o17x2038,
   o17x1713, o17x1962, o17x2052, o17x2039, o17x2053, o17x2054, o17x2040, o17x2055, o17x2056,
   o17x2057, o17x2058, o17x2023, o17x2024, o17x2043, o17x2059] q17x2f1Part0094 q17x2f1Part0099
    q17x2f1Part0104 q17x2f1Part0109)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0111 : Tree := (.leaf [o17x2068, o17x2069])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0112 : Tree := (.leaf [o17x2068,o17x1713,o17x2039])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0113 : Tree := (.leaf [o17x2068,o17x1713])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0114 : Tree := (.leaf [o17x1713,o17x2039])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0115 : Tree := (.split [o17x1960, o17x1939, o17x2052,
    o17x2044] q17x2f1Part0111 q17x2f1Part0112 q17x2f1Part0113 q17x2f1Part0114)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0117 : Tree := (.leaf [o17x1775])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0118 : Tree := (.leaf [o17x2068])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0120 : Tree := (.split
    [o17x1686,o17x1786,o17x1713,o17x2052,o17x2039,o17x2040] q17x2f1Part0116 q17x2f1Part0117
    q17x2f1Part0118 q17x2f1Part0119)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0121 : Tree := (.leaf
    [o17x1686,o17x1960,o17x1786,o17x2068,o17x1713,o17x2052,o17x2039])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0122 : Tree := (.leaf [o17x1924])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0123 : Tree := (.leaf [o17x1686])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0124 : Tree := (.leaf [o17x1686])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0125 : Tree := (.leaf [o17x1924])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0126 : Tree := (.split
    [o17x1786,o17x1713,o17x2052,o17x2039,o17x2054,o17x2040] q17x2f1Part0122 q17x2f1Part0123
    q17x2f1Part0124 q17x2f1Part0125)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0127 : Tree := (.split [o17x1754, o17x1918, o17x2045,
    o17x2063, o17x1882, o17x1935, o17x1767, o17x2019,
   o17x2037, o17x2049, o17x1886, o17x2050, o17x1966, o17x2064, o17x1932, o17x2038, o17x1896,
   o17x2065, o17x2041, o17x2061, o17x2024, o17x2043, o17x2066, o17x2067, o17x2029] q17x2f1Part0115
    q17x2f1Part0120 q17x2f1Part0121 q17x2f1Part0126)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0129 : Tree := (.leaf [o17x2053])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0130 : Tree := (.leaf [o17x2053])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0131 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0132 : Tree := (.split [o17x1710, o17x1882, o17x1932]
    q17x2f1Part0128 q17x2f1Part0129 q17x2f1Part0130 q17x2f1Part0131)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0133 : Tree := (.leaf [o17x1710,o17x1882,o17x2075,o17x2053])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0134 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0135 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0136 : Tree := (.leaf [o17x2043])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0137 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0138 : Tree := (.split
    [o17x2048,o17x1882,o17x1932,o17x1962,o17x2053] q17x2f1Part0134 q17x2f1Part0135
    q17x2f1Part0136 q17x2f1Part0137)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0139 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0140 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0141 : Tree := (.leaf [o17x1882])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0142 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0143 : Tree := (.split
    [o17x1710,o17x2075,o17x2039,o17x2076,o17x2077] q17x2f1Part0139 q17x2f1Part0140
    q17x2f1Part0141 q17x2f1Part0142)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0144 : Tree := (.split [o17x1768, o17x1754, o17x1792,
    o17x1767, o17x2019, o17x1978, o17x1741, o17x2037,
   o17x1762, o17x2049, o17x1972, o17x2051, o17x1939, o17x1924, o17x2020, o17x2070, o17x2071,
   o17x1973, o17x2062, o17x2055, o17x2056, o17x2057, o17x2023, o17x2024, o17x2072, o17x1750,
   o17x2073] q17x2f1Part0132 q17x2f1Part0133 q17x2f1Part0138 q17x2f1Part0143)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0145 : Tree := (.split [o17x1968, o17x1919, o17x1999,
    o17x2000, o17x1885, o17x1938, o17x1976, o17x1892,
   o17x2001, o17x2002, o17x2003, o17x2004, o17x1967, o17x1963, o17x2005, o17x2006, o17x2007,
   o17x2008, o17x2009, o17x2010, o17x2011, o17x1906, o17x1943, o17x2012, o17x2013, o17x1945,
   o17x2014, o17x2015, o17x1981, o17x2016, o17x2017, o17x2018] q17x2f1Part0089 q17x2f1Part0110
    q17x2f1Part0127 q17x2f1Part0144)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0146 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0147 : Tree := (.leaf [o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0148 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0149 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0150 : Tree := (.split [o17x1625,
   o17x1887, o17x2088, o17x2089, o17x2090] q17x2f1Part0146 q17x2f1Part0147 q17x2f1Part0148
    q17x2f1Part0149)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0151 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0152 : Tree := (.leaf [o17x2093])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0153 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0154 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0155 : Tree := (.split
    [o17x2091,o17x1935,o17x2003,o17x1896,o17x2092] q17x2f1Part0151 q17x2f1Part0152
    q17x2f1Part0153 q17x2f1Part0154)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0156 : Tree := (.leaf [o17x1625,o17x1935,o17x1887,o17x2088])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0157 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0158 : Tree := (.leaf [o17x2092])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0159 : Tree := (.leaf [o17x2088])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0160 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0161 : Tree := (.split [o17x1625,o17x1935,o17x1896]
    q17x2f1Part0157 q17x2f1Part0158 q17x2f1Part0159 q17x2f1Part0160)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0162 : Tree := (.split [o17x1589, o17x1833,
   o17x1821, o17x1846, o17x1960, o17x1883, o17x1936, o17x1922, o17x1841, o17x1817, o17x2068,
   o17x2064, o17x1890, o17x1891, o17x1895, o17x1942, o17x1897, o17x1899, o17x1905, o17x1813,
   o17x2086, o17x1913, o17x2087, o17x1971, o17x2036, o17x1969, o17x1982] q17x2f1Part0150
    q17x2f1Part0155 q17x2f1Part0156 q17x2f1Part0161)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0163 : Tree := (.leaf [o17x1897])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0164 : Tree := (.leaf [o17x1648])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0165 : Tree := (.leaf [o17x1648])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0166 : Tree := (.leaf [o17x1897])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0167 : Tree := (.split [o17x1823, o17x1803, o17x2022,
    o17x2097, o17x1956, o17x2089] q17x2f1Part0163 q17x2f1Part0164 q17x2f1Part0165
    q17x2f1Part0166)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0168 : Tree := (.leaf
    [o17x2019,o17x1648,o17x1823,o17x2037,o17x1803,o17x2065,o17x2089])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0170 : Tree := (.leaf [o17x2037])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0171 : Tree := (.leaf [o17x1840])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0172 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0173 : Tree := (.split
    [o17x1648,o17x1823,o17x1803,o17x2022,o17x2097,o17x2089] q17x2f1Part0169 q17x2f1Part0170
    q17x2f1Part0171 q17x2f1Part0172)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0174 : Tree := (.leaf [o17x1803,o17x2089])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0175 : Tree := (.leaf [o17x2037,o17x1803])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0176 : Tree := (.leaf [o17x2037,o17x1803,o17x2089])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0177 : Tree := (.leaf [o17x2037,o17x2052])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0178 : Tree := (.split [o17x2019,o17x1939,o17x2065,o17x2015]
    q17x2f1Part0174 q17x2f1Part0175 q17x2f1Part0176 q17x2f1Part0177)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0179 : Tree := (.split [o17x1833, o17x1968, o17x2045,
    o17x2063, o17x1882, o17x1935, o17x1846, o17x1960,
   o17x2094, o17x2000, o17x2049, o17x2068, o17x1938, o17x2064, o17x1932, o17x1896, o17x2035,
   o17x2095, o17x1943, o17x2061, o17x2096, o17x2036, o17x2093, o17x2018, o17x2067] q17x2f1Part0167
    q17x2f1Part0168 q17x2f1Part0173 q17x2f1Part0178)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0180 : Tree := (.leaf [o17x1913])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0181 : Tree := (.leaf [o17x1968])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0183 : Tree := (.leaf [o17x1968])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0184 : Tree := (.split [o17x1625, o17x2101] q17x2f1Part0180
    q17x2f1Part0181 q17x2f1Part0182 q17x2f1Part0183)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0189 : Tree := (.split
    [o17x2063,o17x1648,o17x1896,o17x2095,o17x2101,o17x1840] q17x2f1Part0185 q17x2f1Part0186
    q17x2f1Part0187 q17x2f1Part0188)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0190 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0191 : Tree := (.leaf [o17x1968])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0193 : Tree := (.leaf [o17x1968])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0194 : Tree := (.split [o17x1625,o17x2102] q17x2f1Part0190
    q17x2f1Part0191 q17x2f1Part0192 q17x2f1Part0193)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0195 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0196 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0197 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0198 : Tree := (.leaf [o17x1891])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0199 : Tree := (.split [o17x1968,o17x1896,o17x1897,o17x1899]
    q17x2f1Part0195 q17x2f1Part0196 q17x2f1Part0197 q17x2f1Part0198)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0200 : Tree := (.split [o17x1833, o17x2098, o17x2099,
    o17x2091, o17x1821, o17x1935, o17x1846, o17x1960,
   o17x1823, o17x2094, o17x1936, o17x1841, o17x1817, o17x2068, o17x2064, o17x1837, o17x2003,
   o17x2035, o17x1803, o17x2022, o17x2100, o17x2097, o17x1956, o17x2092, o17x2089, o17x2069,
   o17x2087, o17x1971, o17x2036, o17x2016, o17x1969, o17x1982] q17x2f1Part0184 q17x2f1Part0189
    q17x2f1Part0194 q17x2f1Part0199)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0201 : Tree := (.leaf [o17x1841,
   o17x1923, o17x1940])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0202 : Tree := (.leaf [o17x2000,o17x1841,o17x1940])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0203 : Tree := (.leaf [o17x2000,o17x1841])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0204 : Tree := (.leaf [o17x1923,o17x1940,o17x1946])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0205 : Tree := (.split [o17x1589, o17x1846, o17x1922,
    o17x1817, o17x1888, o17x1924, o17x1891] q17x2f1Part0201 q17x2f1Part0202 q17x2f1Part0203
    q17x2f1Part0204)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0206 : Tree := (.leaf [o17x1883, o17x1924, o17x2027])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0207 : Tree := (.leaf [o17x2063,o17x2019,o17x1924])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0208 : Tree := (.leaf [o17x2063,o17x1803,o17x2089,o17x2093])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0209 : Tree := (.leaf [o17x2019,o17x1883,o17x1924,o17x2027])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0210 : Tree := (.split [o17x1754, o17x1846, o17x2000,
    o17x2068, o17x2004, o17x1967, o17x2035, o17x2013,
   o17x2015, o17x2018] q17x2f1Part0206 q17x2f1Part0207 q17x2f1Part0208 q17x2f1Part0209)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0211 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0212 : Tree := (.leaf [o17x2098,o17x2093])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0213 : Tree := (.leaf [o17x2098,o17x1891,o17x2093])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0214 : Tree := (.leaf [o17x1891,o17x2004])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0215 : Tree := (.split [o17x1833, o17x1846, o17x1883,
    o17x2000, o17x1841, o17x1817, o17x2068, o17x1967,
   o17x2035, o17x2103, o17x2013, o17x2097, o17x2089] q17x2f1Part0211 q17x2f1Part0212
    q17x2f1Part0213 q17x2f1Part0214)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0216 : Tree := (.leaf [o17x1589, o17x1846,
   o17x1972])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0217 : Tree := (.leaf [o17x1754,o17x2019,o17x2038,o17x2024])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0218 : Tree := (.leaf [o17x1833,o17x1846,o17x1891])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0219 : Tree := (.leaf
    [o17x1880,o17x2019,o17x1953,o17x1893,o17x2023])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0220 : Tree := (.split [o17x1883, o17x2000, o17x1922,
    o17x1817, o17x1888, o17x2051, o17x1924, o17x1940,
   o17x1895, o17x1967, o17x2009, o17x2026, o17x1946, o17x2027] q17x2f1Part0216 q17x2f1Part0217
    q17x2f1Part0218 q17x2f1Part0219)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0221 : Tree := (.split [o17x1968, o17x1919, o17x1882,
    o17x1935, o17x1960, o17x2075, o17x1938, o17x1939,
   o17x1932, o17x2020, o17x1894, o17x2003, o17x1942, o17x1896, o17x1897, o17x1898, o17x1899,
   o17x1903, o17x2022, o17x1906, o17x1943, o17x2032, o17x2025, o17x2036, o17x1969] q17x2f1Part0205
    q17x2f1Part0210 q17x2f1Part0215 q17x2f1Part0220)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0222 : Tree := (.split [o17x1918, o17x1881, o17x1937,
    o17x1886, o17x2078, o17x2079, o17x1966, o17x2080,
   o17x2001, o17x2002, o17x1954, o17x1941, o17x1962, o17x1900, o17x2081, o17x2082, o17x2044,
   o17x2041, o17x2058, o17x2083, o17x2012, o17x2084, o17x2085, o17x1911, o17x1912, o17x1931,
   o17x1981, o17x1957, o17x2028, o17x2029, o17x1930, o17x1915] q17x2f1Part0162 q17x2f1Part0179
    q17x2f1Part0200 q17x2f1Part0221)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0223 : Tree := (.leaf [o17x1596,
   o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0224 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0225 : Tree := (.leaf [o17x2117,o17x2011,o17x2118])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0226 : Tree := (.leaf [o17x2119,o17x2118])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0227 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0228 : Tree := (.split [o17x1968, o17x1972, o17x2051,
    o17x2114, o17x1898, o17x2115, o17x2116, o17x1793] q17x2f1Part0224 q17x2f1Part0225
    q17x2f1Part0226 q17x2f1Part0227)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0229 : Tree := (.leaf [o17x1596, o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0230 : Tree := (.leaf [o17x2122,o17x1976,o17x2114,o17x2115])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0231 : Tree := (.leaf [o17x2122,o17x1922])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0232 : Tree := (.leaf [o17x1596,o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0233 : Tree := (.split [o17x1972, o17x2051, o17x1925,
    o17x1898, o17x1900, o17x2116, o17x2119, o17x2118,
   o17x1909, o17x2120, o17x2121] q17x2f1Part0229 q17x2f1Part0230 q17x2f1Part0231
    q17x2f1Part0232)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0234 : Tree := (.leaf [o17x1596,o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0235 : Tree := (.split [o17x1768, o17x1880, o17x1881,
    o17x1882, o17x1883, o17x1884,
   o17x1762, o17x1886, o17x1889, o17x1994, o17x1891, o17x2046, o17x1897, o17x2108, o17x1904,
   o17x2054, o17x2109, o17x2110, o17x2111, o17x1955, o17x1989, o17x2112, o17x1944, o17x1945,
   o17x1992, o17x2113, o17x1964, o17x1914, o17x1958, o17x1930, o17x1975] q17x2f1Part0223
    q17x2f1Part0228 q17x2f1Part0233 q17x2f1Part0234)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0236 : Tree := (.leaf [o17x1880, o17x1882,
   o17x2108])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0237 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0238 : Tree := (.leaf [o17x1880,o17x1882])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0239 : Tree := (.leaf [o17x2074,o17x1880])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0240 : Tree := (.split [o17x1994, o17x1897, o17x2128,
    o17x2031, o17x1945, o17x2129] q17x2f1Part0236 q17x2f1Part0237 q17x2f1Part0238
    q17x2f1Part0239)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0241 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0242 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0244 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0245 : Tree := (.split [o17x2074,o17x1710,o17x1741,o17x1994]
    q17x2f1Part0241 q17x2f1Part0242 q17x2f1Part0243 q17x2f1Part0244)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0246 : Tree := (.leaf [o17x1882])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0247 : Tree := (.leaf [o17x2074,o17x1882])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0248 : Tree := (.leaf [o17x1882])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0249 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0250 : Tree := (.split
    [o17x1741,o17x2000,o17x1897,o17x1898,o17x2023,o17x1945,o17x2129] q17x2f1Part0246
    q17x2f1Part0247 q17x2f1Part0248 q17x2f1Part0249)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0251 : Tree := (.leaf [o17x1880])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0252 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0253 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0254 : Tree := (.leaf [o17x2130])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0255 : Tree := (.split [o17x2074,o17x1710,o17x1741,o17x1994]
    q17x2f1Part0251 q17x2f1Part0252 q17x2f1Part0253 q17x2f1Part0254)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0256 : Tree := (.split [o17x1768, o17x1968, o17x1881,
    o17x1767, o17x2019, o17x1883, o17x1762, o17x1972,
   o17x2051, o17x1939, o17x2004, o17x1967, o17x2046, o17x1738, o17x2054, o17x2123, o17x2011,
   o17x2124, o17x2111, o17x2125, o17x2057, o17x2012, o17x2013, o17x2126, o17x2127] q17x2f1Part0240
    q17x2f1Part0245 q17x2f1Part0250 q17x2f1Part0255)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0257 : Tree := (.leaf [o17x1937, o17x2119, o17x2054,
   o17x1974])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0258 : Tree := (.leaf
    [o17x1937,o17x2114,o17x2054,o17x2011,o17x2013])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0259 : Tree := (.leaf [o17x2033,o17x1937,o17x2013,o17x1974])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0260 : Tree := (.leaf [o17x2114,o17x2054,o17x1974])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0261 : Tree := (.split [o17x1880, o17x1922, o17x1889,
    o17x1891, o17x2046, o17x2110,
   o17x1955, o17x1944, o17x2121, o17x1964, o17x1975] q17x2f1Part0257 q17x2f1Part0258
    q17x2f1Part0259 q17x2f1Part0260)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0262 : Tree := (.leaf [o17x1880, o17x1955])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0263 : Tree := (.leaf [o17x1918,o17x2023])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0264 : Tree := (.leaf [o17x1918,o17x2023])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0265 : Tree := (.leaf [o17x1994,o17x2124,o17x2056,o17x2023])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0266 : Tree := (.split [o17x1968, o17x1767, o17x2019,
    o17x2000, o17x2003, o17x1967, o17x2046, o17x2011,
   o17x2013] q17x2f1Part0262 q17x2f1Part0263 q17x2f1Part0264 q17x2f1Part0265)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0267 : Tree := (.leaf [o17x1889, o17x1954, o17x2046])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0268 : Tree := (.leaf [o17x2000,o17x1954,o17x2023])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0269 : Tree := (.leaf [o17x2000,o17x1954])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0270 : Tree := (.leaf [o17x2046])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0271 : Tree := (.split [o17x1880, o17x2019, o17x2033,
    o17x2003, o17x1967, o17x2132, o17x2011, o17x1955,
   o17x2013, o17x1944, o17x2121] q17x2f1Part0267 q17x2f1Part0268 q17x2f1Part0269
    q17x2f1Part0270)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0272 : Tree := (.leaf [o17x2108, o17x2110])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0273 : Tree := (.leaf [o17x2019,o17x2124])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0274 : Tree := (.leaf [o17x2019,o17x2110])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0275 : Tree := (.leaf [o17x2108,o17x2110])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0276 : Tree := (.split [o17x1968, o17x1880, o17x2033,
    o17x2114, o17x1994, o17x1967, o17x2046, o17x2054,
   o17x2011, o17x2013, o17x1944] q17x2f1Part0272 q17x2f1Part0273 q17x2f1Part0274
    q17x2f1Part0275)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0277 : Tree := (.split [o17x1768, o17x2122, o17x1881,
    o17x1882, o17x1762, o17x1886, o17x1972, o17x1976,
   o17x2051, o17x1939, o17x2004, o17x1942, o17x1896, o17x1897, o17x1898, o17x2031, o17x1904,
   o17x2116, o17x2111, o17x2125, o17x2118, o17x2032, o17x1909, o17x2131, o17x1945, o17x1958,
   o17x1930, o17x2129] q17x2f1Part0261 q17x2f1Part0266 q17x2f1Part0271 q17x2f1Part0276)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0278 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0279 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0280 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0281 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0282 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0283 : Tree := (.split [o17x2134,o17x2011] q17x2f1Part0279
    q17x2f1Part0280 q17x2f1Part0281 q17x2f1Part0282)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0284 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0285 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0286 : Tree := (.leaf [o17x1896])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0287 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0288 : Tree := (.split [o17x2011] q17x2f1Part0284
    q17x2f1Part0285 q17x2f1Part0286 q17x2f1Part0287)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0289 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0290 : Tree := (.split [o17x1768, o17x2074, o17x1968,
    o17x1880, o17x1881, o17x1762, o17x1972, o17x2114,
   o17x1994, o17x2046, o17x1897, o17x2133, o17x2108, o17x1738, o17x2125, o17x1945, o17x2129]
    q17x2f1Part0278 q17x2f1Part0283 q17x2f1Part0288 q17x2f1Part0289)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0291 : Tree := (.split [o17x1919, o17x1920, o17x1935,
    o17x1978, o17x2075, o17x2030, o17x1970, o17x1986,
   o17x2079, o17x1938, o17x1932, o17x1924, o17x1940, o17x2020, o17x2080, o17x2034, o17x2021,
   o17x2070, o17x2071, o17x1973, o17x2104, o17x2105, o17x1963, o17x2007, o17x2009, o17x2062,
   o17x1988, o17x1908, o17x2014, o17x2026, o17x1990, o17x2106, o17x2073, o17x2028, o17x1951,
   o17x1916, o17x2107] q17x2f1Part0235 q17x2f1Part0256 q17x2f1Part0277 q17x2f1Part0290)
/-- Generated certificate helper. -/
noncomputable def q17x2f1Part0292 : Tree := (.split [] q17x2f1Part0068 q17x2f1Part0145
    q17x2f1Part0222 q17x2f1Part0291)

/-- Generated certificate tree. -/
noncomputable def q17x2f1 : Tree := q17x2f1Part0292
theorem okq17x2f1 : (covered 17 dirs17 (1, 0, 3) (-1, 0, 0) (0, 1, 1) q17x2f1 |||
  (sunMask% [
      "1z51/808z43/8z206/1cz76/1000000001z81/4z50/8z37/5148000000220000048000000001z1",
      "0/2eb8z16/8z94/5z38/8z113/51440000002208000400000001z242/8z13/24z11/2z31/3z263",
      "/8z61/4z17/1z181/8z45/1000008z242/4000000082z15/4z15/8z21/8z213/2z302/1z30/200",
      "40000088z28/48z11/22z186/20000003z41/802z37/4z223/4z37/80000000001z54/2z100/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
