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
noncomputable def q17x2f1_part_0000 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0001 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0002 : Tree := (.leaf [o17x1932])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0003 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0004 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0005 : Tree := (.split [o17x1931] q17x2f1_part_0001
    q17x2f1_part_0002 q17x2f1_part_0003 q17x2f1_part_0004)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0006 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0007 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0008 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0009 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0010 : Tree := (.split [o17x1933,o17x1931] q17x2f1_part_0006
    q17x2f1_part_0007 q17x2f1_part_0008 q17x2f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0011 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0012 : Tree := (.split [o17x1589, o17x1917, o17x1918,
    o17x1919, o17x1920,
    o17x1921, o17x1922, o17x1817, o17x1923, o17x1924, o17x1925, o17x1926, o17x1651, o17x1927,
    o17x1928, o17x1929, o17x1930] q17x2f1_part_0000 q17x2f1_part_0005 q17x2f1_part_0010
    q17x2f1_part_0011)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0013 : Tree := (.leaf [o17x1927, o17x1959])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0014 : Tree := (.leaf [o17x1960,o17x1959])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0015 : Tree := (.leaf [o17x1960,o17x1961])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0016 : Tree := (.leaf [o17x1927,o17x1959])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0017 : Tree := (.split [o17x1918, o17x1920, o17x1921,
    o17x1953, o17x1923, o17x1954,
   o17x1925, o17x1955, o17x1956, o17x1931, o17x1957, o17x1958] q17x2f1_part_0013 q17x2f1_part_0014
    q17x2f1_part_0015 q17x2f1_part_0016)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0018 : Tree := (.leaf [o17x1923])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0019 : Tree := (.leaf [o17x1966,o17x1967])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0020 : Tree := (.leaf [o17x1968,o17x1923,o17x1969])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0021 : Tree := (.leaf [o17x1970,o17x1923,o17x1967])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0022 : Tree := (.split [o17x1920, o17x1960, o17x1953,
    o17x1954, o17x1962, o17x1963, o17x1931, o17x1957,
   o17x1964, o17x1958, o17x1965] q17x2f1_part_0018 q17x2f1_part_0019 q17x2f1_part_0020
    q17x2f1_part_0021)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0023 : Tree := (.leaf [o17x1925, o17x1971, o17x1961,
    o17x1969])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0024 : Tree := (.leaf [o17x1968,o17x1969])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0025 : Tree := (.leaf [o17x1968,o17x1969])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0026 : Tree := (.leaf [o17x1920,o17x1964])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0027 : Tree := (.split [o17x1918, o17x1846, o17x1960,
    o17x1966, o17x1923, o17x1954, o17x1962, o17x1931,
   o17x1957] q17x2f1_part_0023 q17x2f1_part_0024 q17x2f1_part_0025 q17x2f1_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0028 : Tree := (.leaf [o17x1921, o17x1956, o17x1975])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0029 : Tree := (.leaf [o17x1953,o17x1976,o17x1957,o17x1975])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0030 : Tree := (.leaf
    [o17x1921,o17x1976,o17x1956,o17x1931,o17x1957])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0031 : Tree := (.leaf [o17x1976,o17x1977,o17x1956,o17x1975])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0032 : Tree := (.split [o17x1920, o17x1970, o17x1972,
    o17x1923, o17x1973, o17x1955, o17x1974, o17x1959,
   o17x1964, o17x1958, o17x1965] q17x2f1_part_0028 q17x2f1_part_0029 q17x2f1_part_0030
    q17x2f1_part_0031)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0033 : Tree := (.split [o17x1589, o17x1919, o17x1934,
    o17x1935, o17x1936, o17x1922, o17x1937, o17x1817,
   o17x1938, o17x1939, o17x1932, o17x1924, o17x1940, o17x1941, o17x1942, o17x1943, o17x1928,
   o17x1944, o17x1945, o17x1946, o17x1947, o17x1948, o17x1949, o17x1950, o17x1929, o17x1930,
   o17x1951, o17x1952] q17x2f1_part_0017 q17x2f1_part_0022 q17x2f1_part_0027 q17x2f1_part_0032)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0034 : Tree := (.leaf [o17x1984])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0037 : Tree := (.leaf [o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0038 : Tree := (.split [o17x1625, o17x1917, o17x1841,
    o17x1925] q17x2f1_part_0034 q17x2f1_part_0035 q17x2f1_part_0036 q17x2f1_part_0037)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0039 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0040 : Tree := (.leaf [o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0041 : Tree := (.leaf [o17x1917,o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0042 : Tree := (.leaf [o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0043 : Tree := (.split
    [o17x1841,o17x1966,o17x1924,o17x1940,o17x1928,o17x1969,o17x1930] q17x2f1_part_0039
    q17x2f1_part_0040 q17x2f1_part_0041 q17x2f1_part_0042)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0046 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0048 : Tree := (.split [o17x1625,o17x1917,o17x1841,o17x1925]
    q17x2f1_part_0044 q17x2f1_part_0045 q17x2f1_part_0046 q17x2f1_part_0047)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0049 : Tree := (.leaf [o17x1917,o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0050 : Tree := (.leaf [o17x1920,o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0051 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0052 : Tree := (.leaf [o17x1920,o17x1935,o17x1927])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0053 : Tree := (.split
    [o17x1924,o17x1925,o17x1928,o17x1946,o17x1985,o17x1930] q17x2f1_part_0049 q17x2f1_part_0050
    q17x2f1_part_0051 q17x2f1_part_0052)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0054 : Tree := (.split [o17x1589, o17x1918, o17x1919,
    o17x1846, o17x1960, o17x1978, o17x1936, o17x1922,
   o17x1817, o17x1923, o17x1954, o17x1941, o17x1942, o17x1651, o17x1979, o17x1956, o17x1980,
   o17x1931, o17x1949, o17x1961, o17x1981, o17x1957, o17x1929, o17x1982, o17x1983] q17x2f1_part_0038
    q17x2f1_part_0043 q17x2f1_part_0048 q17x2f1_part_0053)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0055 : Tree := (.leaf [o17x1596, o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0056 : Tree := (.leaf [o17x1596, o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0057 : Tree := (.leaf [o17x1934,o17x1972])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0058 : Tree := (.leaf [o17x1934,o17x1921,o17x1937,o17x1996])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0059 : Tree := (.leaf [o17x1596,o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0060 : Tree := (.split [o17x1936, o17x1922, o17x1994,
    o17x1940, o17x1963, o17x1977, o17x1948, o17x1950,
   o17x1995, o17x1965, o17x1951] q17x2f1_part_0056 q17x2f1_part_0057 q17x2f1_part_0058
    q17x2f1_part_0059)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0061 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0062 : Tree := (.leaf [o17x1977,o17x1950])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0063 : Tree := (.leaf [o17x1998,o17x1931,o17x1950])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0064 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0065 : Tree := (.split
    [o17x1918,o17x1936,o17x1921,o17x1922,o17x1997,o17x1948,o17x1996] q17x2f1_part_0061
    q17x2f1_part_0062 q17x2f1_part_0063 q17x2f1_part_0064)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0066 : Tree := (.leaf [o17x1596,o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0067 : Tree := (.split [o17x1589, o17x1919, o17x1920,
    o17x1935, o17x1978, o17x1970, o17x1986, o17x1817,
   o17x1938, o17x1923, o17x1924, o17x1925, o17x1973, o17x1927, o17x1987, o17x1988, o17x1955,
   o17x1989, o17x1944, o17x1945, o17x1974, o17x1956, o17x1990, o17x1949, o17x1959, o17x1991,
   o17x1992, o17x1993, o17x1964, o17x1958, o17x1930] q17x2f1_part_0055 q17x2f1_part_0060
    q17x2f1_part_0065 q17x2f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0068 : Tree := (.split [o17x1880, o17x1881, o17x1882,
    o17x1883, o17x1884, o17x1885, o17x1886,
    o17x1887, o17x1888, o17x1889, o17x1890, o17x1891, o17x1892, o17x1893, o17x1894, o17x1895,
    o17x1896, o17x1897, o17x1898, o17x1899, o17x1900, o17x1901, o17x1902, o17x1903, o17x1904,
    o17x1905, o17x1906, o17x1907, o17x1908, o17x1909, o17x1910, o17x1911, o17x1912, o17x1913,
    o17x1914, o17x1915, o17x1916] q17x2f1_part_0012 q17x2f1_part_0033 q17x2f1_part_0054
    q17x2f1_part_0067)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0069 : Tree := (.leaf [o17x1920, o17x1960, o17x2033,
    o17x2034, o17x1969])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0070 : Tree := (.leaf [o17x1754,o17x1767,o17x1973])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0071 : Tree := (.leaf [o17x1754,o17x1960,o17x2035,o17x2036])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0072 : Tree := (.leaf [o17x1768,o17x1767,o17x1922])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0073 : Tree := (.split [o17x1978, o17x1762, o17x2030,
   o17x1936, o17x1966, o17x1972, o17x1895, o17x1954, o17x1897, o17x1898, o17x1903, o17x2031,
   o17x2032, o17x1911] q17x2f1_part_0069 q17x2f1_part_0070 q17x2f1_part_0071 q17x2f1_part_0072)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0074 : Tree := (.leaf [o17x1941, o17x1973])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0075 : Tree := (.leaf [o17x2042,o17x1973,o17x2043])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0076 : Tree := (.leaf [o17x2042,o17x2043])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0077 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0078 : Tree := (.split [o17x1754, o17x1767, o17x1978,
    o17x1741, o17x2037, o17x1762, o17x1966, o17x1972,
   o17x2038, o17x1954, o17x2039, o17x2040, o17x2041, o17x1957] q17x2f1_part_0074 q17x2f1_part_0075
    q17x2f1_part_0076 q17x2f1_part_0077)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0079 : Tree := (.leaf [o17x1960, o17x1978, o17x1897,
    o17x2032])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0080 : Tree := (.leaf [o17x2045,o17x1713,o17x2039,o17x2043])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0081 : Tree := (.leaf [o17x2045,o17x1960,o17x1897])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0082 : Tree := (.leaf [o17x1978,o17x1897,o17x2032])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0083 : Tree := (.split [o17x1754, o17x1767, o17x2037,
    o17x1966, o17x2038, o17x1954, o17x1941, o17x2044,
   o17x2041, o17x1957] q17x2f1_part_0079 q17x2f1_part_0080 q17x2f1_part_0081 q17x2f1_part_0082)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0084 : Tree := (.leaf [o17x2046,
   o17x1898, o17x2031])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0085 : Tree := (.leaf [o17x1741,o17x1966])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0086 : Tree := (.leaf [o17x1741,o17x1966,o17x1898])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0087 : Tree := (.leaf [o17x1741,o17x2046,o17x1898])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0088 : Tree := (.split [o17x1768, o17x1767, o17x1762,
    o17x2030, o17x1972, o17x1973, o17x1897] q17x2f1_part_0084 q17x2f1_part_0085 q17x2f1_part_0086
    q17x2f1_part_0087)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0089 : Tree := (.split [o17x1918, o17x1881,
   o17x1882, o17x1935, o17x2019, o17x1886, o17x1887, o17x1939, o17x1932, o17x1924, o17x1940,
   o17x2020, o17x2021, o17x1962, o17x1942, o17x1896, o17x1899, o17x2022, o17x2023, o17x2024,
   o17x2025, o17x2026, o17x2027, o17x2028, o17x2029] q17x2f1_part_0073 q17x2f1_part_0078
    q17x2f1_part_0083 q17x2f1_part_0088)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0090 : Tree := (.leaf [o17x1973])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0091 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0093 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0094 : Tree := (.split [o17x1918, o17x1932,
   o17x1924, o17x2020] q17x2f1_part_0090 q17x2f1_part_0091 q17x2f1_part_0092 q17x2f1_part_0093)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0095 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0097 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0099 : Tree := (.split [o17x1710,o17x2060] q17x2f1_part_0095
    q17x2f1_part_0096 q17x2f1_part_0097 q17x2f1_part_0098)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0104 : Tree := (.split
    [o17x2045,o17x1686,o17x1932,o17x2060,o17x1775,o17x2061] q17x2f1_part_0100 q17x2f1_part_0101
    q17x2f1_part_0102 q17x2f1_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0105 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0107 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0108 : Tree := (.leaf [o17x2062])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0109 : Tree := (.split [o17x1710,o17x2060] q17x2f1_part_0105
    q17x2f1_part_0106 q17x2f1_part_0107 q17x2f1_part_0108)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0110 : Tree := (.split [o17x1754, o17x1792, o17x2042,
    o17x2047, o17x2048, o17x1882, o17x1767, o17x2019,
   o17x1741, o17x2037, o17x1762, o17x2049, o17x1757, o17x1786, o17x2050, o17x2051, o17x2038,
   o17x1713, o17x1962, o17x2052, o17x2039, o17x2053, o17x2054, o17x2040, o17x2055, o17x2056,
   o17x2057, o17x2058, o17x2023, o17x2024, o17x2043, o17x2059] q17x2f1_part_0094 q17x2f1_part_0099
    q17x2f1_part_0104 q17x2f1_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0111 : Tree := (.leaf [o17x2068, o17x2069])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0112 : Tree := (.leaf [o17x2068,o17x1713,o17x2039])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0113 : Tree := (.leaf [o17x2068,o17x1713])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0114 : Tree := (.leaf [o17x1713,o17x2039])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0115 : Tree := (.split [o17x1960, o17x1939, o17x2052,
    o17x2044] q17x2f1_part_0111 q17x2f1_part_0112 q17x2f1_part_0113 q17x2f1_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0117 : Tree := (.leaf [o17x1775])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0118 : Tree := (.leaf [o17x2068])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0120 : Tree := (.split
    [o17x1686,o17x1786,o17x1713,o17x2052,o17x2039,o17x2040] q17x2f1_part_0116 q17x2f1_part_0117
    q17x2f1_part_0118 q17x2f1_part_0119)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0121 : Tree := (.leaf
    [o17x1686,o17x1960,o17x1786,o17x2068,o17x1713,o17x2052,o17x2039])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0122 : Tree := (.leaf [o17x1924])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0123 : Tree := (.leaf [o17x1686])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0124 : Tree := (.leaf [o17x1686])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0125 : Tree := (.leaf [o17x1924])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0126 : Tree := (.split
    [o17x1786,o17x1713,o17x2052,o17x2039,o17x2054,o17x2040] q17x2f1_part_0122 q17x2f1_part_0123
    q17x2f1_part_0124 q17x2f1_part_0125)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0127 : Tree := (.split [o17x1754, o17x1918, o17x2045,
    o17x2063, o17x1882, o17x1935, o17x1767, o17x2019,
   o17x2037, o17x2049, o17x1886, o17x2050, o17x1966, o17x2064, o17x1932, o17x2038, o17x1896,
   o17x2065, o17x2041, o17x2061, o17x2024, o17x2043, o17x2066, o17x2067, o17x2029] q17x2f1_part_0115
    q17x2f1_part_0120 q17x2f1_part_0121 q17x2f1_part_0126)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0129 : Tree := (.leaf [o17x2053])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0130 : Tree := (.leaf [o17x2053])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0131 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0132 : Tree := (.split [o17x1710, o17x1882, o17x1932]
    q17x2f1_part_0128 q17x2f1_part_0129 q17x2f1_part_0130 q17x2f1_part_0131)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0133 : Tree := (.leaf [o17x1710,o17x1882,o17x2075,o17x2053])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0134 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0135 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0136 : Tree := (.leaf [o17x2043])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0137 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0138 : Tree := (.split
    [o17x2048,o17x1882,o17x1932,o17x1962,o17x2053] q17x2f1_part_0134 q17x2f1_part_0135
    q17x2f1_part_0136 q17x2f1_part_0137)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0139 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0140 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0141 : Tree := (.leaf [o17x1882])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0142 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0143 : Tree := (.split
    [o17x1710,o17x2075,o17x2039,o17x2076,o17x2077] q17x2f1_part_0139 q17x2f1_part_0140
    q17x2f1_part_0141 q17x2f1_part_0142)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0144 : Tree := (.split [o17x1768, o17x1754, o17x1792,
    o17x1767, o17x2019, o17x1978, o17x1741, o17x2037,
   o17x1762, o17x2049, o17x1972, o17x2051, o17x1939, o17x1924, o17x2020, o17x2070, o17x2071,
   o17x1973, o17x2062, o17x2055, o17x2056, o17x2057, o17x2023, o17x2024, o17x2072, o17x1750,
   o17x2073] q17x2f1_part_0132 q17x2f1_part_0133 q17x2f1_part_0138 q17x2f1_part_0143)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0145 : Tree := (.split [o17x1968, o17x1919, o17x1999,
    o17x2000, o17x1885, o17x1938, o17x1976, o17x1892,
   o17x2001, o17x2002, o17x2003, o17x2004, o17x1967, o17x1963, o17x2005, o17x2006, o17x2007,
   o17x2008, o17x2009, o17x2010, o17x2011, o17x1906, o17x1943, o17x2012, o17x2013, o17x1945,
   o17x2014, o17x2015, o17x1981, o17x2016, o17x2017, o17x2018] q17x2f1_part_0089 q17x2f1_part_0110
    q17x2f1_part_0127 q17x2f1_part_0144)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0146 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0147 : Tree := (.leaf [o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0148 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0149 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0150 : Tree := (.split [o17x1625,
   o17x1887, o17x2088, o17x2089, o17x2090] q17x2f1_part_0146 q17x2f1_part_0147 q17x2f1_part_0148
    q17x2f1_part_0149)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0151 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0152 : Tree := (.leaf [o17x2093])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0153 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0154 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0155 : Tree := (.split
    [o17x2091,o17x1935,o17x2003,o17x1896,o17x2092] q17x2f1_part_0151 q17x2f1_part_0152
    q17x2f1_part_0153 q17x2f1_part_0154)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0156 : Tree := (.leaf [o17x1625,o17x1935,o17x1887,o17x2088])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0157 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0158 : Tree := (.leaf [o17x2092])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0159 : Tree := (.leaf [o17x2088])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0160 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0161 : Tree := (.split [o17x1625,o17x1935,o17x1896]
    q17x2f1_part_0157 q17x2f1_part_0158 q17x2f1_part_0159 q17x2f1_part_0160)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0162 : Tree := (.split [o17x1589, o17x1833,
   o17x1821, o17x1846, o17x1960, o17x1883, o17x1936, o17x1922, o17x1841, o17x1817, o17x2068,
   o17x2064, o17x1890, o17x1891, o17x1895, o17x1942, o17x1897, o17x1899, o17x1905, o17x1813,
   o17x2086, o17x1913, o17x2087, o17x1971, o17x2036, o17x1969, o17x1982] q17x2f1_part_0150
    q17x2f1_part_0155 q17x2f1_part_0156 q17x2f1_part_0161)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0163 : Tree := (.leaf [o17x1897])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0164 : Tree := (.leaf [o17x1648])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0165 : Tree := (.leaf [o17x1648])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0166 : Tree := (.leaf [o17x1897])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0167 : Tree := (.split [o17x1823, o17x1803, o17x2022,
    o17x2097, o17x1956, o17x2089] q17x2f1_part_0163 q17x2f1_part_0164 q17x2f1_part_0165
    q17x2f1_part_0166)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0168 : Tree := (.leaf
    [o17x2019,o17x1648,o17x1823,o17x2037,o17x1803,o17x2065,o17x2089])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0170 : Tree := (.leaf [o17x2037])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0171 : Tree := (.leaf [o17x1840])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0172 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0173 : Tree := (.split
    [o17x1648,o17x1823,o17x1803,o17x2022,o17x2097,o17x2089] q17x2f1_part_0169 q17x2f1_part_0170
    q17x2f1_part_0171 q17x2f1_part_0172)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0174 : Tree := (.leaf [o17x1803,o17x2089])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0175 : Tree := (.leaf [o17x2037,o17x1803])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0176 : Tree := (.leaf [o17x2037,o17x1803,o17x2089])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0177 : Tree := (.leaf [o17x2037,o17x2052])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0178 : Tree := (.split [o17x2019,o17x1939,o17x2065,o17x2015]
    q17x2f1_part_0174 q17x2f1_part_0175 q17x2f1_part_0176 q17x2f1_part_0177)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0179 : Tree := (.split [o17x1833, o17x1968, o17x2045,
    o17x2063, o17x1882, o17x1935, o17x1846, o17x1960,
   o17x2094, o17x2000, o17x2049, o17x2068, o17x1938, o17x2064, o17x1932, o17x1896, o17x2035,
   o17x2095, o17x1943, o17x2061, o17x2096, o17x2036, o17x2093, o17x2018, o17x2067] q17x2f1_part_0167
    q17x2f1_part_0168 q17x2f1_part_0173 q17x2f1_part_0178)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0180 : Tree := (.leaf [o17x1913])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0181 : Tree := (.leaf [o17x1968])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0183 : Tree := (.leaf [o17x1968])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0184 : Tree := (.split [o17x1625, o17x2101] q17x2f1_part_0180
    q17x2f1_part_0181 q17x2f1_part_0182 q17x2f1_part_0183)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0189 : Tree := (.split
    [o17x2063,o17x1648,o17x1896,o17x2095,o17x2101,o17x1840] q17x2f1_part_0185 q17x2f1_part_0186
    q17x2f1_part_0187 q17x2f1_part_0188)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0190 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0191 : Tree := (.leaf [o17x1968])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0193 : Tree := (.leaf [o17x1968])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0194 : Tree := (.split [o17x1625,o17x2102] q17x2f1_part_0190
    q17x2f1_part_0191 q17x2f1_part_0192 q17x2f1_part_0193)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0195 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0196 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0197 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0198 : Tree := (.leaf [o17x1891])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0199 : Tree := (.split [o17x1968,o17x1896,o17x1897,o17x1899]
    q17x2f1_part_0195 q17x2f1_part_0196 q17x2f1_part_0197 q17x2f1_part_0198)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0200 : Tree := (.split [o17x1833, o17x2098, o17x2099,
    o17x2091, o17x1821, o17x1935, o17x1846, o17x1960,
   o17x1823, o17x2094, o17x1936, o17x1841, o17x1817, o17x2068, o17x2064, o17x1837, o17x2003,
   o17x2035, o17x1803, o17x2022, o17x2100, o17x2097, o17x1956, o17x2092, o17x2089, o17x2069,
   o17x2087, o17x1971, o17x2036, o17x2016, o17x1969, o17x1982] q17x2f1_part_0184 q17x2f1_part_0189
    q17x2f1_part_0194 q17x2f1_part_0199)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0201 : Tree := (.leaf [o17x1841,
   o17x1923, o17x1940])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0202 : Tree := (.leaf [o17x2000,o17x1841,o17x1940])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0203 : Tree := (.leaf [o17x2000,o17x1841])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0204 : Tree := (.leaf [o17x1923,o17x1940,o17x1946])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0205 : Tree := (.split [o17x1589, o17x1846, o17x1922,
    o17x1817, o17x1888, o17x1924, o17x1891] q17x2f1_part_0201 q17x2f1_part_0202 q17x2f1_part_0203
    q17x2f1_part_0204)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0206 : Tree := (.leaf [o17x1883, o17x1924, o17x2027])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0207 : Tree := (.leaf [o17x2063,o17x2019,o17x1924])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0208 : Tree := (.leaf [o17x2063,o17x1803,o17x2089,o17x2093])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0209 : Tree := (.leaf [o17x2019,o17x1883,o17x1924,o17x2027])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0210 : Tree := (.split [o17x1754, o17x1846, o17x2000,
    o17x2068, o17x2004, o17x1967, o17x2035, o17x2013,
   o17x2015, o17x2018] q17x2f1_part_0206 q17x2f1_part_0207 q17x2f1_part_0208 q17x2f1_part_0209)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0211 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0212 : Tree := (.leaf [o17x2098,o17x2093])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0213 : Tree := (.leaf [o17x2098,o17x1891,o17x2093])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0214 : Tree := (.leaf [o17x1891,o17x2004])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0215 : Tree := (.split [o17x1833, o17x1846, o17x1883,
    o17x2000, o17x1841, o17x1817, o17x2068, o17x1967,
   o17x2035, o17x2103, o17x2013, o17x2097, o17x2089] q17x2f1_part_0211 q17x2f1_part_0212
    q17x2f1_part_0213 q17x2f1_part_0214)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0216 : Tree := (.leaf [o17x1589, o17x1846,
   o17x1972])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0217 : Tree := (.leaf [o17x1754,o17x2019,o17x2038,o17x2024])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0218 : Tree := (.leaf [o17x1833,o17x1846,o17x1891])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0219 : Tree := (.leaf
    [o17x1880,o17x2019,o17x1953,o17x1893,o17x2023])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0220 : Tree := (.split [o17x1883, o17x2000, o17x1922,
    o17x1817, o17x1888, o17x2051, o17x1924, o17x1940,
   o17x1895, o17x1967, o17x2009, o17x2026, o17x1946, o17x2027] q17x2f1_part_0216 q17x2f1_part_0217
    q17x2f1_part_0218 q17x2f1_part_0219)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0221 : Tree := (.split [o17x1968, o17x1919, o17x1882,
    o17x1935, o17x1960, o17x2075, o17x1938, o17x1939,
   o17x1932, o17x2020, o17x1894, o17x2003, o17x1942, o17x1896, o17x1897, o17x1898, o17x1899,
   o17x1903, o17x2022, o17x1906, o17x1943, o17x2032, o17x2025, o17x2036, o17x1969] q17x2f1_part_0205
    q17x2f1_part_0210 q17x2f1_part_0215 q17x2f1_part_0220)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0222 : Tree := (.split [o17x1918, o17x1881, o17x1937,
    o17x1886, o17x2078, o17x2079, o17x1966, o17x2080,
   o17x2001, o17x2002, o17x1954, o17x1941, o17x1962, o17x1900, o17x2081, o17x2082, o17x2044,
   o17x2041, o17x2058, o17x2083, o17x2012, o17x2084, o17x2085, o17x1911, o17x1912, o17x1931,
   o17x1981, o17x1957, o17x2028, o17x2029, o17x1930, o17x1915] q17x2f1_part_0162 q17x2f1_part_0179
    q17x2f1_part_0200 q17x2f1_part_0221)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0223 : Tree := (.leaf [o17x1596,
   o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0224 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0225 : Tree := (.leaf [o17x2117,o17x2011,o17x2118])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0226 : Tree := (.leaf [o17x2119,o17x2118])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0227 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0228 : Tree := (.split [o17x1968, o17x1972, o17x2051,
    o17x2114, o17x1898, o17x2115, o17x2116, o17x1793] q17x2f1_part_0224 q17x2f1_part_0225
    q17x2f1_part_0226 q17x2f1_part_0227)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0229 : Tree := (.leaf [o17x1596, o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0230 : Tree := (.leaf [o17x2122,o17x1976,o17x2114,o17x2115])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0231 : Tree := (.leaf [o17x2122,o17x1922])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0232 : Tree := (.leaf [o17x1596,o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0233 : Tree := (.split [o17x1972, o17x2051, o17x1925,
    o17x1898, o17x1900, o17x2116, o17x2119, o17x2118,
   o17x1909, o17x2120, o17x2121] q17x2f1_part_0229 q17x2f1_part_0230 q17x2f1_part_0231
    q17x2f1_part_0232)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0234 : Tree := (.leaf [o17x1596,o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0235 : Tree := (.split [o17x1768, o17x1880, o17x1881,
    o17x1882, o17x1883, o17x1884,
   o17x1762, o17x1886, o17x1889, o17x1994, o17x1891, o17x2046, o17x1897, o17x2108, o17x1904,
   o17x2054, o17x2109, o17x2110, o17x2111, o17x1955, o17x1989, o17x2112, o17x1944, o17x1945,
   o17x1992, o17x2113, o17x1964, o17x1914, o17x1958, o17x1930, o17x1975] q17x2f1_part_0223
    q17x2f1_part_0228 q17x2f1_part_0233 q17x2f1_part_0234)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0236 : Tree := (.leaf [o17x1880, o17x1882,
   o17x2108])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0237 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0238 : Tree := (.leaf [o17x1880,o17x1882])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0239 : Tree := (.leaf [o17x2074,o17x1880])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0240 : Tree := (.split [o17x1994, o17x1897, o17x2128,
    o17x2031, o17x1945, o17x2129] q17x2f1_part_0236 q17x2f1_part_0237 q17x2f1_part_0238
    q17x2f1_part_0239)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0241 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0242 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0244 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0245 : Tree := (.split [o17x2074,o17x1710,o17x1741,o17x1994]
    q17x2f1_part_0241 q17x2f1_part_0242 q17x2f1_part_0243 q17x2f1_part_0244)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0246 : Tree := (.leaf [o17x1882])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0247 : Tree := (.leaf [o17x2074,o17x1882])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0248 : Tree := (.leaf [o17x1882])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0249 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0250 : Tree := (.split
    [o17x1741,o17x2000,o17x1897,o17x1898,o17x2023,o17x1945,o17x2129] q17x2f1_part_0246
    q17x2f1_part_0247 q17x2f1_part_0248 q17x2f1_part_0249)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0251 : Tree := (.leaf [o17x1880])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0252 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0253 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0254 : Tree := (.leaf [o17x2130])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0255 : Tree := (.split [o17x2074,o17x1710,o17x1741,o17x1994]
    q17x2f1_part_0251 q17x2f1_part_0252 q17x2f1_part_0253 q17x2f1_part_0254)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0256 : Tree := (.split [o17x1768, o17x1968, o17x1881,
    o17x1767, o17x2019, o17x1883, o17x1762, o17x1972,
   o17x2051, o17x1939, o17x2004, o17x1967, o17x2046, o17x1738, o17x2054, o17x2123, o17x2011,
   o17x2124, o17x2111, o17x2125, o17x2057, o17x2012, o17x2013, o17x2126, o17x2127] q17x2f1_part_0240
    q17x2f1_part_0245 q17x2f1_part_0250 q17x2f1_part_0255)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0257 : Tree := (.leaf [o17x1937, o17x2119, o17x2054,
   o17x1974])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0258 : Tree := (.leaf
    [o17x1937,o17x2114,o17x2054,o17x2011,o17x2013])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0259 : Tree := (.leaf [o17x2033,o17x1937,o17x2013,o17x1974])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0260 : Tree := (.leaf [o17x2114,o17x2054,o17x1974])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0261 : Tree := (.split [o17x1880, o17x1922, o17x1889,
    o17x1891, o17x2046, o17x2110,
   o17x1955, o17x1944, o17x2121, o17x1964, o17x1975] q17x2f1_part_0257 q17x2f1_part_0258
    q17x2f1_part_0259 q17x2f1_part_0260)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0262 : Tree := (.leaf [o17x1880, o17x1955])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0263 : Tree := (.leaf [o17x1918,o17x2023])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0264 : Tree := (.leaf [o17x1918,o17x2023])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0265 : Tree := (.leaf [o17x1994,o17x2124,o17x2056,o17x2023])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0266 : Tree := (.split [o17x1968, o17x1767, o17x2019,
    o17x2000, o17x2003, o17x1967, o17x2046, o17x2011,
   o17x2013] q17x2f1_part_0262 q17x2f1_part_0263 q17x2f1_part_0264 q17x2f1_part_0265)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0267 : Tree := (.leaf [o17x1889, o17x1954, o17x2046])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0268 : Tree := (.leaf [o17x2000,o17x1954,o17x2023])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0269 : Tree := (.leaf [o17x2000,o17x1954])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0270 : Tree := (.leaf [o17x2046])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0271 : Tree := (.split [o17x1880, o17x2019, o17x2033,
    o17x2003, o17x1967, o17x2132, o17x2011, o17x1955,
   o17x2013, o17x1944, o17x2121] q17x2f1_part_0267 q17x2f1_part_0268 q17x2f1_part_0269
    q17x2f1_part_0270)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0272 : Tree := (.leaf [o17x2108, o17x2110])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0273 : Tree := (.leaf [o17x2019,o17x2124])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0274 : Tree := (.leaf [o17x2019,o17x2110])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0275 : Tree := (.leaf [o17x2108,o17x2110])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0276 : Tree := (.split [o17x1968, o17x1880, o17x2033,
    o17x2114, o17x1994, o17x1967, o17x2046, o17x2054,
   o17x2011, o17x2013, o17x1944] q17x2f1_part_0272 q17x2f1_part_0273 q17x2f1_part_0274
    q17x2f1_part_0275)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0277 : Tree := (.split [o17x1768, o17x2122, o17x1881,
    o17x1882, o17x1762, o17x1886, o17x1972, o17x1976,
   o17x2051, o17x1939, o17x2004, o17x1942, o17x1896, o17x1897, o17x1898, o17x2031, o17x1904,
   o17x2116, o17x2111, o17x2125, o17x2118, o17x2032, o17x1909, o17x2131, o17x1945, o17x1958,
   o17x1930, o17x2129] q17x2f1_part_0261 q17x2f1_part_0266 q17x2f1_part_0271 q17x2f1_part_0276)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0278 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0279 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0280 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0281 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0282 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0283 : Tree := (.split [o17x2134,o17x2011] q17x2f1_part_0279
    q17x2f1_part_0280 q17x2f1_part_0281 q17x2f1_part_0282)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0284 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0285 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0286 : Tree := (.leaf [o17x1896])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0287 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0288 : Tree := (.split [o17x2011] q17x2f1_part_0284
    q17x2f1_part_0285 q17x2f1_part_0286 q17x2f1_part_0287)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0289 : Tree := (.leaf [o17x1596])
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0290 : Tree := (.split [o17x1768, o17x2074, o17x1968,
    o17x1880, o17x1881, o17x1762, o17x1972, o17x2114,
   o17x1994, o17x2046, o17x1897, o17x2133, o17x2108, o17x1738, o17x2125, o17x1945, o17x2129]
    q17x2f1_part_0278 q17x2f1_part_0283 q17x2f1_part_0288 q17x2f1_part_0289)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0291 : Tree := (.split [o17x1919, o17x1920, o17x1935,
    o17x1978, o17x2075, o17x2030, o17x1970, o17x1986,
   o17x2079, o17x1938, o17x1932, o17x1924, o17x1940, o17x2020, o17x2080, o17x2034, o17x2021,
   o17x2070, o17x2071, o17x1973, o17x2104, o17x2105, o17x1963, o17x2007, o17x2009, o17x2062,
   o17x1988, o17x1908, o17x2014, o17x2026, o17x1990, o17x2106, o17x2073, o17x2028, o17x1951,
   o17x1916, o17x2107] q17x2f1_part_0235 q17x2f1_part_0256 q17x2f1_part_0277 q17x2f1_part_0290)
/-- Generated certificate helper. -/
noncomputable def q17x2f1_part_0292 : Tree := (.split [] q17x2f1_part_0068 q17x2f1_part_0145
    q17x2f1_part_0222 q17x2f1_part_0291)

/-- Generated certificate tree. -/
noncomputable def q17x2f1 : Tree := q17x2f1_part_0292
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
