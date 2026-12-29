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


/-- Subdivision tree `q17x2f4` for the tripleq17x2face4 case. -/
noncomputable def q17x2f4 : Tree :=
  (.split [] (.split [o17x1596, o17x1568, o17x2160, o17x2195, o17x1571, o17x1541, o17x1573,
    o17x1871, o17x1543, o17x1599, o17x1548, o17x2034, o17x1550, o17x1732, o17x1577, o17x1771,
    o17x1581, o17x1637, o17x1787, o17x1601, o17x1583, o17x1867, o17x1878, o17x1857, o17x1868,
    o17x2276, o17x1849, o17x2277, o17x1564, o17x1814, o17x1850, o17x2164] (.split [o17x1567,
    o17x1537, o17x1570, o17x1539, o17x1598, o17x2130, o17x1545, o17x1574, o17x1549, o17x1575,
    o17x1576, o17x2278, o17x1586, o17x1588] (.leaf [o17x1917])
 (.split [o17x1585] (.leaf [o17x1917])
 (.leaf [])
 (.leaf [o17x1917])
 (.leaf [o17x1917]))
 (.leaf [o17x1917])
 (.leaf [o17x1917]))
 (.split [o17x1567, o17x1537, o17x1638, o17x1876, o17x2267, o17x2130, o17x1545, o17x1795,
   o17x1546, o17x1547, o17x1549, o17x1575, o17x1655, o17x1656] (.split [o17x1654, o17x1630,
   o17x1580, o17x1592, o17x1588] (.leaf [o17x1585])
 (.leaf [])
 (.leaf [o17x1917])
 (.leaf [o17x1917]))
 (.split [o17x1609,o17x1630,o17x1592,o17x1653,o17x1588] (.leaf [o17x1654])
 (.leaf [o17x1659])
 (.leaf [o17x1884,o17x1654,o17x2279])
 (.leaf [o17x1659,o17x1654,o17x2279]))
 (.split [o17x1917,o17x1812] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [o17x1986]))
 (.split [o17x1917,o17x1654] (.leaf [o17x1609,o17x1592])
 (.leaf [o17x1986,o17x1659,o17x1592])
 (.leaf [o17x1986])
 (.leaf [o17x1986])))
 (.split [o17x1917, o17x1875, o17x1598, o17x1933, o17x1546, o17x1654, o17x2046, o17x1575,
   o17x1595, o17x1578, o17x1580, o17x2280, o17x2202, o17x2281, o17x1588, o17x2203, o17x1964]
   (.split [o17x1567, o17x1590, o17x1570] (.leaf [o17x1537])
 (.leaf [o17x1537])
 (.leaf [o17x1888,o17x2108])
 (.leaf [o17x1888,o17x2108]))
 (.split [o17x1567,o17x1537,o17x1795,o17x1576] (.leaf [o17x1570,o17x1549])
 (.leaf [o17x1986,o17x2267,o17x1549])
 (.leaf [o17x1570,o17x1920])
 (.leaf [o17x1920,o17x1986,o17x1888,o17x2282]))
 (.split [o17x1570, o17x1920, o17x1888, o17x1984, o17x1576, o17x2283] (.leaf [o17x1590, o17x1823,
   o17x2162])
 (.leaf [o17x1567,o17x1590])
 (.leaf [o17x1590,o17x1978,o17x2284])
 (.leaf [o17x1978,o17x2079,o17x1545]))
 (.split [o17x1920, o17x1986, o17x1888, o17x1545, o17x2171, o17x1984] (.leaf [o17x1567, o17x1570,
   o17x1779, o17x1576])
 (.leaf [o17x1567,o17x1795,o17x1779,o17x1977,o17x1956])
 (.leaf [o17x2079,o17x1923,o17x1576,o17x1874,o17x1956])
 (.leaf [o17x1567,o17x1923,o17x1977,o17x1956])))
 (.split [o17x1567, o17x1917, o17x1884, o17x1986, o17x2267, o17x1598, o17x1933, o17x2130,
   o17x1654, o17x1893, o17x1595, o17x1855, o17x2280, o17x1656] (.split [o17x1537, o17x1876,
   o17x1795, o17x2046, o17x1579, o17x1580] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x1537,o17x1920,o17x1876] (.leaf [o17x1795])
 (.leaf [o17x1795,o17x1862])
 (.leaf [o17x1795])
 (.leaf [o17x1880]))
 (.split [o17x1920,o17x1923,o17x1894,o17x2285,o17x2202] (.leaf [o17x1537])
 (.leaf [o17x1537])
 (.leaf [o17x1580])
 (.leaf []))
 (.split [o17x1716,o17x1920,o17x1876,o17x1923] (.leaf [])
 (.leaf [o17x1880])
 (.leaf [o17x1880])
 (.leaf [o17x1880]))))
 (.split [o17x1567, o17x1537, o17x2161, o17x1638, o17x1876, o17x1607, o17x1572, o17x2267,
   o17x1737, o17x1629, o17x1893, o17x1687, o17x1575, o17x1650, o17x2286, o17x1726, o17x1581,
   o17x1642, o17x1555, o17x1763, o17x2287, o17x1694, o17x2235, o17x2288, o17x1722, o17x1793,
   o17x1656, o17x1826, o17x1867, o17x1586, o17x1587, o17x1864] (.split [o17x1596, o17x1568,
   o17x2195, o17x1541, o17x1573, o17x1659, o17x1599, o17x1658, o17x1668, o17x1609, o17x1688,
   o17x1984, o17x1601, o17x1861] (.split [o17x1545, o17x1546, o17x1657, o17x1592, o17x1653]
   (.leaf [o17x1549])
 (.leaf [o17x1862])
 (.leaf [o17x1862,o17x1549,o17x2289])
 (.leaf [o17x1986,o17x1862,o17x2289]))
 (.split [o17x1545,o17x1862,o17x1657,o17x1592,o17x1653] (.leaf [])
 (.leaf [o17x1866])
 (.leaf [o17x2074])
 (.leaf [o17x2074]))
 (.split [o17x2074,o17x1862] (.leaf [o17x1884,o17x1549,o17x1653])
 (.leaf [o17x1546,o17x1653])
 (.leaf [o17x1884])
 (.leaf [o17x1884]))
 (.split [o17x2074,o17x1862] (.leaf [])
 (.leaf [])
 (.leaf [o17x1884])
 (.leaf [])))
 (.split [o17x1596, o17x1568, o17x1660, o17x1594, o17x1659, o17x1599, o17x1658, o17x1859,
   o17x2290, o17x1984, o17x2207, o17x1657, o17x1787, o17x1865] (.split [o17x1866] (.leaf [])
 (.leaf [o17x2074])
 (.leaf [o17x2074])
 (.leaf [o17x2074]))
 (.leaf [o17x2074])
 (.leaf [o17x2074])
 (.leaf [o17x2074]))
 (.split [o17x1596, o17x1917, o17x2195, o17x1884, o17x1986, o17x1658, o17x1862, o17x2034,
   o17x2290, o17x2134, o17x1984, o17x1601, o17x1560, o17x2291] (.split [o17x1568, o17x1880,
   o17x1573] (.leaf [o17x1795, o17x1654])
 (.leaf [o17x1668])
 (.leaf [o17x1920])
 (.leaf [o17x1668]))
 (.split [o17x1568,o17x1573,o17x1923,o17x1668,o17x1657,o17x2274] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x1880,o17x1603,o17x1573,o17x2046] (.leaf [o17x1920])
 (.leaf [])
 (.leaf [o17x1920])
 (.leaf [o17x1920]))
 (.split [o17x1880,o17x2021,o17x2046,o17x2274,o17x2292] (.leaf [o17x1568])
 (.leaf [o17x1568])
 (.leaf [])
 (.leaf [o17x1877])))
 (.split [o17x1917, o17x1569, o17x1923, o17x1599, o17x1658, o17x1609, o17x1862, o17x2290,
   o17x2134, o17x1657, o17x2274, o17x2293, o17x2205, o17x1582, o17x1955, o17x1877, o17x1872,
   o17x2291] (.split [o17x1596, o17x1568, o17x1668, o17x1865] (.leaf [o17x2195, o17x1884,
   o17x1659])
 (.leaf [o17x1660,o17x1659])
 (.leaf [o17x1880,o17x1884,o17x2030,o17x2294])
 (.leaf [o17x1880,o17x1660]))
 (.split [o17x1596,o17x1739,o17x1660] (.leaf [o17x1568])
 (.leaf [o17x1568])
 (.leaf [o17x2030,o17x1927])
 (.leaf [o17x2030,o17x1927]))
 (.split [o17x1880, o17x1884, o17x2030, o17x2130, o17x2243, o17x1630] (.leaf [o17x1596, o17x1668,
   o17x1670, o17x2119, o17x2054])
 (.leaf [o17x1596,o17x1660,o17x1670,o17x1865])
 (.leaf [o17x1596,o17x2046,o17x2119,o17x2054])
 (.leaf [o17x1885,o17x2046,o17x2119,o17x2054,o17x1620]))
 (.split [o17x1880,o17x1660,o17x2030,o17x2130,o17x2278,o17x1865] (.leaf [o17x1596,o17x1739])
 (.leaf [o17x1739,o17x1663,o17x1786])
 (.leaf [o17x1883,o17x1885,o17x1630])
 (.leaf [o17x1739,o17x1883,o17x1736]))))
 (.split [o17x1596, o17x2074, o17x1920, o17x1935, o17x2195, o17x1571, o17x1986, o17x2079,
   o17x1923, o17x1994, o17x2020, o17x2236, o17x1654, o17x1893, o17x2046, o17x1984, o17x1926,
   o17x1927, o17x2108, o17x2275, o17x2282, o17x2295, o17x2022, o17x2280, o17x2285, o17x2202,
   o17x2296, o17x1861, o17x1620, o17x2292, o17x2143, o17x1993, o17x1964, o17x1952] (.split
   [o17x2099, o17x1875, o17x2160, o17x1978, o17x1543, o17x1598, o17x1933, o17x1925, o17x2163,
   o17x1732, o17x1578, o17x2284, o17x2097, o17x2085, o17x1849, o17x2277, o17x1879] (.split
   [o17x1918, o17x1805] (.leaf [o17x1568])
 (.leaf [o17x1568])
 (.leaf [o17x1821])
 (.leaf [o17x1568]))
 (.split [o17x1567,o17x1977] (.leaf [o17x1918])
 (.leaf [o17x1580,o17x2276])
 (.leaf [o17x1918])
 (.leaf [o17x1918]))
 (.split [o17x1589] (.leaf [])
 (.leaf [o17x1567])
 (.leaf [])
 (.leaf [o17x1567]))
 (.leaf [o17x1589,o17x1567]))
 (.split [o17x1567, o17x1884, o17x1737, o17x1598, o17x2130, o17x1894, o17x2082, o17x1977,
   o17x2297] (.split [o17x1603, o17x1888, o17x1849] (.leaf [o17x2097, o17x1956])
 (.leaf [o17x1891])
 (.leaf [o17x1918,o17x1891,o17x2284])
 (.leaf [o17x1880,o17x2110]))
 (.split [o17x1880,o17x1603] (.leaf [o17x1849])
 (.leaf [o17x1716])
 (.leaf [o17x2110,o17x1849])
 (.leaf [o17x1716]))
 (.split [o17x1918,o17x1891,o17x2284,o17x1956] (.leaf [o17x1589])
 (.leaf [o17x1603])
 (.leaf [o17x1589])
 (.leaf [o17x1589]))
 (.split [o17x1880,o17x1882,o17x2267,o17x1862,o17x2110] (.leaf [o17x1603])
 (.leaf [o17x1603])
 (.leaf [o17x1589])
 (.leaf [o17x1589])))
 (.leaf [o17x1589,o17x1567])
 (.split [o17x1567, o17x1880, o17x1882, o17x1978, o17x1884, o17x1737, o17x1862, o17x2062,
   o17x2110, o17x1949] (.leaf [o17x1589])
 (.leaf [o17x1589])
 (.leaf [o17x1589])
 (.leaf [o17x1589])))
 (.split [o17x1567, o17x1917, o17x1880, o17x1882, o17x1884, o17x1885, o17x2267, o17x1737,
   o17x1923, o17x2130, o17x2165, o17x1862, o17x2034, o17x2046, o17x1925, o17x1899, o17x1927,
   o17x2133, o17x2108, o17x2274, o17x2298, o17x1655, o17x1874, o17x2211, o17x2285, o17x1955,
   o17x2112, o17x2131, o17x2025, o17x2204, o17x2294, o17x2299, o17x2291, o17x2292] (.split
   [o17x1596, o17x1571, o17x1986, o17x2021, o17x2290, o17x1984, o17x2006, o17x2119, o17x2300]
   (.split [o17x1716, o17x1920] (.leaf [o17x1603])
 (.leaf [o17x1763])
 (.leaf [o17x1603])
 (.leaf [o17x1763,o17x1959]))
 (.split [o17x1716,o17x2030,o17x1763] (.leaf [o17x1973])
 (.leaf [o17x2054,o17x2040])
 (.leaf [o17x1920,o17x1959])
 (.leaf [o17x1968,o17x1973,o17x2054]))
 (.split [o17x1920,o17x1935,o17x2195,o17x1654,o17x1959] (.leaf [o17x1716])
 (.leaf [o17x1716])
 (.leaf [o17x1768])
 (.leaf [o17x1768]))
 (.split [o17x1968,o17x1973,o17x2054] (.leaf [o17x1716])
 (.leaf [o17x1768])
 (.leaf [o17x1768])
 (.leaf [o17x1768])))
 (.split [o17x1569, o17x2161, o17x2047, o17x1883, o17x1607, o17x1994, o17x2290, o17x2134,
   o17x1650, o17x2234, o17x2008, o17x2054, o17x2040, o17x1763, o17x1582, o17x2288, o17x2273,
   o17x1872] (.split [o17x1596, o17x2119] (.leaf [o17x2287, o17x1877])
 (.leaf [o17x1968])
 (.leaf [o17x1968])
 (.leaf [o17x1968]))
 (.split [o17x1968,o17x1724] (.leaf [o17x1537])
 (.leaf [o17x1537])
 (.leaf [o17x1537])
 (.leaf [o17x1792]))
 (.leaf [o17x1596,o17x1768])
 (.split [o17x1768] (.leaf [o17x1596])
 (.leaf [])
 (.leaf [o17x1596])
 (.leaf [])))
 (.split [o17x1596, o17x1920, o17x1935, o17x1883, o17x1571, o17x1986, o17x1654, o17x2111,
   o17x1913, o17x1959] (.leaf [o17x1768])
 (.leaf [o17x1768])
 (.leaf [o17x1768])
 (.leaf [o17x1768]))
 (.leaf [o17x1596,o17x1768])))
theorem okq17x2f4 : (covered 17 dirs17 (1, 0, 3) (0, 0, 1) (1, 1, 0) q17x2f4 |||
  (sunMask% [
      "308z237/80680000000018z17/a4z18/cz17/4z23/400004z23/402000001z73/40002000001z1",
      "5/a41z13/12000041000008z13/5z37/28z48/2400008z126/cz22/8z2071/504z272/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
