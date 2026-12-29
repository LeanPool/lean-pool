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


/-- Subdivision tree `q17x2f3` for the tripleq17x2face3 case. -/
noncomputable def q17x2f3 : Tree :=
  (.split [] (.split [o17x1739, o17x1660, o17x1786, o17x1664, o17x1712, o17x1862, o17x1859,
    o17x2206, o17x1611, o17x1724, o17x2207, o17x1782, o17x2208, o17x2209, o17x1787, o17x1763,
    o17x2210, o17x2211, o17x2212, o17x2213, o17x1652, o17x2214, o17x2215, o17x2120, o17x1788,
    o17x1656, o17x1696, o17x1877, o17x2216, o17x2059, o17x1725, o17x2217, o17x1869, o17x2218,
    o17x2219, o17x1870] (.leaf [o17x1596, o17x1768, o17x1568, o17x1537, o17x1875])
 (.split [o17x1768, o17x1568, o17x1792, o17x1661, o17x1829, o17x2037, o17x1762, o17x1717,
   o17x2114, o17x1659, o17x1547, o17x1669, o17x1743, o17x2133, o17x1657, o17x2220, o17x1612,
   o17x1613, o17x1856, o17x1556, o17x1733, o17x1769, o17x1750] (.leaf [o17x1596, o17x1537])
 (.leaf [o17x1596,o17x1720,o17x1751])
 (.leaf [o17x1596,o17x1537])
 (.leaf [o17x1596,o17x1537]))
 (.split [o17x1768, o17x2117, o17x1792, o17x1999, o17x2037, o17x1876, o17x2221, o17x1853,
   o17x1717, o17x1572, o17x1709, o17x2114, o17x2038, o17x1622, o17x1666, o17x1667, o17x1547,
   o17x1764, o17x2222, o17x2223, o17x2133, o17x1726, o17x2220, o17x2115, o17x2011, o17x2224,
   o17x1695, o17x1775, o17x2225, o17x2226, o17x2127, o17x2227, o17x2228, o17x2229] (.split
   [o17x1537, o17x1661, o17x1669, o17x1650, o17x1694, o17x1678, o17x2230] (.leaf [o17x1596])
 (.leaf [o17x1596])
 (.leaf [])
 (.leaf [o17x1596]))
 (.split [o17x1661, o17x1829, o17x1594, o17x1638, o17x1762, o17x1627, o17x1669, o17x1613,
   o17x1556, o17x1678, o17x2230] (.leaf [o17x1596])
 (.leaf [o17x1596])
 (.leaf [])
 (.leaf []))
 (.split [o17x2074, o17x2122, o17x1627, o17x1669, o17x1650, o17x1721] (.leaf [o17x1992, o17x2231,
   o17x2230])
 (.leaf [o17x2049,o17x1742])
 (.leaf [o17x1970,o17x2049,o17x1742])
 (.leaf [o17x1767,o17x2049,o17x2232]))
 (.split [o17x2074,o17x2122,o17x1924,o17x2232,o17x1650,o17x1992,o17x1975] (.leaf [o17x2161])
 (.leaf [o17x2230])
 (.leaf [o17x1968])
 (.leaf [o17x1968])))
 (.split [o17x2074, o17x2161, o17x2047, o17x1875, o17x2160, o17x1876, o17x1572, o17x1737,
   o17x2233, o17x1599, o17x1629, o17x1609, o17x2232, o17x1650, o17x2223, o17x2234, o17x1738,
   o17x1694, o17x2235, o17x1736, o17x1640] (.split [o17x1596, o17x1642] (.leaf [o17x1568])
 (.leaf [o17x1768])
 (.leaf [o17x1768])
 (.leaf [o17x2128,o17x2225]))
 (.leaf [o17x1596,o17x1768])
 (.leaf [o17x1768,o17x1792])
 (.split [o17x1537,o17x2236,o17x1927,o17x1642,o17x1722] (.leaf [o17x1717])
 (.leaf [o17x1968,o17x1717])
 (.leaf [o17x1968,o17x1717])
 (.leaf [o17x1968,o17x2130]))))
 (.split [o17x1768, o17x1792, o17x2048, o17x1829, o17x1711, o17x2019, o17x1741, o17x2037,
   o17x1762, o17x1627, o17x1713, o17x1622, o17x1666, o17x1859, o17x1743, o17x1744, o17x2237,
   o17x1745, o17x2133, o17x1720, o17x1729, o17x1613, o17x2238, o17x1721, o17x1791, o17x1676,
   o17x1733, o17x2239, o17x2240, o17x2241, o17x2216, o17x2059, o17x2231, o17x1749, o17x1834,
   o17x1870] (.split [o17x1710, o17x1660, o17x1740, o17x1594, o17x1638, o17x1665, o17x1712,
   o17x2242, o17x2243, o17x1790, o17x1669, o17x1672, o17x2223, o17x1726, o17x1615, o17x1763,
   o17x2011, o17x1694, o17x1769, o17x1725, o17x1750, o17x1785, o17x1751, o17x2219] (.leaf
   [o17x1686, o17x1546, o17x1687, o17x1612])
 (.leaf [o17x1686,o17x1546,o17x1687,o17x1704])
 (.split [o17x1687,o17x2244,o17x2245] (.leaf [o17x1546])
 (.leaf [o17x1681])
 (.leaf [])
 (.leaf [o17x2226]))
 (.split [o17x1568,o17x1764,o17x2246] (.leaf [o17x1686,o17x1546])
 (.leaf [o17x1686,o17x1546])
 (.leaf [o17x2244,o17x2226])
 (.leaf [o17x1546,o17x1556])))
 (.split [o17x1739, o17x1660, o17x1740, o17x1686, o17x1594, o17x1723, o17x1606, o17x1702,
   o17x1712, o17x1755, o17x1758, o17x1704, o17x1726, o17x1615, o17x1759, o17x1695, o17x1756,
   o17x2247, o17x2127, o17x1751] (.leaf [o17x1638, o17x2223, o17x1763, o17x1681])
 (.split [o17x1754,o17x2223,o17x1728,o17x1763] (.leaf [o17x1638])
 (.leaf [])
 (.leaf [o17x2219])
 (.leaf [o17x2219]))
 (.split [o17x1754,o17x2038,o17x1763,o17x2219] (.leaf [o17x2223])
 (.leaf [o17x2223])
 (.leaf [])
 (.leaf [o17x2223]))
 (.split [o17x2223,o17x1728,o17x1763,o17x2219] (.leaf [o17x1681])
 (.leaf [o17x1754])
 (.leaf [o17x1754])
 (.leaf [])))
 (.split [o17x1754, o17x1739, o17x1740, o17x1594, o17x1818, o17x1723, o17x1976, o17x1939,
   o17x2038, o17x2242, o17x1755, o17x1758, o17x2245, o17x1695, o17x2226, o17x1785, o17x1751,
   o17x2219] (.leaf [o17x1999, o17x1702, o17x1726, o17x2011])
 (.split [o17x1702,o17x1728,o17x1726] (.leaf [o17x2011])
 (.leaf [])
 (.leaf [])
 (.leaf [o17x2011]))
 (.split [o17x1702,o17x1765] (.leaf [o17x1999])
 (.leaf [o17x1824,o17x1728])
 (.leaf [o17x1615])
 (.leaf [o17x1999]))
 (.split [o17x1999,o17x1726,o17x2011] (.leaf [o17x1702])
 (.leaf [o17x1702])
 (.leaf [o17x1702])
 (.leaf [])))
 (.split [o17x1739, o17x1999, o17x1717, o17x2038, o17x1712, o17x2242, o17x1755, o17x1667,
   o17x1742, o17x2243, o17x1790, o17x1764, o17x1611, o17x2222, o17x1758, o17x2245, o17x1726,
   o17x1763, o17x2011, o17x1695, o17x1769, o17x2226, o17x2127, o17x2227, o17x2219] (.split
   [o17x1660, o17x1740, o17x1638, o17x1976, o17x1669, o17x2223, o17x1631, o17x1725, o17x1785]
   (.leaf [o17x1661, o17x1556])
 (.leaf [o17x1723,o17x2244])
 (.leaf [o17x1723,o17x2244])
 (.leaf [o17x2117]))
 (.split [o17x1740, o17x1594, o17x1638, o17x1723, o17x1976, o17x1669, o17x2244, o17x2223,
   o17x1785] (.leaf [o17x1660, o17x1672])
 (.leaf [o17x1818])
 (.leaf [o17x1818])
 (.leaf [o17x1660]))
 (.split [o17x1740, o17x1976, o17x1939, o17x2244, o17x2248, o17x1785, o17x1751] (.leaf [o17x1660,
   o17x1876])
 (.leaf [o17x1754,o17x1818])
 (.leaf [o17x1754])
 (.leaf [o17x1876,o17x1669,o17x1725]))
 (.split [o17x1660, o17x1876, o17x2049, o17x1976, o17x1669, o17x2244, o17x2007, o17x2209,
   o17x1725] (.leaf [o17x2117, o17x1650])
 (.leaf [o17x1740,o17x2248])
 (.leaf [o17x1939,o17x1738,o17x2248,o17x2249,o17x2250])
 (.leaf [o17x2074,o17x1650]))))
 (.split [o17x1768, o17x1710, o17x1741, o17x2033, o17x2037, o17x1762, o17x2221, o17x2049,
   o17x1757, o17x1972, o17x1976, o17x1939, o17x2038, o17x1755, o17x2243, o17x2003, o17x1758,
   o17x2251, o17x2245, o17x1770, o17x2252, o17x2076, o17x2253, o17x2055, o17x1695, o17x1906,
   o17x1835, o17x2250, o17x2226, o17x2254, o17x1834, o17x1870, o17x2255] (.split [o17x1792,
   o17x1711, o17x2019, o17x1999, o17x1666, o17x1742, o17x1790, o17x2222, o17x1745, o17x1738,
   o17x2256, o17x2257, o17x2011, o17x2258, o17x2127] (.split [o17x2122, o17x1627, o17x1876,
   o17x1924, o17x1622, o17x1667, o17x1859, o17x2004, o17x1611, o17x1721, o17x2248, o17x2259,
   o17x2249] (.leaf [o17x2074, o17x1968, o17x1660])
 (.leaf [o17x1660,o17x1829,o17x1669,o17x2237])
 (.leaf [o17x1968,o17x2260,o17x2023])
 (.leaf [o17x2074,o17x1968,o17x1660]))
 (.split [o17x1627, o17x2051, o17x2242, o17x1622, o17x1667, o17x1689, o17x1743, o17x1726,
   o17x2077, o17x1721, o17x2261, o17x2248, o17x2023, o17x1733, o17x2059] (.leaf [o17x1740,
   o17x1829, o17x1876])
 (.leaf [o17x1754,o17x1829,o17x1785,o17x1751])
 (.leaf [o17x1754,o17x1968])
 (.leaf [o17x1754,o17x1968]))
 (.split [o17x1754,o17x1968,o17x1627,o17x1859,o17x2077,o17x2059,o17x2107] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x1968, o17x2260, o17x1883, o17x1876, o17x2051, o17x1967, o17x2077, o17x2248,
   o17x2023] (.leaf [o17x2074, o17x1627])
 (.leaf [o17x2074,o17x1627])
 (.leaf [o17x2074,o17x2039])
 (.leaf [o17x2074])))
 (.split [o17x1754, o17x1792, o17x1711, o17x2019, o17x1627, o17x2051, o17x1859, o17x2222,
   o17x2237, o17x1745, o17x2262, o17x2263, o17x2257, o17x2077, o17x1721, o17x2248, o17x2058,
   o17x2059, o17x2127] (.split [o17x1740, o17x1818, o17x1743] (.leaf [o17x1829, o17x1738,
   o17x1726, o17x2011, o17x1785, o17x1751])
 (.leaf [o17x1829,o17x1702,o17x2011,o17x1751])
 (.leaf [o17x1702,o17x2107])
 (.leaf [o17x1667,o17x1738,o17x2011]))
 (.split [o17x1740,o17x1686,o17x1702,o17x1743,o17x1765] (.leaf [o17x1829,o17x1751])
 (.leaf [o17x1829,o17x1751])
 (.leaf [o17x1776,o17x2094])
 (.leaf []))
 (.split [o17x1740,o17x1686,o17x1702,o17x1743,o17x2107] (.leaf [o17x1765])
 (.leaf [o17x1776,o17x1765])
 (.leaf [o17x1968,o17x1776])
 (.leaf [o17x1968,o17x1776]))
 (.split [o17x1968,o17x2056,o17x2107] (.leaf [o17x1743])
 (.leaf [o17x1743])
 (.leaf [o17x1743])
 (.leaf [o17x2011])))
 (.split [o17x1754, o17x1968, o17x1792, o17x1711, o17x1686, o17x2019, o17x2051, o17x2004,
   o17x2006, o17x2039, o17x2116, o17x2011, o17x2077, o17x2059, o17x1750] (.split [o17x2264]
   (.leaf [o17x1859, o17x2263])
 (.leaf [o17x1859,o17x2263])
 (.leaf [o17x2263])
 (.leaf [o17x1885,o17x2060]))
 (.split [o17x1776,o17x1859,o17x2263] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x2263,o17x2265,o17x2264] (.leaf [o17x1882])
 (.leaf [o17x1776])
 (.leaf [o17x1882])
 (.leaf [o17x1882]))
 (.split [o17x1882,o17x1885,o17x2060] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [])))
 (.split [o17x1968, o17x2260, o17x2019, o17x1999, o17x2075, o17x2051, o17x1924, o17x1892,
   o17x1790, o17x2004, o17x1967, o17x1738, o17x2006, o17x2256, o17x2011, o17x2077, o17x2261,
   o17x2023, o17x2266, o17x2127] (.split [o17x2074, o17x1981] (.leaf [o17x1792, o17x1876,
   o17x1745])
 (.leaf [o17x1745,o17x2039,o17x2059])
 (.leaf [o17x1792,o17x2039,o17x2059])
 (.leaf [o17x1754,o17x1978,o17x2111]))
 (.split [o17x1754,o17x1792,o17x1711,o17x1883,o17x2039,o17x2059] (.leaf [o17x1745])
 (.leaf [o17x1745])
 (.leaf [])
 (.leaf []))
 (.split [o17x1754,o17x1792,o17x1885,o17x2039,o17x1981,o17x2059] (.leaf [])
 (.leaf [])
 (.leaf [o17x1882])
 (.leaf [o17x1978]))
 (.split [o17x1754,o17x2074,o17x1978,o17x1932,o17x2057] (.leaf [o17x2111])
 (.leaf [o17x2039])
 (.leaf [o17x2039,o17x2062])
 (.leaf [o17x2062,o17x2111]))))
 (.split [o17x2074, o17x1968, o17x2047, o17x2075, o17x2267, o17x2233, o17x2268, o17x1924,
   o17x1666, o17x2269, o17x2133, o17x1963, o17x2234, o17x1738, o17x2065, o17x2128, o17x2270,
   o17x2271, o17x2272, o17x2040, o17x2011, o17x2124, o17x2043, o17x1736, o17x2273, o17x1872,
   o17x2225, o17x1708] (.split [o17x1739, o17x1881, o17x1883, o17x1876, o17x1572, o17x1923,
   o17x1932, o17x1994, o17x1933, o17x2243, o17x1579, o17x2274, o17x2111, o17x2235, o17x2205,
   o17x1943, o17x2215] (.leaf [o17x1660, o17x1882, o17x2130, o17x1893])
 (.split [o17x1660,o17x1792] (.leaf [o17x1882,o17x1717,o17x1893])
 (.leaf [o17x1768])
 (.leaf [o17x1768])
 (.leaf [o17x1768]))
 (.split [o17x1768,o17x2130] (.leaf [o17x1660])
 (.leaf [o17x1660])
 (.leaf [o17x1792])
 (.leaf [o17x1880,o17x2014]))
 (.split [o17x1768,o17x1880,o17x1607] (.leaf [o17x1792])
 (.leaf [o17x1792])
 (.leaf [])
 (.leaf [])))
 (.split [o17x1768, o17x1739, o17x1792, o17x1767, o17x2019, o17x1999, o17x1741, o17x1876,
   o17x2221, o17x1853, o17x2038, o17x1994, o17x1755, o17x1790, o17x2059, o17x2266] (.split
   [o17x1660, o17x1883, o17x1923, o17x2111, o17x1992, o17x2216, o17x1725] (.leaf [o17x1881])
 (.leaf [o17x1881])
 (.leaf [o17x1881])
 (.leaf [o17x1881]))
 (.split [o17x1660,o17x2049,o17x1667,o17x2228] (.leaf [o17x1627,o17x1713,o17x1725])
 (.leaf [o17x1829,o17x1972,o17x1742,o17x1721])
 (.leaf [o17x1881,o17x1627])
 (.leaf [o17x1881,o17x1923]))
 (.split [o17x1660,o17x1881,o17x1883,o17x2111] (.leaf [o17x1923])
 (.leaf [o17x1745])
 (.leaf [o17x1923])
 (.leaf [o17x1923]))
 (.split [o17x1881,o17x1883,o17x1923,o17x1622,o17x1579,o17x2111] (.leaf [o17x1660])
 (.leaf [o17x1660])
 (.leaf [o17x1660])
 (.leaf [])))
 (.split [o17x1768, o17x1710, o17x1881, o17x1767, o17x2019, o17x1883, o17x1999, o17x1741,
   o17x2000, o17x1757, o17x1939, o17x1932, o17x2038, o17x1994, o17x1940, o17x2080, o17x2111,
   o17x2014] (.split [o17x1978, o17x1923, o17x2130] (.leaf [])
 (.leaf [])
 (.leaf [o17x1770])
 (.leaf []))
 (.split [o17x2260,o17x1876] (.leaf [o17x1923,o17x2215])
 (.leaf [o17x1792,o17x1923])
 (.leaf [o17x2057])
 (.leaf [o17x1923,o17x2057]))
 (.split [o17x2260,o17x1978,o17x2062,o17x2057] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x1978,o17x1923,o17x2057] (.leaf [o17x2130])
 (.leaf [o17x2130,o17x1770])
 (.leaf [o17x1919])
 (.leaf [o17x1919,o17x2130])))
 (.split [o17x1768, o17x1880, o17x1881, o17x1978, o17x1883, o17x1999, o17x1970, o17x1938,
   o17x1972, o17x1923, o17x1890, o17x1932, o17x2038, o17x1994, o17x2080, o17x2243, o17x2034,
   o17x2071, o17x2046, o17x2134, o17x2054, o17x2123, o17x2111, o17x2112, o17x2014, o17x1992,
   o17x2113] (.split [o17x1710, o17x1882, o17x1572, o17x2275] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [o17x1596]))
 (.split [o17x1710,o17x2108,o17x2275,o17x2215] (.leaf [])
 (.leaf [o17x2019])
 (.leaf [o17x2019])
 (.leaf []))
 (.split [o17x1710,o17x2019,o17x1741,o17x2079,o17x1940] (.leaf [])
 (.leaf [])
 (.leaf [o17x1919])
 (.leaf [o17x1919]))
 (.split [o17x1882,o17x1940,o17x2108,o17x2275,o17x1945,o17x2203] (.leaf [o17x1596])
 (.leaf [o17x1710])
 (.leaf [o17x1596])
 (.leaf [o17x1596])))))
theorem okq17x2f3 : (covered 17 dirs17 (1, 0, 3) (0, -1, 0) (1, 0, 1) q17x2f3 |||
  (sunMask% [
      "2z149/8z158/21cz11/7000000000308z366/210000000004z466/2z114/4z10/9z29/1z74/204",
      "z24/4z38/8z46/2004c000cz29/8800200000004z123/10000000c000000008z578/8z48/8z60/",
      "4z40/1z56/2z54/1000104000000az572/2110000000110000000001z272/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
