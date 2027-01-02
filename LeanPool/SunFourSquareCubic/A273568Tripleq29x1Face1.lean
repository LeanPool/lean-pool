/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x1 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x1f1` for the tripleq29x1face1 case. -/
noncomputable def q29x1f1Part0000 : Tree := (.leaf [o29x1242, o29x1243, o29x1400,
    o29x1390, o29x1816, o29x1817,
    o29x1818])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0001 : Tree := (.leaf [o29x1819,o29x1820,o29x1821,o29x1822])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0002 : Tree := (.leaf [o29x1242,o29x1819,o29x1821])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0003 : Tree := (.leaf [o29x1243,o29x1820,o29x1822])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0004 : Tree := (.split [o29x1294, o29x1295, o29x1660,
    o29x1550, o29x1661,
    o29x1551, o29x1778, o29x1779, o29x1248, o29x1249, o29x1780, o29x1781, o29x1782, o29x1783,
    o29x1256, o29x1257, o29x1784, o29x1785, o29x1786, o29x1787, o29x1788, o29x1789, o29x1790,
    o29x1791, o29x1792, o29x1793, o29x1794, o29x1795, o29x1796, o29x1797, o29x1798, o29x1799,
    o29x1800, o29x1801, o29x1802, o29x1803, o29x1804, o29x1805, o29x1806, o29x1711, o29x1807,
    o29x1808, o29x1809, o29x1616, o29x1810, o29x1811, o29x1812, o29x1813, o29x1403, o29x1814,
    o29x1815, o29x1393] q29x1f1Part0000 q29x1f1Part0001 q29x1f1Part0002 q29x1f1Part0003)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0005 : Tree := (.leaf [o29x1660])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0006 : Tree := (.leaf [o29x1865,o29x1866])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0007 : Tree := (.leaf [o29x1660])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0008 : Tree := (.leaf [o29x1550])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0009 : Tree := (.split [o29x1294, o29x1295, o29x1859,
    o29x1860,
   o29x1861, o29x1862, o29x1863, o29x1864, o29x1793, o29x1796, o29x1798, o29x1801] q29x1f1Part0005
    q29x1f1Part0006 q29x1f1Part0007 q29x1f1Part0008)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0010 : Tree := (.leaf [o29x1294, o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0011 : Tree := (.leaf
    [o29x1894,o29x1895,o29x1866,o29x1896,o29x1897,o29x1898,o29x1899,o29x1900])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0012 : Tree := (.leaf [o29x1294,o29x1295,o29x1894])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0013 : Tree := (.leaf [o29x1294,o29x1295,o29x1895])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0014 : Tree := (.split [o29x1867, o29x1868, o29x1859,
    o29x1860, o29x1869, o29x1870, o29x1871, o29x1781,
   o29x1872, o29x1873, o29x1783, o29x1874, o29x1875, o29x1865, o29x1876, o29x1877, o29x1878,
   o29x1879, o29x1880, o29x1881, o29x1882, o29x1883, o29x1884, o29x1885, o29x1886, o29x1887,
   o29x1888, o29x1889, o29x1890, o29x1891, o29x1892, o29x1893] q29x1f1Part0010 q29x1f1Part0011
    q29x1f1Part0012 q29x1f1Part0013)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0015 : Tree := (.leaf [o29x1861, o29x1798])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0016 : Tree := (.leaf [o29x1873,o29x1882,o29x1902])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0018 : Tree := (.leaf [o29x1861,o29x1882,o29x1884])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0019 : Tree := (.split [o29x1294, o29x1295, o29x1894,
    o29x1860, o29x1862, o29x1865, o29x1863, o29x1801,
   o29x1901] q29x1f1Part0015 q29x1f1Part0016 q29x1f1Part0017 q29x1f1Part0018)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0020 : Tree := (.leaf [o29x1862, o29x1793])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0021 : Tree := (.leaf [o29x1871,o29x1884,o29x1904])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0022 : Tree := (.leaf [o29x1862,o29x1882,o29x1884])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0024 : Tree := (.split [o29x1294, o29x1295, o29x1895,
    o29x1859, o29x1861, o29x1866, o29x1864, o29x1796,
   o29x1903] q29x1f1Part0020 q29x1f1Part0021 q29x1f1Part0022 q29x1f1Part0023)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0025 : Tree := (.split [o29x1819, o29x1820, o29x1823,
    o29x1780, o29x1824, o29x1825, o29x1826, o29x1782,
   o29x1827, o29x1828, o29x1829, o29x1787, o29x1830, o29x1831, o29x1832, o29x1789, o29x1833,
   o29x1834, o29x1835, o29x1836, o29x1837, o29x1838, o29x1839, o29x1840, o29x1841, o29x1842,
   o29x1843, o29x1844, o29x1845, o29x1846, o29x1847, o29x1848, o29x1849, o29x1850, o29x1851,
   o29x1852, o29x1804, o29x1805, o29x1806, o29x1853, o29x1854, o29x1808, o29x1809, o29x1810,
   o29x1855, o29x1856, o29x1857, o29x1858] q29x1f1Part0009 q29x1f1Part0014 q29x1f1Part0019
    q29x1f1Part0024)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0026 : Tree := (.leaf [o29x1242, o29x1821, o29x1249,
    o29x1911, o29x1390])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0027 : Tree := (.leaf [o29x1242,o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0028 : Tree := (.leaf
    [o29x1242,o29x1821,o29x1249,o29x1911,o29x1912])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0029 : Tree := (.leaf [o29x1242])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0030 : Tree := (.leaf [o29x1894])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0031 : Tree := (.leaf [o29x1242])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0032 : Tree := (.leaf [o29x1840])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0033 : Tree := (.split
    [o29x1820,o29x1660,o29x1781,o29x1864,o29x1842,o29x1616] q29x1f1Part0029 q29x1f1Part0030
    q29x1f1Part0031 q29x1f1Part0032)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0034 : Tree := (.split [o29x1294, o29x1295, o29x1819,
    o29x1822, o29x1551, o29x1860, o29x1778, o29x1779,
   o29x1862, o29x1823, o29x1824, o29x1825, o29x1256, o29x1905, o29x1863, o29x1830, o29x1789,
   o29x1906, o29x1907, o29x1297, o29x1908, o29x1836, o29x1281, o29x1909, o29x1839, o29x1793,
   o29x1795, o29x1796, o29x1804, o29x1806, o29x1901, o29x1809, o29x1811, o29x1605, o29x1910]
    q29x1f1Part0026 q29x1f1Part0027 q29x1f1Part0028 q29x1f1Part0033)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0035 : Tree := (.leaf [o29x1243, o29x1822, o29x1248,
    o29x1919, o29x1400])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0036 : Tree := (.leaf [o29x1243,o29x1819])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0037 : Tree := (.leaf [o29x1243])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0038 : Tree := (.leaf [o29x1895])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0039 : Tree := (.leaf [o29x1850])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0040 : Tree := (.leaf [o29x1243])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0041 : Tree := (.split
    [o29x1819,o29x1550,o29x1783,o29x1863,o29x1847,o29x1711] q29x1f1Part0037 q29x1f1Part0038
    q29x1f1Part0039 q29x1f1Part0040)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0042 : Tree := (.leaf
    [o29x1243,o29x1822,o29x1248,o29x1920,o29x1921])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0043 : Tree := (.split [o29x1294, o29x1295, o29x1820,
    o29x1821, o29x1661, o29x1859, o29x1778, o29x1779,
   o29x1861, o29x1826, o29x1827, o29x1828, o29x1257, o29x1787, o29x1913, o29x1832, o29x1864,
   o29x1914, o29x1915, o29x1296, o29x1916, o29x1834, o29x1278, o29x1917, o29x1798, o29x1800,
   o29x1801, o29x1849, o29x1903, o29x1805, o29x1807, o29x1727, o29x1808, o29x1810, o29x1918]
    q29x1f1Part0035 q29x1f1Part0036 q29x1f1Part0041 q29x1f1Part0042)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0044 : Tree := (.split [o29x1732, o29x1733, o29x1734,
    o29x1735, o29x1736, o29x1737, o29x1738,
    o29x1739, o29x1740, o29x1741, o29x1742, o29x1743, o29x1744, o29x1745, o29x1746, o29x1747,
    o29x1748, o29x1749, o29x1750, o29x1751, o29x1752, o29x1753, o29x1754, o29x1755, o29x1756,
    o29x1757, o29x1758, o29x1759, o29x1760, o29x1761, o29x1762, o29x1763, o29x1764, o29x1765,
    o29x1766, o29x1767, o29x1768, o29x1769, o29x1770, o29x1771, o29x1772, o29x1773, o29x1774,
    o29x1775, o29x1776, o29x1777] q29x1f1Part0004 q29x1f1Part0025 q29x1f1Part0034
    q29x1f1Part0043)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0045 : Tree := (.leaf [o29x1819, o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0046 : Tree := (.leaf [o29x1819,o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0047 : Tree := (.leaf [o29x1819,o29x1975])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0048 : Tree := (.leaf [o29x1820,o29x1976])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0049 : Tree := (.split [o29x1894, o29x1895, o29x1972,
    o29x1737, o29x1973, o29x1974,
   o29x1878, o29x1880, o29x1834, o29x1836, o29x1888, o29x1891, o29x1761, o29x1917, o29x1764,
   o29x1909] q29x1f1Part0045 q29x1f1Part0046 q29x1f1Part0047 q29x1f1Part0048)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0050 : Tree := (.leaf [o29x1888,o29x1891])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0052 : Tree := (.leaf [o29x1891,o29x1979])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0053 : Tree := (.leaf [o29x1888,o29x1980])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0054 : Tree := (.split
    [o29x1819,o29x1820,o29x1894,o29x1895,o29x1977,o29x1978] q29x1f1Part0050 q29x1f1Part0051
    q29x1f1Part0052 q29x1f1Part0053)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0055 : Tree := (.leaf [o29x1572, o29x1764])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0056 : Tree := (.leaf [o29x1572])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0057 : Tree := (.leaf [o29x1572,o29x1764])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0058 : Tree := (.leaf [o29x1572,o29x1773])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0059 : Tree := (.split [o29x1819, o29x1894, o29x1736,
    o29x1977, o29x1981, o29x1880, o29x1834, o29x1982,
   o29x1983, o29x1891, o29x1909, o29x1979, o29x1984] q29x1f1Part0055 q29x1f1Part0056
    q29x1f1Part0057 q29x1f1Part0058)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0060 : Tree := (.leaf [o29x1688, o29x1761])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0061 : Tree := (.leaf [o29x1688])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0062 : Tree := (.leaf [o29x1688,o29x1979])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0063 : Tree := (.leaf [o29x1688,o29x1761])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0064 : Tree := (.split [o29x1820, o29x1895, o29x1737,
    o29x1978, o29x1985, o29x1878, o29x1982, o29x1836,
   o29x1983, o29x1888, o29x1917, o29x1986, o29x1773] q29x1f1Part0060 q29x1f1Part0061
    q29x1f1Part0062 q29x1f1Part0063)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0065 : Tree := (.split [o29x1486, o29x1732, o29x1964,
    o29x1733, o29x1965, o29x1867, o29x1868,
   o29x1966, o29x1967, o29x1780, o29x1741, o29x1782, o29x1743, o29x1865, o29x1830, o29x1968,
   o29x1832, o29x1877, o29x1969, o29x1752, o29x1754, o29x1841, o29x1970, o29x1844, o29x1846,
   o29x1851, o29x1971] q29x1f1Part0049 q29x1f1Part0054 q29x1f1Part0059 q29x1f1Part0064)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0066 : Tree := (.leaf [o29x1993, o29x1994])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0067 : Tree := (.leaf [o29x1450])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0068 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0069 : Tree := (.leaf [o29x1450])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0070 : Tree := (.split [o29x1486, o29x1819, o29x1820,
    o29x1894, o29x1732, o29x1895, o29x1733, o29x1867,
   o29x1868, o29x1580, o29x1689, o29x1987, o29x1988, o29x1985, o29x1989, o29x1981, o29x1990,
   o29x1728, o29x1606, o29x1991, o29x1992] q29x1f1Part0066 q29x1f1Part0067 q29x1f1Part0068
    q29x1f1Part0069)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0071 : Tree := (.leaf [o29x1964, o29x1764])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0072 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0073 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0074 : Tree := (.leaf [o29x1964,o29x2002])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0075 : Tree := (.split [o29x1966, o29x1832, o29x1969,
    o29x1754, o29x1907, o29x1559, o29x1834, o29x1891,
   o29x1979, o29x2001] q29x1f1Part0071 q29x1f1Part0072 q29x1f1Part0073 q29x1f1Part0074)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0076 : Tree := (.leaf [o29x1579,o29x1994])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0077 : Tree := (.leaf [o29x1579,o29x1832])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0078 : Tree := (.leaf
    [o29x1966,o29x1978,o29x1891,o29x1979,o29x2001])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0079 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0080 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0081 : Tree := (.leaf [o29x1689,o29x1991,o29x2003])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0082 : Tree := (.split [o29x1820,o29x1832,o29x1969]
    q29x1f1Part0078 q29x1f1Part0079 q29x1f1Part0080 q29x1f1Part0081)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0083 : Tree := (.split [o29x1486, o29x1819, o29x1894,
    o29x1732, o29x1733, o29x1867, o29x1868, o29x1860,
   o29x1572, o29x1987, o29x1988, o29x1736, o29x1977, o29x1607, o29x1782, o29x1981, o29x1995,
   o29x1990, o29x1606, o29x1996, o29x1600, o29x1584, o29x1997, o29x1998, o29x1999, o29x2000]
    q29x1f1Part0075 q29x1f1Part0076 q29x1f1Part0077 q29x1f1Part0082)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0084 : Tree := (.leaf [o29x1965, o29x1761])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0085 : Tree := (.leaf [o29x1450])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0086 : Tree := (.leaf [o29x1965,o29x1999])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0087 : Tree := (.leaf [o29x1450])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0088 : Tree := (.split [o29x1967, o29x1830, o29x1968,
    o29x1752, o29x1915, o29x1669, o29x1836, o29x1888,
   o29x2003, o29x1980] q29x1f1Part0084 q29x1f1Part0085 q29x1f1Part0086 q29x1f1Part0087)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0089 : Tree := (.leaf [o29x1450,o29x1993])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0090 : Tree := (.leaf
    [o29x1967,o29x1977,o29x1888,o29x2003,o29x1980])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0091 : Tree := (.leaf [o29x1450])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0092 : Tree := (.leaf [o29x1580,o29x1992,o29x2001])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0093 : Tree := (.leaf [o29x1450])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0094 : Tree := (.split [o29x1819,o29x1830,o29x1968]
    q29x1f1Part0090 q29x1f1Part0091 q29x1f1Part0092 q29x1f1Part0093)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0095 : Tree := (.leaf [o29x1450,o29x1830])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0096 : Tree := (.split [o29x1486, o29x1820, o29x1732,
    o29x1895, o29x1733, o29x1867, o29x1868, o29x1859,
   o29x1688, o29x1987, o29x1988, o29x1737, o29x1978, o29x1780, o29x1985, o29x2004, o29x1989,
   o29x1729, o29x1728, o29x2005, o29x1722, o29x1693, o29x2006, o29x2007, o29x2008, o29x2002]
    q29x1f1Part0088 q29x1f1Part0089 q29x1f1Part0094 q29x1f1Part0095)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0097 : Tree := (.split [o29x1869, o29x1870, o29x1738,
    o29x1739, o29x1871, o29x1922, o29x1824, o29x1923,
   o29x1781, o29x1872, o29x1873, o29x1924, o29x1925, o29x1827, o29x1783, o29x1874, o29x1875,
   o29x1926, o29x1747, o29x1787, o29x1876, o29x1927, o29x1749, o29x1789, o29x1928, o29x1929,
   o29x1930, o29x1931, o29x1882, o29x1932, o29x1883, o29x1933, o29x1897, o29x1884, o29x1885,
   o29x1934, o29x1935, o29x1898, o29x1886, o29x1889, o29x1936, o29x1937, o29x1938, o29x1939,
   o29x1940, o29x1941, o29x1942, o29x1943, o29x1944, o29x1945, o29x1946, o29x1947, o29x1948,
   o29x1949, o29x1950, o29x1951, o29x1952, o29x1953, o29x1954, o29x1955, o29x1956, o29x1957,
   o29x1958, o29x1959, o29x1960, o29x1961, o29x1857, o29x1899, o29x1858, o29x1900, o29x1962,
   o29x1963] q29x1f1Part0065 q29x1f1Part0070 q29x1f1Part0083 q29x1f1Part0096)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0098 : Tree := (.leaf [o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0099 : Tree := (.leaf [o29x2041,o29x1987,o29x1899])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0100 : Tree := (.leaf [o29x1244,o29x1246])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0101 : Tree := (.leaf [o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0102 : Tree := (.split [o29x1242, o29x1994, o29x1295,
    o29x1778, o29x2040, o29x1912] q29x1f1Part0098 q29x1f1Part0099 q29x1f1Part0100
    q29x1f1Part0101)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0103 : Tree := (.leaf [o29x1994, o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0104 : Tree := (.leaf
    [o29x1867,o29x1607,o29x1832,o29x2053,o29x1884,o29x1898,o29x1886,o29x1887,o29x2054])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0105 : Tree := (.leaf
    [o29x1994,o29x1607,o29x2053,o29x1886,o29x1586])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0106 : Tree := (.leaf
    [o29x1295,o29x1867,o29x1832,o29x1898,o29x1887])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0107 : Tree := (.split [o29x2042, o29x2043, o29x1870,
    o29x2040, o29x2044, o29x1741, o29x1925, o29x1827,
   o29x1598, o29x2045, o29x1595, o29x1612, o29x1497, o29x2046, o29x2047, o29x2048, o29x2049,
   o29x2050, o29x2051, o29x1899, o29x2052] q29x1f1Part0103 q29x1f1Part0104 q29x1f1Part0105
    q29x1f1Part0106)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0108 : Tree := (.leaf [o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0109 : Tree := (.leaf [o29x1607,o29x2044,o29x2056])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0110 : Tree := (.leaf [o29x1470,o29x1607,o29x2044,o29x2056])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0111 : Tree := (.leaf [o29x1295,o29x2047])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0112 : Tree := (.split [o29x1242, o29x1994, o29x2043,
    o29x2041, o29x1987, o29x2045, o29x2053, o29x1612,
   o29x1497, o29x2055, o29x1586, o29x1899] q29x1f1Part0108 q29x1f1Part0109 q29x1f1Part0110
    q29x1f1Part0111)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0113 : Tree := (.leaf [o29x1242, o29x1994,
   o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0114 : Tree := (.leaf
    [o29x2042,o29x1867,o29x1870,o29x1871,o29x2045,o29x1595,o29x1899,o29x2060])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0115 : Tree := (.leaf [o29x1242,o29x1994,o29x2047,o29x1899])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0116 : Tree := (.leaf
    [o29x1294,o29x1867,o29x1281,o29x2061,o29x1856])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0117 : Tree := (.split [o29x1295, o29x2040, o29x1739,
    o29x1824, o29x1741, o29x1827, o29x1746, o29x2057,
   o29x1832, o29x1887, o29x2058, o29x1842, o29x2050, o29x2059] q29x1f1Part0113 q29x1f1Part0114
    q29x1f1Part0115 q29x1f1Part0116)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0118 : Tree := (.split [o29x1822, o29x1594, o29x1734,
    o29x1735, o29x1736, o29x1779, o29x1532, o29x1782,
   o29x1533, o29x2028, o29x2029, o29x1745, o29x1589, o29x1905, o29x1863, o29x1748, o29x1831,
   o29x1749, o29x1789, o29x2030, o29x1751, o29x1754, o29x1297, o29x1559, o29x2031, o29x2032,
   o29x1836, o29x1539, o29x2033, o29x1838, o29x1937, o29x1795, o29x1769, o29x1945, o29x2034,
   o29x2035, o29x2036, o29x1773, o29x2037, o29x1804, o29x1901, o29x1545, o29x1855, o29x2038,
   o29x2039, o29x1910] q29x1f1Part0102 q29x1f1Part0107 q29x1f1Part0112 q29x1f1Part0117)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0119 : Tree := (.leaf [o29x2041, o29x1832, o29x2031])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0120 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0121 : Tree := (.leaf [o29x2070,o29x2041,o29x2031,o29x2071])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0122 : Tree := (.leaf [o29x1824,o29x1832,o29x2072])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0123 : Tree := (.split [o29x1735, o29x1532, o29x1741,
    o29x1827, o29x1786, o29x1863, o29x1595, o29x1535, o29x1754,
   o29x2068, o29x1945, o29x2069, o29x2036] q29x1f1Part0119 q29x1f1Part0120 q29x1f1Part0121
    q29x1f1Part0122)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0124 : Tree := (.leaf [o29x1579,o29x2070,o29x1945,o29x2069])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0125 : Tree := (.leaf [o29x1579,o29x2070,o29x1586,o29x2069])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0126 : Tree := (.leaf [o29x1735,
   o29x1297, o29x2069])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0127 : Tree := (.leaf [o29x1579,o29x2069])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0128 : Tree := (.leaf [o29x1579,o29x2069])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0129 : Tree := (.leaf [o29x1735])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0130 : Tree := (.split [o29x1987, o29x1869, o29x1977,
    o29x1824, o29x1990, o29x1786, o29x1927, o29x1832,
   o29x2072, o29x1969, o29x1558, o29x1535, o29x1754, o29x2073, o29x1945] q29x1f1Part0126
    q29x1f1Part0127 q29x1f1Part0128 q29x1f1Part0129)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0131 : Tree := (.split [o29x1487, o29x1867, o29x1475,
    o29x1572, o29x1594, o29x1870, o29x1736, o29x1871,
   o29x1607, o29x2044, o29x1781, o29x1782, o29x1873, o29x1925, o29x2062, o29x1875, o29x2057,
   o29x2063, o29x1749, o29x1789, o29x2064, o29x1929, o29x1491, o29x1497, o29x1884, o29x1898,
   o29x2065, o29x1937, o29x2049, o29x2000, o29x1940, o29x1569, o29x2066, o29x2067] q29x1f1Part0123
    q29x1f1Part0124 q29x1f1Part0125 q29x1f1Part0130)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0132 : Tree := (.leaf [o29x1754, o29x2055])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0133 : Tree := (.leaf [o29x1886,o29x1391,o29x2048])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0134 : Tree := (.leaf [o29x1480,o29x1391])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0135 : Tree := (.leaf [o29x1754,o29x1945])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0136 : Tree := (.split [o29x1822, o29x1470, o29x1735,
    o29x1586] q29x1f1Part0132 q29x1f1Part0133 q29x1f1Part0134 q29x1f1Part0135)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0137 : Tree := (.leaf [o29x1579,o29x1487,o29x1586])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0139 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0140 : Tree := (.leaf [o29x2080])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0142 : Tree := (.split
    [o29x1470,o29x1489,o29x1480,o29x1491,o29x2079,o29x1886,o29x1391,o29x1586] q29x1f1Part0138
    q29x1f1Part0139 q29x1f1Part0140 q29x1f1Part0141)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0143 : Tree := (.leaf [o29x1822,
   o29x1754])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0144 : Tree := (.leaf [o29x1487,o29x1873,o29x1489,o29x1754])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0145 : Tree := (.leaf [o29x1489,o29x1391])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0146 : Tree := (.leaf [o29x1873,o29x1754])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0147 : Tree := (.split [o29x1867, o29x1735, o29x1535,
    o29x1886, o29x2048, o29x1586, o29x1945] q29x1f1Part0143 q29x1f1Part0144 q29x1f1Part0145
    q29x1f1Part0146)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0148 : Tree := (.split [o29x1994, o29x2042, o29x2043,
    o29x1475, o29x2041, o29x1594, o29x1987, o29x1734,
   o29x1736, o29x1554, o29x1607, o29x2044, o29x1532, o29x1533, o29x2028, o29x2029, o29x1598,
   o29x2045, o29x2074, o29x1863, o29x2056, o29x2053, o29x1612, o29x2030, o29x1929, o29x2075,
   o29x1492, o29x1497, o29x2031, o29x2076, o29x1838, o29x2077, o29x2068, o29x1569, o29x2036,
   o29x2078, o29x1899, o29x2038] q29x1f1Part0136 q29x1f1Part0137 q29x1f1Part0142
    q29x1f1Part0147)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0149 : Tree := (.leaf [o29x1820, o29x1822, o29x1539,
    o29x1805])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0150 : Tree := (.leaf [o29x1869, o29x2044, o29x1981,
    o29x2045, o29x1876, o29x2085, o29x1559, o29x1898,
   o29x1539, o29x1805])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0151 : Tree := (.leaf
    [o29x1822,o29x1594,o29x2028,o29x2045,o29x1559,o29x1898,o29x1539,o29x2058,o29x2060])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0152 : Tree := (.leaf
    [o29x1820,o29x2045,o29x1876,o29x1879,o29x1269,o29x1805])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0153 : Tree := (.split [o29x1295,
   o29x1734, o29x1862, o29x2082, o29x2029, o29x1557, o29x1746, o29x1863, o29x1750, o29x1297,
   o29x2031, o29x2083, o29x2084, o29x2047, o29x1795, o29x1845, o29x1949, o29x2034, o29x2037,
   o29x1901] q29x1f1Part0149 q29x1f1Part0150 q29x1f1Part0151 q29x1f1Part0152)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0154 : Tree := (.leaf [o29x2063, o29x1297])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0155 : Tree := (.leaf [o29x1977,o29x1923,o29x2063,o29x1956])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0156 : Tree := (.leaf [o29x1977,o29x2063,o29x1297])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0157 : Tree := (.leaf [o29x1964,o29x1956])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0158 : Tree := (.split [o29x1487, o29x1988, o29x1869,
    o29x2082, o29x1873, o29x1925, o29x1981, o29x1874,
   o29x1875, o29x1927, o29x2083, o29x1898] q29x1f1Part0154 q29x1f1Part0155 q29x1f1Part0156
    q29x1f1Part0157)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0159 : Tree := (.leaf [o29x1295, o29x1822, o29x2042,
   o29x2028, o29x1595])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0160 : Tree := (.leaf [o29x1487,o29x1875])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0161 : Tree := (.leaf
    [o29x1295,o29x1822,o29x2042,o29x2043,o29x1475])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0162 : Tree := (.leaf
    [o29x1295,o29x1875,o29x1897,o29x2087,o29x1805,o29x2054])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0163 : Tree := (.split [o29x1594, o29x1734, o29x1779,
    o29x1873, o29x1925, o29x2045, o29x1589, o29x1863,
   o29x2063, o29x2086, o29x1750, o29x2030, o29x1929, o29x1297, o29x1559, o29x1497, o29x2031,
   o29x2084, o29x1898, o29x2065, o29x2047, o29x1886, o29x1539, o29x1949, o29x1800, o29x2034,
   o29x2035, o29x2037, o29x1901, o29x2052, o29x2060] q29x1f1Part0159 q29x1f1Part0160
    q29x1f1Part0161 q29x1f1Part0162)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0164 : Tree := (.leaf [o29x1295,
   o29x1820, o29x2084, o29x2047, o29x1795])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0165 : Tree := (.leaf [o29x1487,o29x1964,o29x2083])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0166 : Tree := (.leaf [o29x1734, o29x2044, o29x2082,
    o29x2086, o29x2030, o29x2083, o29x1897, o29x2084,
   o29x2047, o29x1795, o29x2034, o29x2035, o29x2090])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0167 : Tree := (.leaf [o29x1820,o29x2091,o29x1897])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0168 : Tree := (.split [o29x1869, o29x1780, o29x1873,
    o29x1925, o29x1874, o29x2045, o29x1875, o29x1746,
   o29x1876, o29x1877, o29x1879, o29x2085, o29x1297, o29x1883, o29x1898, o29x1886, o29x2088,
   o29x1949, o29x1773, o29x1955, o29x2089, o29x1775, o29x1805, o29x1900] q29x1f1Part0164
    q29x1f1Part0165 q29x1f1Part0166 q29x1f1Part0167)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0169 : Tree := (.split [o29x1732, o29x1867, o29x1870,
    o29x1735, o29x1736, o29x1871, o29x1824, o29x1741,
   o29x1782, o29x1827, o29x1745, o29x1829, o29x2057, o29x1748, o29x1831, o29x1749, o29x1832,
   o29x1789, o29x1928, o29x1754, o29x1882, o29x1884, o29x1836, o29x1756, o29x1838, o29x1889,
   o29x2048, o29x1937, o29x2049, o29x1970, o29x2050, o29x1847, o29x2036, o29x1971, o29x2081,
   o29x2067, o29x1902, o29x1854, o29x1855, o29x1857, o29x1899, o29x1858] q29x1f1Part0153
    q29x1f1Part0158 q29x1f1Part0163 q29x1f1Part0168)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0170 : Tree := (.split [o29x1819, o29x1894, o29x1733,
    o29x1868, o29x1860, o29x1966, o29x1738, o29x2009,
   o29x1973, o29x1922, o29x1872, o29x1825, o29x1742, o29x1783, o29x1865, o29x1830, o29x1968,
   o29x1896, o29x2010, o29x2011, o29x2012, o29x1880, o29x1881, o29x1996, o29x1975, o29x1907,
   o29x1755, o29x1834, o29x1885, o29x1835, o29x2013, o29x2014, o29x2015, o29x1891, o29x1764,
   o29x2016, o29x1909, o29x2017, o29x1843, o29x2018, o29x1844, o29x1979, o29x1941, o29x2019,
   o29x2020, o29x1846, o29x1850, o29x2021, o29x1851, o29x2001, o29x2022, o29x1957, o29x1959,
   o29x2023, o29x1806, o29x2024, o29x1809, o29x2025, o29x1605, o29x2026, o29x2027, o29x1815]
    q29x1f1Part0118 q29x1f1Part0131 q29x1f1Part0148 q29x1f1Part0169)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0171 : Tree := (.leaf [o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0172 : Tree := (.leaf [o29x2123,o29x1988,o29x1900])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0173 : Tree := (.leaf [o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0174 : Tree := (.leaf [o29x1245,o29x1247])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0175 : Tree := (.split [o29x1993, o29x1243, o29x1294,
    o29x1779, o29x2122, o29x1921] q29x1f1Part0171 q29x1f1Part0172 q29x1f1Part0173
    q29x1f1Part0174)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0176 : Tree := (.leaf [o29x1993, o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0177 : Tree := (.leaf
    [o29x1868,o29x1729,o29x1830,o29x2135,o29x1882,o29x1897,o29x1889,o29x1890,o29x2136])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0178 : Tree := (.leaf
    [o29x1294,o29x1868,o29x1830,o29x1897,o29x1890])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0179 : Tree := (.leaf
    [o29x1993,o29x1729,o29x2135,o29x1889,o29x1695])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0180 : Tree := (.split [o29x2124, o29x2125, o29x1869,
    o29x2122, o29x1824, o29x1923, o29x2126, o29x1743,
   o29x1721, o29x2127, o29x1704, o29x1708, o29x1509, o29x2128, o29x2129, o29x2130, o29x2131,
   o29x2132, o29x2133, o29x2134, o29x1900] q29x1f1Part0176 q29x1f1Part0177 q29x1f1Part0178
    q29x1f1Part0179)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0181 : Tree := (.leaf [o29x1993, o29x1243,
   o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0182 : Tree := (.leaf
    [o29x2124,o29x1868,o29x1869,o29x1873,o29x2127,o29x1704,o29x1900,o29x2140])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0183 : Tree := (.leaf
    [o29x1295,o29x1868,o29x1278,o29x2141,o29x1854])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0184 : Tree := (.leaf [o29x1993,o29x1243,o29x2129,o29x1900])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0185 : Tree := (.split [o29x1294, o29x2122, o29x1738,
    o29x1824, o29x1827, o29x1743, o29x1830, o29x1748,
   o29x2137, o29x1890, o29x2138, o29x2139, o29x1847, o29x2133] q29x1f1Part0181 q29x1f1Part0182
    q29x1f1Part0183 q29x1f1Part0184)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0186 : Tree := (.leaf [o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0187 : Tree := (.leaf [o29x1729,o29x2126,o29x2143])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0188 : Tree := (.leaf [o29x1294,o29x2129])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0189 : Tree := (.leaf [o29x1473,o29x1729,o29x2126,o29x2143])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0190 : Tree := (.split [o29x1993, o29x1243, o29x2125,
    o29x2123, o29x1988, o29x2127, o29x1708, o29x2135,
   o29x1509, o29x2142, o29x1695, o29x1900] q29x1f1Part0186 q29x1f1Part0187 q29x1f1Part0188
    q29x1f1Part0189)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0191 : Tree := (.split [o29x1821, o29x2110, o29x1734,
    o29x1735, o29x1778, o29x1737, o29x1780, o29x1644,
   o29x1645, o29x1920, o29x2111, o29x1744, o29x1746, o29x1829, o29x1747, o29x1787, o29x1697,
   o29x1913, o29x1864, o29x2112, o29x1750, o29x1752, o29x1669, o29x1296, o29x2113, o29x2114,
   o29x1834, o29x1837, o29x1651, o29x1759, o29x1936, o29x2115, o29x2116, o29x2117, o29x1768,
   o29x2118, o29x1800, o29x2119, o29x1954, o29x1903, o29x1656, o29x1853, o29x1808, o29x2120,
   o29x2121, o29x1918] q29x1f1Part0175 q29x1f1Part0180 q29x1f1Part0185 q29x1f1Part0190)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0192 : Tree := (.leaf [o29x2123, o29x1830, o29x2113])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0193 : Tree := (.leaf [o29x1450])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0194 : Tree := (.leaf [o29x1827,o29x2151,o29x1830])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0195 : Tree := (.leaf [o29x2152,o29x2123,o29x2113,o29x2153])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0196 : Tree := (.split [o29x1734, o29x1824, o29x1645,
    o29x1743, o29x1704, o29x1788, o29x1864, o29x1647, o29x1752,
   o29x2149, o29x2119, o29x2150, o29x1954] q29x1f1Part0192 q29x1f1Part0193 q29x1f1Part0194
    q29x1f1Part0195)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0197 : Tree := (.leaf [o29x1450,o29x2152,o29x2150,o29x1954])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0198 : Tree := (.leaf [o29x1734,
   o29x1296, o29x2150])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0199 : Tree := (.leaf [o29x1450,o29x2150])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0200 : Tree := (.leaf [o29x1734])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0201 : Tree := (.leaf [o29x1450,o29x2150])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0202 : Tree := (.split [o29x1642, o29x1988, o29x1870,
    o29x1978, o29x1989, o29x1827, o29x1926, o29x2151,
   o29x1830, o29x1968, o29x1647, o29x1668, o29x1752, o29x2154, o29x1954] q29x1f1Part0198
    q29x1f1Part0199 q29x1f1Part0200 q29x1f1Part0201)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0203 : Tree := (.leaf [o29x1450,o29x2152,o29x1695,o29x2150])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0204 : Tree := (.split [o29x1486, o29x1868, o29x1474,
    o29x2110, o29x1688, o29x1869, o29x1737, o29x1871,
   o29x1780, o29x1923, o29x2144, o29x1873, o29x1729, o29x2126, o29x1783, o29x2145, o29x1747,
   o29x1787, o29x1876, o29x2137, o29x2146, o29x1928, o29x1504, o29x1509, o29x1882, o29x1897,
   o29x2147, o29x1936, o29x1679, o29x2148, o29x1986, o29x2132, o29x2008, o29x1955] q29x1f1Part0196
    q29x1f1Part0197 q29x1f1Part0202 q29x1f1Part0203)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0205 : Tree := (.leaf [o29x1819, o29x1821, o29x1273,
    o29x1809])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0206 : Tree := (.leaf [o29x1870, o29x1985, o29x2126,
    o29x2127, o29x1875, o29x2159, o29x1669, o29x1897,
   o29x1651, o29x1809])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0207 : Tree := (.leaf
    [o29x1819,o29x2127,o29x1875,o29x1881,o29x1273,o29x1809])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0208 : Tree := (.leaf
    [o29x1821,o29x2110,o29x1920,o29x2127,o29x1669,o29x1897,o29x1273,o29x2138,o29x2140])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0209 : Tree := (.split [o29x1294,
   o29x1735, o29x1861, o29x2156, o29x2111, o29x1667, o29x1748, o29x1864, o29x1751, o29x1296,
   o29x2113, o29x2157, o29x2158, o29x2129, o29x2115, o29x2118, o29x1800, o29x1852, o29x1958,
   o29x1903] q29x1f1Part0205 q29x1f1Part0206 q29x1f1Part0207 q29x1f1Part0208)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0210 : Tree := (.leaf [o29x2145, o29x1296])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0211 : Tree := (.leaf [o29x1978,o29x1925,o29x2145,o29x1941])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0212 : Tree := (.leaf [o29x1965,o29x1941])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0213 : Tree := (.leaf [o29x1978,o29x2145,o29x1296])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0214 : Tree := (.split [o29x1486, o29x1987, o29x1870,
    o29x1871, o29x1923, o29x1985, o29x1872, o29x1926,
   o29x1876, o29x1897, o29x2157] q29x1f1Part0210 q29x1f1Part0211 q29x1f1Part0212
    q29x1f1Part0213)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0215 : Tree := (.leaf [o29x1294,
   o29x1819, o29x2158, o29x2129, o29x1800])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0216 : Tree := (.leaf [o29x1486,o29x1965,o29x2157])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0217 : Tree := (.leaf [o29x1819,o29x2162,o29x1898])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0218 : Tree := (.leaf [o29x1735, o29x2156, o29x2126,
    o29x2112, o29x2163, o29x1898, o29x2157, o29x2158,
   o29x2129, o29x2115, o29x2116, o29x1800, o29x2164])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0219 : Tree := (.split [o29x1870, o29x1871, o29x1923,
    o29x1872, o29x1782, o29x2127, o29x1875, o29x1865,
   o29x1876, o29x1748, o29x1881, o29x2159, o29x1296, o29x1897, o29x1885, o29x1889, o29x1768,
   o29x1940, o29x2160, o29x1770, o29x2161, o29x1958, o29x1809, o29x1899] q29x1f1Part0215
    q29x1f1Part0216 q29x1f1Part0217 q29x1f1Part0218)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0220 : Tree := (.leaf [o29x1294, o29x1821, o29x2124,
   o29x1920, o29x1875])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0221 : Tree := (.leaf [o29x1486,o29x1876])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0222 : Tree := (.leaf
    [o29x1294,o29x1876,o29x1898,o29x1809,o29x2165,o29x2136])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0223 : Tree := (.leaf
    [o29x1294,o29x1821,o29x2124,o29x2125,o29x1474])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0224 : Tree := (.split [o29x2110, o29x1735, o29x1778,
    o29x1871, o29x1923, o29x2127, o29x2145, o29x1697,
   o29x1864, o29x2112, o29x1928, o29x2163, o29x1751, o29x1669, o29x1296, o29x2113, o29x1509,
   o29x1897, o29x2147, o29x2158, o29x2129, o29x1889, o29x1651, o29x2115, o29x1795, o29x2116,
   o29x2118, o29x1958, o29x1903, o29x2134, o29x2140] q29x1f1Part0220 q29x1f1Part0221
    q29x1f1Part0222 q29x1f1Part0223)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0225 : Tree := (.split [o29x1733, o29x1868, o29x1869,
    o29x1734, o29x1737, o29x1780, o29x1824, o29x1873,
   o29x1827, o29x1743, o29x1744, o29x1746, o29x1829, o29x1747, o29x1787, o29x1830, o29x1831,
   o29x2137, o29x1929, o29x1752, o29x1882, o29x1834, o29x1884, o29x1837, o29x1886, o29x1758,
   o29x2130, o29x1936, o29x1842, o29x2149, o29x1970, o29x2155, o29x1986, o29x2132, o29x1971,
   o29x2133, o29x1853, o29x1904, o29x1856, o29x1857, o29x1858, o29x1900] q29x1f1Part0209
    q29x1f1Part0214 q29x1f1Part0219 q29x1f1Part0224)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0226 : Tree := (.leaf [o29x1752, o29x2142])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0227 : Tree := (.leaf [o29x1889,o29x1401,o29x2130])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0228 : Tree := (.leaf [o29x1752,o29x1954])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0229 : Tree := (.leaf [o29x1481,o29x1401])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0230 : Tree := (.split [o29x1821, o29x1473, o29x1734,
    o29x1695] q29x1f1Part0226 q29x1f1Part0227 q29x1f1Part0228 q29x1f1Part0229)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0231 : Tree := (.leaf [o29x1450,o29x1486,o29x1695])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0232 : Tree := (.leaf [o29x1821,
   o29x1752])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0233 : Tree := (.leaf [o29x1486,o29x1871,o29x1501,o29x1752])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0234 : Tree := (.leaf [o29x1871,o29x1752])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0235 : Tree := (.leaf [o29x1501,o29x1401])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0236 : Tree := (.split [o29x1868, o29x1734, o29x1647,
    o29x1889, o29x2130, o29x1695, o29x1954] q29x1f1Part0232 q29x1f1Part0233 q29x1f1Part0234
    q29x1f1Part0235)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0237 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0238 : Tree := (.leaf [o29x1450])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0239 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0240 : Tree := (.leaf [o29x2171])
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0241 : Tree := (.split
    [o29x1473,o29x1501,o29x1481,o29x1504,o29x2170,o29x1889,o29x1401,o29x1695] q29x1f1Part0237
    q29x1f1Part0238 q29x1f1Part0239 q29x1f1Part0240)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0242 : Tree := (.split [o29x1993, o29x2124, o29x2125,
    o29x1474, o29x2123, o29x2110, o29x1988, o29x1735,
   o29x1737, o29x1664, o29x1644, o29x1729, o29x2126, o29x1645, o29x1920, o29x2111, o29x1721,
   o29x2127, o29x2166, o29x1864, o29x1708, o29x2112, o29x1928, o29x1750, o29x2135, o29x2143,
   o29x1505, o29x2113, o29x1509, o29x2013, o29x1837, o29x1679, o29x2149, o29x2167, o29x2119,
   o29x2168, o29x1900, o29x2169] q29x1f1Part0230 q29x1f1Part0231 q29x1f1Part0236
    q29x1f1Part0241)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0243 : Tree := (.split [o29x1820, o29x1732, o29x1895,
    o29x1867, o29x1859, o29x1967, o29x1739, o29x2092,
   o29x1974, o29x1740, o29x1781, o29x1924, o29x1874, o29x1828, o29x1866, o29x1832, o29x1877,
   o29x1969, o29x2093, o29x1878, o29x1879, o29x2094, o29x2095, o29x2005, o29x1976, o29x1915,
   o29x1753, o29x1833, o29x1883, o29x2076, o29x1836, o29x1888, o29x2096, o29x2097, o29x2098,
   o29x1761, o29x1917, o29x2099, o29x1840, o29x1841, o29x1844, o29x2003, o29x2100, o29x1942,
   o29x1946, o29x2101, o29x2102, o29x1848, o29x2103, o29x1851, o29x1980, o29x2104, o29x1956,
   o29x2105, o29x1805, o29x2106, o29x2107, o29x1727, o29x2108, o29x1810, o29x2109, o29x1813]
    q29x1f1Part0191 q29x1f1Part0204 q29x1f1Part0225 q29x1f1Part0242)
/-- Generated certificate helper. -/
noncomputable def q29x1f1Part0244 : Tree := (.split [] q29x1f1Part0044 q29x1f1Part0097
    q29x1f1Part0170 q29x1f1Part0243)

/-- Generated certificate tree. -/
noncomputable def q29x1f1 : Tree := q29x1f1Part0244
theorem okq29x1f1 : (covered 29 dirs29 (0, 4, 4) (-1, 0, 0) (0, 1, 1) q29x1f1 |||
  (sunMask% [
      "28z55/1500000000014000008z468/4z70/2801z95/208z11/2z24/4z30/2z160/1z118/1z65/4",
      "z32/4z10/8z19/30008z36/800400008z32/1z198/108z159/204z48/18200000410008z91/208",
      "z10/4z48/8z58/24z10/1z98/8z24/1z26/4z615/4z78/4008z164/220004z19/8001z19/4z32/",
      "4z74/4z15/2z18/2z127/4014a80001aaz21/4a8z12/4a8z10/d5000002a80540000280001z56/",
      "1084z13/8z19/544082z42/41402z20/5228z24/2010000000800000002z39/8z132/8z75/1052",
      "z43/d6z19/4009000002z61/202z14/22z10/2480000020000000006z77/2z64/8z148/9400000",
      "02014z12/12500000002c000001800008z31/40004z31/2z71/500008z12/8z13/2z88/3001z17",
      "/40000001z79/20002000008z242/2z1066/4z309/1z219/10az31/1500000000014000008z66/",
      "1008z13/4z189/28502z21/85020000028z15/4z158/8z24/8z233/28z15/4z331/1z43/248001",
      "090002z11/20004z12/1z390/182z42/18200000410008z157/2z39/1z231/410008z163/10008",
      "z20/2z186/41824z24/609z22/410008z375/92004z18/4801z11/4008z11/8z128/4z115/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
