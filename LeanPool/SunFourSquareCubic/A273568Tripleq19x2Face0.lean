/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x2 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x2f0` for the tripleq19x2face0 case. -/
noncomputable def q19x2f0Part0000 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0001 : Tree := (.leaf [o19x1724,o19x1725,o19x1726])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0002 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0003 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0004 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0005 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0007 : Tree := (.split [o19x1727] q19x2f0Part0003
    q19x2f0Part0004 q19x2f0Part0005 q19x2f0Part0006)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0008 : Tree := (.split [o19x1700, o19x1701, o19x1702,
    o19x1703, o19x1704, o19x1705,
    o19x1706, o19x1707, o19x1708, o19x1709, o19x1710, o19x1711, o19x1712, o19x1713, o19x1714,
    o19x1715, o19x1716, o19x1717, o19x1718, o19x1719, o19x1720, o19x1721, o19x1722]
    q19x2f0Part0000 q19x2f0Part0001 q19x2f0Part0002 q19x2f0Part0007)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0009 : Tree := (.leaf [o19x1750, o19x1725, o19x1722])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0010 : Tree := (.leaf [o19x1750,o19x1751])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0011 : Tree := (.leaf [o19x1750,o19x1725,o19x1752])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0012 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0013 : Tree := (.split [o19x1703, o19x1704, o19x1705,
   o19x1708, o19x1709, o19x1712, o19x1747, o19x1718, o19x1720, o19x1726, o19x1748, o19x1749]
    q19x2f0Part0009 q19x2f0Part0010 q19x2f0Part0011 q19x2f0Part0012)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0014 : Tree := (.leaf [o19x1701, o19x1704, o19x1709,
    o19x1720,
   o19x1760, o19x1726, o19x1761])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0015 : Tree := (.leaf [o19x1701,o19x1704,o19x1762,o19x1763])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0016 : Tree := (.leaf
    [o19x1750,o19x1713,o19x1752,o19x1764,o19x1763,o19x1760])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0017 : Tree := (.leaf [o19x1727,o19x1704,o19x1709])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0018 : Tree := (.split [o19x1703, o19x1753, o19x1754,
    o19x1712, o19x1747, o19x1755, o19x1756, o19x1757,
   o19x1751, o19x1749, o19x1758, o19x1759] q19x2f0Part0014 q19x2f0Part0015 q19x2f0Part0016
    q19x2f0Part0017)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0019 : Tree := (.leaf [o19x1725, o19x1748])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0020 : Tree := (.leaf [o19x1757])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0021 : Tree := (.leaf [o19x1767])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0022 : Tree := (.leaf [o19x1709,o19x1757])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0023 : Tree := (.split [o19x1750, o19x1703, o19x1713,
    o19x1718, o19x1752, o19x1764, o19x1763, o19x1760,
   o19x1755, o19x1765, o19x1766] q19x2f0Part0019 q19x2f0Part0020 q19x2f0Part0021
    q19x2f0Part0022)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0024 : Tree := (.leaf [o19x1718])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0025 : Tree := (.leaf [o19x1718])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0026 : Tree := (.leaf [o19x1703])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0027 : Tree := (.leaf [o19x1769])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0028 : Tree := (.split [o19x1727, o19x1704, o19x1705,
    o19x1708, o19x1709, o19x1712, o19x1755, o19x1768] q19x2f0Part0024 q19x2f0Part0025
    q19x2f0Part0026 q19x2f0Part0027)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0029 : Tree := (.split [o19x1700, o19x1728, o19x1729,
    o19x1730, o19x1731, o19x1714, o19x1732, o19x1733,
   o19x1734, o19x1735, o19x1736, o19x1737, o19x1738, o19x1721, o19x1739, o19x1740, o19x1741,
   o19x1742, o19x1743, o19x1744, o19x1745, o19x1746] q19x2f0Part0013 q19x2f0Part0018
    q19x2f0Part0023 q19x2f0Part0028)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0030 : Tree := (.leaf [o19x1723, o19x1724])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0031 : Tree := (.leaf [o19x1750,o19x1785])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0032 : Tree := (.leaf [o19x1723,o19x1750])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0033 : Tree := (.leaf [o19x1701,o19x1707,o19x1717])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0034 : Tree := (.split [o19x1700, o19x1770, o19x1728,
    o19x1703, o19x1725, o19x1771, o19x1708, o19x1772,
   o19x1710, o19x1773, o19x1713, o19x1774, o19x1775, o19x1718, o19x1752, o19x1764, o19x1776,
   o19x1777, o19x1778, o19x1779, o19x1780, o19x1736, o19x1720, o19x1726, o19x1748, o19x1781,
   o19x1782, o19x1783, o19x1784] q19x2f0Part0030 q19x2f0Part0031 q19x2f0Part0032
    q19x2f0Part0033)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0039 : Tree := (.split [] q19x2f0Part0035 q19x2f0Part0036
    q19x2f0Part0037 q19x2f0Part0038)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0040 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0041 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0044 : Tree := (.split [] q19x2f0Part0040 q19x2f0Part0041
    q19x2f0Part0042 q19x2f0Part0043)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0046 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0049 : Tree := (.split [] q19x2f0Part0045 q19x2f0Part0046
    q19x2f0Part0047 q19x2f0Part0048)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0054 : Tree := (.split [] q19x2f0Part0050 q19x2f0Part0051
    q19x2f0Part0052 q19x2f0Part0053)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0055 : Tree := (.split [o19x1727, o19x1700, o19x1701,
    o19x1704, o19x1705, o19x1730, o19x1731, o19x1708,
   o19x1709, o19x1711, o19x1786, o19x1712, o19x1714, o19x1732, o19x1718, o19x1721, o19x1787,
   o19x1768] q19x2f0Part0039 q19x2f0Part0044 q19x2f0Part0049 q19x2f0Part0054)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0056 : Tree := (.split [o19x1655, o19x1656, o19x1657,
    o19x1658, o19x1659, o19x1660, o19x1661,
    o19x1662, o19x1663, o19x1664, o19x1665, o19x1666, o19x1667, o19x1668, o19x1669, o19x1670,
    o19x1671, o19x1672, o19x1673, o19x1674, o19x1675, o19x1676, o19x1677, o19x1678, o19x1679,
    o19x1680, o19x1681, o19x1682, o19x1683, o19x1684, o19x1685, o19x1686, o19x1687, o19x1688,
    o19x1689, o19x1690, o19x1691, o19x1692, o19x1693, o19x1694, o19x1695, o19x1696, o19x1697,
    o19x1698, o19x1699] q19x2f0Part0008 q19x2f0Part0029 q19x2f0Part0034 q19x2f0Part0055)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0057 : Tree := (.leaf [o19x1655, o19x1703, o19x1660,
    o19x1726])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0058 : Tree := (.leaf [o19x1847, o19x1848, o19x1849,
    o19x1850, o19x1851, o19x1852, o19x1853, o19x1854,
   o19x1726, o19x1722, o19x1855, o19x1856])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0059 : Tree := (.leaf
    [o19x1847,o19x1655,o19x1703,o19x1848,o19x1849,o19x1752,o19x1854])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0060 : Tree := (.leaf [o19x1847, o19x1857, o19x1660,
    o19x1786, o19x1850, o19x1854, o19x1858, o19x1855,
   o19x1859, o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0061 : Tree := (.split [o19x1839, o19x1754, o19x1840,
    o19x1665,
   o19x1668, o19x1841, o19x1674, o19x1842, o19x1843, o19x1844, o19x1687, o19x1845, o19x1692,
   o19x1846, o19x1695] q19x2f0Part0057 q19x2f0Part0058 q19x2f0Part0059 q19x2f0Part0060)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0062 : Tree := (.leaf [o19x1865, o19x1866, o19x1867,
    o19x1845, o19x1846, o19x1695])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0063 : Tree := (.leaf
    [o19x1865,o19x1868,o19x1869,o19x1867,o19x1870])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0064 : Tree := (.leaf
    [o19x1868,o19x1869,o19x1853,o19x1871,o19x1726,o19x1845])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0065 : Tree := (.leaf
    [o19x1872,o19x1786,o19x1868,o19x1873,o19x1867,o19x1874])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0066 : Tree := (.split [o19x1847, o19x1848, o19x1839,
    o19x1754, o19x1861, o19x1862, o19x1849, o19x1863,
   o19x1851, o19x1852, o19x1854, o19x1722, o19x1844, o19x1855, o19x1864, o19x1692, o19x1856]
    q19x2f0Part0062 q19x2f0Part0063 q19x2f0Part0064 q19x2f0Part0065)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0067 : Tree := (.leaf [o19x1655, o19x1674, o19x1687])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0068 : Tree := (.leaf
    [o19x1767,o19x1862,o19x1876,o19x1871,o19x1761])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0069 : Tree := (.leaf [o19x1655,o19x1877,o19x1674,o19x1687])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0070 : Tree := (.leaf [o19x1862,o19x1674,o19x1843,o19x1844])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0071 : Tree := (.split [o19x1847, o19x1703, o19x1848,
    o19x1839, o19x1665, o19x1668, o19x1849, o19x1752,
   o19x1852, o19x1875, o19x1853, o19x1854, o19x1726, o19x1864, o19x1845, o19x1856] q19x2f0Part0067
    q19x2f0Part0068 q19x2f0Part0069 q19x2f0Part0070)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0072 : Tree := (.leaf [o19x1857, o19x1878, o19x1665,
    o19x1879,
   o19x1687, o19x1880, o19x1845])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0073 : Tree := (.leaf
    [o19x1873,o19x1849,o19x1852,o19x1881,o19x1722,o19x1882,o19x1880])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0074 : Tree := (.leaf
    [o19x1839,o19x1849,o19x1852,o19x1687,o19x1845])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0075 : Tree := (.leaf
    [o19x1878,o19x1883,o19x1873,o19x1879,o19x1884,o19x1881,o19x1687,o19x1882])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0076 : Tree := (.split [o19x1847, o19x1848, o19x1865,
    o19x1872, o19x1786, o19x1840, o19x1861, o19x1862,
   o19x1850, o19x1851, o19x1866, o19x1867, o19x1854, o19x1858, o19x1844, o19x1855, o19x1692,
   o19x1859, o19x1846, o19x1695, o19x1860] q19x2f0Part0072 q19x2f0Part0073 q19x2f0Part0074
    q19x2f0Part0075)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0077 : Tree := (.split [o19x1701, o19x1730, o19x1824,
    o19x1731, o19x1772, o19x1825, o19x1663,
   o19x1826, o19x1827, o19x1747, o19x1732, o19x1828, o19x1671, o19x1829, o19x1734, o19x1830,
   o19x1831, o19x1832, o19x1737, o19x1757, o19x1683, o19x1751, o19x1833, o19x1834, o19x1835,
   o19x1836, o19x1837, o19x1759, o19x1838] q19x2f0Part0061 q19x2f0Part0066 q19x2f0Part0071
    q19x2f0Part0076)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0078 : Tree := (.leaf [o19x1730, o19x1905, o19x1871,
   o19x1906, o19x1751])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0079 : Tree := (.leaf [o19x1907,o19x1905,o19x1871,o19x1906])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0080 : Tree := (.leaf
    [o19x1907,o19x1730,o19x1905,o19x1871,o19x1908])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0081 : Tree := (.leaf [o19x1872,o19x1905,o19x1906,o19x1751])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0082 : Tree := (.split [o19x1701, o19x1903, o19x1839,
   o19x1754, o19x1877, o19x1867, o19x1757, o19x1904] q19x2f0Part0078 q19x2f0Part0079
    q19x2f0Part0080 q19x2f0Part0081)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0083 : Tree := (.leaf [o19x1701, o19x1867])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0084 : Tree := (.leaf [o19x1910,o19x1867,o19x1911,o19x1912])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0085 : Tree := (.leaf [o19x1910,o19x1911,o19x1908])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0086 : Tree := (.leaf [o19x1913,o19x1701,o19x1867])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0087 : Tree := (.split [o19x1907, o19x1903, o19x1754,
    o19x1877, o19x1905, o19x1871, o19x1906, o19x1909] q19x2f0Part0083 q19x2f0Part0084
    q19x2f0Part0085 q19x2f0Part0086)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0088 : Tree := (.leaf [o19x1701, o19x1853])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0089 : Tree := (.leaf [o19x1853,o19x1906])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0090 : Tree := (.leaf [o19x1780,o19x1853])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0091 : Tree := (.leaf [o19x1701,o19x1906])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0092 : Tree := (.split [o19x1907, o19x1903, o19x1754,
    o19x1877, o19x1785, o19x1905, o19x1871, o19x1909,
   o19x1908] q19x2f0Part0088 q19x2f0Part0089 q19x2f0Part0090 q19x2f0Part0091)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0093 : Tree := (.leaf [o19x1839, o19x1914, o19x1873,
   o19x1905, o19x1904, o19x1838])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0094 : Tree := (.leaf
    [o19x1910,o19x1839,o19x1914,o19x1877,o19x1905,o19x1904])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0095 : Tree := (.leaf
    [o19x1839,o19x1914,o19x1877,o19x1905,o19x1904])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0096 : Tree := (.leaf [o19x1910,o19x1914,o19x1915])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0097 : Tree := (.split [o19x1913, o19x1701, o19x1872,
    o19x1867, o19x1906] q19x2f0Part0093 q19x2f0Part0094 q19x2f0Part0095 q19x2f0Part0096)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0098 : Tree := (.split [o19x1885, o19x1886, o19x1848,
    o19x1725, o19x1824, o19x1878, o19x1772, o19x1825,
   o19x1887, o19x1826, o19x1861, o19x1862, o19x1888, o19x1868, o19x1869, o19x1828, o19x1849,
   o19x1863, o19x1851, o19x1889, o19x1890, o19x1852, o19x1891, o19x1832, o19x1892, o19x1893,
   o19x1894, o19x1895, o19x1854, o19x1833, o19x1844, o19x1855, o19x1896, o19x1864, o19x1897,
   o19x1898, o19x1899, o19x1900, o19x1901, o19x1902] q19x2f0Part0082 q19x2f0Part0087
    q19x2f0Part0092 q19x2f0Part0097)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0099 : Tree := (.leaf [o19x1750,
   o19x1663, o19x1683])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0100 : Tree := (.leaf [o19x1903,o19x1908])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0101 : Tree := (.leaf [o19x1724])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0102 : Tree := (.leaf [o19x1663,o19x1683])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0103 : Tree := (.split [o19x1907,
   o19x1701, o19x1731, o19x1876, o19x1905, o19x1831, o19x1761, o19x1845] q19x2f0Part0099
    q19x2f0Part0100 q19x2f0Part0101 q19x2f0Part0102)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0104 : Tree := (.leaf [o19x1701, o19x1876])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0105 : Tree := (.leaf
    [o19x1878,o19x1887,o19x1918,o19x1863,o19x1876])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0106 : Tree := (.leaf [o19x1878,o19x1918,o19x1876,o19x1919])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0107 : Tree := (.leaf [o19x1701,o19x1878,o19x1863,o19x1844])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0108 : Tree := (.split [o19x1907, o19x1903, o19x1868,
    o19x1752, o19x1891, o19x1892, o19x1893, o19x1894,
   o19x1756, o19x1680, o19x1761, o19x1908] q19x2f0Part0104 q19x2f0Part0105 q19x2f0Part0106
    q19x2f0Part0107)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0109 : Tree := (.leaf [o19x1724, o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0110 : Tree := (.leaf [o19x1724,o19x1756])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0111 : Tree := (.leaf [o19x1724])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0112 : Tree := (.leaf [o19x1701,o19x1892])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0113 : Tree := (.split [o19x1907, o19x1903, o19x1868,
    o19x1752, o19x1876, o19x1893, o19x1894, o19x1680,
   o19x1919, o19x1761, o19x1908] q19x2f0Part0109 q19x2f0Part0110 q19x2f0Part0111
    q19x2f0Part0112)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0114 : Tree := (.leaf [o19x1703, o19x1663, o19x1863,
   o19x1844])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0115 : Tree := (.leaf
    [o19x1907,o19x1903,o19x1878,o19x1863,o19x1844,o19x1908])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0116 : Tree := (.leaf
    [o19x1907,o19x1903,o19x1876,o19x1761,o19x1908])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0117 : Tree := (.leaf
    [o19x1865,o19x1663,o19x1863,o19x1867,o19x1844])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0118 : Tree := (.split [o19x1701, o19x1731, o19x1862,
    o19x1868, o19x1869, o19x1905, o19x1831, o19x1757,
   o19x1683, o19x1836, o19x1855, o19x1899, o19x1900] q19x2f0Part0114 q19x2f0Part0115
    q19x2f0Part0116 q19x2f0Part0117)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0119 : Tree := (.split [o19x1847, o19x1886, o19x1848,
    o19x1767, o19x1730, o19x1824, o19x1772, o19x1839,
   o19x1754, o19x1826, o19x1888, o19x1670, o19x1916, o19x1877, o19x1851, o19x1785, o19x1780,
   o19x1889, o19x1852, o19x1875, o19x1895, o19x1853, o19x1871, o19x1854, o19x1726, o19x1722,
   o19x1751, o19x1833, o19x1834, o19x1870, o19x1864, o19x1856, o19x1917] q19x2f0Part0103
    q19x2f0Part0108 q19x2f0Part0113 q19x2f0Part0118)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0120 : Tree := (.leaf [o19x1663, o19x1826, o19x1923])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0121 : Tree := (.leaf [o19x1913,o19x1826,o19x1923])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0122 : Tree := (.leaf [o19x1663,o19x1826,o19x1747])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0123 : Tree := (.leaf
    [o19x1913,o19x1706,o19x1924,o19x1925,o19x1926])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0124 : Tree := (.split [o19x1730, o19x1878, o19x1883,
    o19x1786, o19x1664, o19x1873, o19x1879,
   o19x1858, o19x1751, o19x1833, o19x1880, o19x1695] q19x2f0Part0120 q19x2f0Part0121
    q19x2f0Part0122 q19x2f0Part0123)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0125 : Tree := (.leaf [o19x1730, o19x1858])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0127 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0128 : Tree := (.leaf [o19x1928,o19x1929])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0129 : Tree := (.split [o19x1913, o19x1914, o19x1826,
    o19x1873, o19x1869, o19x1849, o19x1915, o19x1927,
   o19x1833] q19x2f0Part0125 q19x2f0Part0126 q19x2f0Part0127 q19x2f0Part0128)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0130 : Tree := (.leaf [o19x1786, o19x1663, o19x1873,
    o19x1858, o19x1880])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0131 : Tree := (.leaf [o19x1839,o19x1873,o19x1899])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0132 : Tree := (.leaf [o19x1839,o19x1873,o19x1899])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0133 : Tree := (.leaf [o19x1913,o19x1873,o19x1858])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0134 : Tree := (.split [o19x1730, o19x1725, o19x1878,
    o19x1826, o19x1722, o19x1751, o19x1833, o19x1864,
   o19x1874, o19x1838] q19x2f0Part0130 q19x2f0Part0131 q19x2f0Part0132 q19x2f0Part0133)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0135 : Tree := (.leaf [o19x1931])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0136 : Tree := (.leaf [o19x1826])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0137 : Tree := (.leaf [o19x1826])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0138 : Tree := (.leaf [o19x1931])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0139 : Tree := (.split [o19x1913, o19x1883, o19x1661,
    o19x1664, o19x1873, o19x1879, o19x1925, o19x1915,
   o19x1930, o19x1858, o19x1751] q19x2f0Part0135 q19x2f0Part0136 q19x2f0Part0137
    q19x2f0Part0138)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0140 : Tree := (.split [o19x1847, o19x1701, o19x1903,
    o19x1848, o19x1920, o19x1731, o19x1772, o19x1872,
   o19x1825, o19x1887, o19x1840, o19x1921, o19x1732, o19x1922, o19x1828, o19x1863, o19x1851,
   o19x1831, o19x1867, o19x1881, o19x1854, o19x1757, o19x1906, o19x1844, o19x1855, o19x1859,
   o19x1860] q19x2f0Part0124 q19x2f0Part0129 q19x2f0Part0134 q19x2f0Part0139)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0141 : Tree := (.split [o19x1788, o19x1728, o19x1789,
    o19x1656, o19x1659, o19x1790, o19x1714, o19x1667,
   o19x1791, o19x1792, o19x1793, o19x1794, o19x1673, o19x1795, o19x1796, o19x1797, o19x1798,
   o19x1799, o19x1800, o19x1801, o19x1802, o19x1803, o19x1804, o19x1755, o19x1805, o19x1806,
   o19x1679, o19x1807, o19x1808, o19x1681, o19x1809, o19x1810, o19x1811, o19x1812, o19x1813,
   o19x1814, o19x1815, o19x1816, o19x1817, o19x1818, o19x1819, o19x1820, o19x1821, o19x1822,
   o19x1823] q19x2f0Part0077 q19x2f0Part0098 q19x2f0Part0119 q19x2f0Part0140)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0142 : Tree := (.leaf [o19x1782])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0143 : Tree := (.leaf [o19x1839])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0144 : Tree := (.leaf [o19x1839])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0145 : Tree := (.leaf [o19x1782])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0146 : Tree := (.split [o19x1723, o19x1659, o19x1774,
    o19x1955, o19x1718, o19x1956,
   o19x1778, o19x1957, o19x1958, o19x1959, o19x1696] q19x2f0Part0142 q19x2f0Part0143
    q19x2f0Part0144 q19x2f0Part0145)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0147 : Tree := (.leaf [o19x1723, o19x1956, o19x1959])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0148 : Tree := (.leaf [o19x1826,o19x1956,o19x1965])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0149 : Tree := (.leaf [o19x1826,o19x1956,o19x1965])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0150 : Tree := (.leaf
    [o19x1658,o19x1731,o19x1956,o19x1760,o19x1959])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0151 : Tree := (.split [o19x1656, o19x1839, o19x1960,
    o19x1662, o19x1961, o19x1962, o19x1963, o19x1964,
   o19x1856, o19x1696] q19x2f0Part0147 q19x2f0Part0148 q19x2f0Part0149 q19x2f0Part0150)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0152 : Tree := (.leaf [o19x1970, o19x1971])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0153 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0154 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0155 : Tree := (.leaf [o19x1656,o19x1959])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0156 : Tree := (.split [o19x1723, o19x1839, o19x1966,
    o19x1967, o19x1968, o19x1956, o19x1957, o19x1969,
   o19x1856] q19x2f0Part0152 q19x2f0Part0153 q19x2f0Part0154 q19x2f0Part0155)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0157 : Tree := (.leaf [o19x1723, o19x1711, o19x1972,
    o19x1778,
   o19x1782])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0158 : Tree := (.leaf [o19x1731,o19x1839,o19x1793])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0159 : Tree := (.leaf [o19x1723,o19x1839,o19x1973])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0160 : Tree := (.leaf [o19x1731,o19x1839,o19x1973])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0161 : Tree := (.split [o19x1656, o19x1658, o19x1659,
    o19x1662, o19x1774, o19x1718, o19x1956, o19x1760,
   o19x1683, o19x1959, o19x1856, o19x1696] q19x2f0Part0157 q19x2f0Part0158 q19x2f0Part0159
    q19x2f0Part0160)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0162 : Tree := (.split [o19x1750, o19x1655, o19x1770,
    o19x1767, o19x1657, o19x1708, o19x1660,
   o19x1773, o19x1663, o19x1790, o19x1948, o19x1669, o19x1949, o19x1791, o19x1950, o19x1776,
   o19x1672, o19x1736, o19x1763, o19x1951, o19x1766, o19x1784, o19x1692, o19x1952, o19x1953,
   o19x1954, o19x1698] q19x2f0Part0146 q19x2f0Part0151 q19x2f0Part0156 q19x2f0Part0161)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0163 : Tree := (.leaf [o19x1731, o19x1708, o19x1950,
    o19x1784, o19x1698])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0164 : Tree := (.leaf
    [o19x1984,o19x1770,o19x1889,o19x1804,o19x1985])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0165 : Tree := (.leaf
    [o19x1984,o19x1770,o19x1662,o19x1950,o19x1985,o19x1698])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0166 : Tree := (.leaf [o19x1788,o19x1731,o19x1950,o19x1698])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0167 : Tree := (.split [o19x1655,
   o19x1663, o19x1967, o19x1980, o19x1981, o19x1736, o19x1982, o19x1763, o19x1739, o19x1965,
   o19x1983, o19x1692, o19x1695] q19x2f0Part0163 q19x2f0Part0164 q19x2f0Part0165
    q19x2f0Part0166)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0168 : Tree := (.leaf [o19x1655, o19x1988])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0169 : Tree := (.leaf [o19x1885])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0170 : Tree := (.leaf [o19x1885,o19x1845])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0171 : Tree := (.leaf [o19x1885,o19x1655])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0172 : Tree := (.split [o19x1907, o19x1770, o19x1792,
    o19x1981, o19x1889, o19x1875, o19x1804, o19x1985,
   o19x1986, o19x1987, o19x1818] q19x2f0Part0168 q19x2f0Part0169 q19x2f0Part0170
    q19x2f0Part0171)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0173 : Tree := (.leaf [o19x1655, o19x1662, o19x1950,
    o19x1698])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0174 : Tree := (.leaf [o19x1990,o19x1662,o19x1889,o19x1875])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0175 : Tree := (.leaf
    [o19x1708,o19x1990,o19x1662,o19x1950,o19x1889])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0176 : Tree := (.leaf [o19x1655,o19x1889])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0177 : Tree := (.split [o19x1907, o19x1770, o19x1792,
    o19x1981, o19x1989, o19x1804, o19x1985, o19x1988,
   o19x1986, o19x1845, o19x1987, o19x1818] q19x2f0Part0173 q19x2f0Part0174 q19x2f0Part0175
    q19x2f0Part0176)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0178 : Tree := (.leaf [o19x1731, o19x1695])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0179 : Tree := (.leaf [o19x1885])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0180 : Tree := (.leaf [o19x1770,o19x1985])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0181 : Tree := (.leaf [o19x1847,o19x1731,o19x1695])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0182 : Tree := (.split [o19x1984, o19x1655, o19x1663,
    o19x1889, o19x1736, o19x1982, o19x1804, o19x1756] q19x2f0Part0178 q19x2f0Part0179
    q19x2f0Part0180 q19x2f0Part0181)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0183 : Tree := (.split [o19x1750, o19x1974, o19x1848,
    o19x1767, o19x1656, o19x1824, o19x1839, o19x1754,
   o19x1790, o19x1826, o19x1733, o19x1916, o19x1877, o19x1776, o19x1975, o19x1780, o19x1799,
   o19x1876, o19x1852, o19x1976, o19x1961, o19x1755, o19x1833, o19x1977, o19x1919, o19x1816,
   o19x1978, o19x1819, o19x1964, o19x1856, o19x1696, o19x1979, o19x1953] q19x2f0Part0167
    q19x2f0Part0172 q19x2f0Part0177 q19x2f0Part0182)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0184 : Tree := (.leaf [o19x1705, o19x1966, o19x1957])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0185 : Tree := (.leaf
    [o19x1990,o19x1966,o19x1916,o19x1982,o19x1999])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0186 : Tree := (.leaf
    [o19x1705,o19x1990,o19x1966,o19x1916,o19x1982,o19x1999])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0187 : Tree := (.leaf
    [o19x1966,o19x1826,o19x1956,o19x1982,o19x1999,o19x1963])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0188 : Tree := (.split [o19x1723, o19x1655, o19x1948,
   o19x1784, o19x1952] q19x2f0Part0184 q19x2f0Part0185 q19x2f0Part0186 q19x2f0Part0187)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0189 : Tree := (.leaf [o19x1655, o19x1952])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0190 : Tree := (.leaf [o19x1852,o19x1816])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0191 : Tree := (.leaf [o19x1816,o19x1952])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0192 : Tree := (.leaf [o19x1655,o19x1816])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0193 : Tree := (.split [o19x1984, o19x1770, o19x1824,
    o19x1916, o19x1982, o19x1799, o19x2000, o19x1985,
   o19x1979] q19x2f0Part0189 q19x2f0Part0190 q19x2f0Part0191 q19x2f0Part0192)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0194 : Tree := (.leaf [o19x1723, o19x1655, o19x1784])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0195 : Tree := (.leaf [o19x1705,o19x1985,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0196 : Tree := (.leaf [o19x1705,o19x1784,o19x2001,o19x2002])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0197 : Tree := (.leaf [o19x1655,o19x1784])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0198 : Tree := (.split [o19x1984, o19x1770, o19x1824,
    o19x1916, o19x1982, o19x2000, o19x1952, o19x1979] q19x2f0Part0194 q19x2f0Part0195
    q19x2f0Part0196 q19x2f0Part0197)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0199 : Tree := (.leaf [o19x1948, o19x1982, o19x1952,
    o19x1696])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0200 : Tree := (.leaf
    [o19x1984,o19x1656,o19x1982,o19x1985,o19x1979])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0201 : Tree := (.leaf [o19x1984,o19x1982,o19x1952,o19x1979])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0202 : Tree := (.leaf
    [o19x1656,o19x1982,o19x1952,o19x1696,o19x1979])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0203 : Tree := (.split [o19x1655, o19x1770, o19x1824,
    o19x1826, o19x1916, o19x1999, o19x1784, o19x1692] q19x2f0Part0199 q19x2f0Part0200
    q19x2f0Part0201 q19x2f0Part0202)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0204 : Tree := (.split [o19x1724, o19x1974, o19x1767,
    o19x1657, o19x1708, o19x1839, o19x1754, o19x1960,
   o19x1662, o19x1790, o19x1967, o19x1791, o19x1968, o19x1950, o19x1776, o19x1980, o19x1991,
   o19x1975, o19x1981, o19x1780, o19x1989, o19x1876, o19x1992, o19x1763, o19x1993, o19x1961,
   o19x1994, o19x1995, o19x1965, o19x1983, o19x1996, o19x1997, o19x1988, o19x1998, o19x1986,
   o19x1987, o19x1978, o19x1856, o19x1953, o19x1698] q19x2f0Part0188 q19x2f0Part0193
    q19x2f0Part0198 q19x2f0Part0203)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0205 : Tree := (.leaf [o19x1774,
   o19x1718, o19x1956, o19x1676, o19x1760, o19x1842, o19x1745, o19x1954])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0206 : Tree := (.leaf
    [o19x1826,o19x1968,o19x1780,o19x1842,o19x1756])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0207 : Tree := (.leaf
    [o19x1968,o19x1956,o19x1780,o19x1676,o19x1760,o19x1964,o19x1954])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0208 : Tree := (.leaf
    [o19x1729,o19x1662,o19x1718,o19x1829,o19x1760,o19x1842,o19x1756])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0209 : Tree := (.split [o19x1750, o19x1767, o19x1658,
    o19x1660, o19x1713,
   o19x1948, o19x1764, o19x1776, o19x1980, o19x1991, o19x1763, o19x1757, o19x1951, o19x1682,
   o19x1683, o19x1766, o19x1784, o19x1746, o19x1959, o19x1953, o19x1698] q19x2f0Part0205
    q19x2f0Part0206 q19x2f0Part0207 q19x2f0Part0208)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0210 : Tree := (.leaf [o19x1980, o19x1759, o19x2004,
    o19x1698])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0211 : Tree := (.leaf [o19x1701,o19x1916,o19x1804,o19x1842])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0212 : Tree := (.leaf
    [o19x1848,o19x1916,o19x1889,o19x1804,o19x1979])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0213 : Tree := (.leaf [o19x1701,o19x1804,o19x1842])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0214 : Tree := (.split [o19x1750, o19x1788, o19x1767,
    o19x1826, o19x1968, o19x1792, o19x1829, o19x1830,
   o19x1780, o19x1961, o19x1756, o19x1683, o19x1833, o19x1919, o19x1816, o19x1953] q19x2f0Part0210
    q19x2f0Part0211 q19x2f0Part0212 q19x2f0Part0213)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0215 : Tree := (.leaf [o19x1658, o19x1713, o19x1948,
    o19x1956, o19x1981, o19x1962, o19x1784])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0216 : Tree := (.leaf
    [o19x1967,o19x1981,o19x1756,o19x1816,o19x1819,o19x1979])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0217 : Tree := (.leaf
    [o19x1713,o19x1967,o19x1981,o19x1976,o19x1784])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0218 : Tree := (.leaf
    [o19x1713,o19x1756,o19x1682,o19x1683,o19x1784,o19x1746])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0219 : Tree := (.split [o19x1750, o19x1767, o19x1824,
    o19x1826, o19x1968, o19x1950, o19x1776, o19x1980,
   o19x1991, o19x1780, o19x1763, o19x1961, o19x1757, o19x1833, o19x1964, o19x1953, o19x1698]
    q19x2f0Part0215 q19x2f0Part0216 q19x2f0Part0217 q19x2f0Part0218)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0220 : Tree := (.leaf [o19x1750,
   o19x1729, o19x1658, o19x1840, o19x1764, o19x1763, o19x1951, o19x1766, o19x1959, o19x1953])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0221 : Tree := (.leaf
    [o19x1750,o19x1701,o19x1788,o19x1767,o19x1968,o19x1792,o19x1953])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0222 : Tree := (.leaf [o19x1750, o19x1767, o19x1968,
    o19x1764, o19x1776, o19x1780, o19x1763, o19x1833,
   o19x1816, o19x1819, o19x1964, o19x1953])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0223 : Tree := (.leaf [o19x1701,o19x1788,o19x1840,o19x1819])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0224 : Tree := (.split [o19x1824, o19x1660, o19x1826,
    o19x1714, o19x1829, o19x1830, o19x1842, o19x1756,
   o19x1757, o19x1682, o19x1683, o19x1687, o19x1759, o19x2004, o19x1698] q19x2f0Part0220
    q19x2f0Part0221 q19x2f0Part0222 q19x2f0Part0223)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0225 : Tree := (.split [o19x1655, o19x1656, o19x1657,
    o19x1731, o19x1839, o19x1754, o19x1663, o19x1790,
   o19x1665, o19x1827, o19x2003, o19x1668, o19x1669, o19x1791, o19x1793, o19x1671, o19x1736,
   o19x1737, o19x1674, o19x1755, o19x1805, o19x1739, o19x1963, o19x1998, o19x1837, o19x1692,
   o19x1695, o19x1856, o19x1696] q19x2f0Part0209 q19x2f0Part0214 q19x2f0Part0219
    q19x2f0Part0224)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0226 : Tree := (.split [o19x1728, o19x1703, o19x1789,
    o19x1730, o19x1772, o19x1664, o19x1747, o19x1666,
   o19x1932, o19x1828, o19x1752, o19x1841, o19x1933, o19x1777, o19x1785, o19x1934, o19x1779,
   o19x1735, o19x1935, o19x1936, o19x1937, o19x1803, o19x1762, o19x1938, o19x1680, o19x1853,
   o19x1939, o19x1726, o19x1765, o19x1781, o19x1685, o19x1834, o19x1835, o19x1761, o19x1758,
   o19x1815, o19x1940, o19x1941, o19x1942, o19x1943, o19x1693, o19x1944, o19x1945, o19x1946,
   o19x1947] q19x2f0Part0162 q19x2f0Part0183 q19x2f0Part0204 q19x2f0Part0225)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0227 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0228 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0229 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0230 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0231 : Tree := (.split [] q19x2f0Part0227 q19x2f0Part0228
    q19x2f0Part0229 q19x2f0Part0230)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0232 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0233 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0235 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0236 : Tree := (.split [] q19x2f0Part0232 q19x2f0Part0233
    q19x2f0Part0234 q19x2f0Part0235)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0237 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0238 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0239 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0240 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0241 : Tree := (.split [] q19x2f0Part0237 q19x2f0Part0238
    q19x2f0Part0239 q19x2f0Part0240)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0242 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0244 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0246 : Tree := (.split [] q19x2f0Part0242 q19x2f0Part0243
    q19x2f0Part0244 q19x2f0Part0245)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0247 : Tree := (.split [o19x1727, o19x1700, o19x1655,
    o19x1753, o19x1656, o19x1910, o19x1706,
   o19x1658, o19x1709, o19x1887, o19x1712, o19x1663, o19x1669, o19x1879, o19x1841, o19x2015,
   o19x2016] q19x2f0Part0231 q19x2f0Part0236 q19x2f0Part0241 q19x2f0Part0246)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0248 : Tree := (.leaf [o19x1655, o19x2022, o19x2023])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0249 : Tree := (.leaf [o19x1913,o19x1847])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0250 : Tree := (.leaf [o19x1847,o19x1799])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0251 : Tree := (.leaf [o19x1913,o19x1885])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0252 : Tree := (.split [o19x1727, o19x1788, o19x1903,
    o19x1789, o19x1706, o19x1920, o19x1865, o19x1883,
   o19x1960, o19x1887, o19x2017, o19x1790, o19x2018, o19x1792, o19x1879, o19x1850, o19x1851,
   o19x2019, o19x1796, o19x1925, o19x1800, o19x1852, o19x1831, o19x1926, o19x1867, o19x2020,
   o19x1819, o19x2021, o19x1822, o19x1931] q19x2f0Part0248 q19x2f0Part0249 q19x2f0Part0250
    q19x2f0Part0251)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0253 : Tree := (.leaf [o19x1769])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0254 : Tree := (.leaf [o19x1788])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0255 : Tree := (.leaf [o19x1879])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0256 : Tree := (.leaf [o19x1879])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0257 : Tree := (.split [o19x1700, o19x1753, o19x1910,
   o19x1709, o19x1887, o19x1712, o19x2015, o19x2016] q19x2f0Part0253 q19x2f0Part0254
    q19x2f0Part0255 q19x2f0Part0256)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0258 : Tree := (.leaf [o19x1712, o19x1692])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0259 : Tree := (.leaf [o19x1848])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0260 : Tree := (.leaf [o19x1692])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0261 : Tree := (.leaf [o19x1960,o19x2021])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0262 : Tree := (.split [o19x1847, o19x1788, o19x1865,
    o19x1861, o19x1792, o19x1850, o19x1834, o19x1855,
   o19x1880, o19x1820, o19x1860] q19x2f0Part0258 q19x2f0Part0259 q19x2f0Part0260
    q19x2f0Part0261)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0263 : Tree := (.leaf [o19x1700, o19x1753, o19x1712])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0264 : Tree := (.leaf
    [o19x1847,o19x1865,o19x1792,o19x1850,o19x1855,o19x1880])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0265 : Tree := (.leaf [o19x1655,o19x1753,o19x1813,o19x1855])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0266 : Tree := (.leaf
    [o19x1655,o19x1753,o19x1712,o19x1804,o19x1880,o19x2020,o19x1819])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0267 : Tree := (.split [o19x1788, o19x1704, o19x1824,
    o19x1709, o19x1793, o19x1802, o19x1674, o19x1834,
   o19x1845, o19x1692, o19x2029, o19x1696] q19x2f0Part0263 q19x2f0Part0264 q19x2f0Part0265
    q19x2f0Part0266)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0268 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0269 : Tree := (.leaf [o19x1847,o19x1960,o19x1792])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0270 : Tree := (.leaf [o19x1847,o19x1696])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0271 : Tree := (.leaf [o19x1847,o19x1960,o19x1964])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0272 : Tree := (.split [o19x1655, o19x1788, o19x1753,
    o19x1910, o19x1865, o19x1883, o19x1712, o19x1879,
   o19x1793, o19x2020, o19x1819, o19x2021, o19x2029] q19x2f0Part0268 q19x2f0Part0269
    q19x2f0Part0270 q19x2f0Part0271)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0273 : Tree := (.split [o19x1727, o19x1857, o19x1789,
    o19x1656, o19x1663, o19x2003, o19x1669, o19x1670,
   o19x1841, o19x1797, o19x1831, o19x1866, o19x2024, o19x2025, o19x1884, o19x1836, o19x2026,
   o19x1689, o19x1837, o19x2027, o19x1697, o19x2028] q19x2f0Part0257 q19x2f0Part0262
    q19x2f0Part0267 q19x2f0Part0272)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0274 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0275 : Tree := (.leaf [o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0276 : Tree := (.leaf [o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0277 : Tree := (.leaf [o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0278 : Tree := (.split [o19x1700] q19x2f0Part0274
    q19x2f0Part0275 q19x2f0Part0276 q19x2f0Part0277)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0279 : Tree := (.leaf [o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0280 : Tree := (.leaf [o19x1885,o19x1960,o19x1819])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0281 : Tree := (.leaf [o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0282 : Tree := (.split [o19x1727, o19x1655, o19x1788,
    o19x2030, o19x1753, o19x1910, o19x1706, o19x2031,
   o19x1865, o19x1883, o19x1709, o19x1711, o19x2022, o19x1712, o19x2018, o19x2032, o19x1879,
   o19x2033, o19x2034, o19x1841, o19x2023, o19x2035, o19x2020, o19x1964] q19x2f0Part0278
    q19x2f0Part0279 q19x2f0Part0280 q19x2f0Part0281)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0283 : Tree := (.split [o19x1701, o19x1730, o19x1878,
    o19x1731, o19x1659, o19x1825, o19x1786, o19x1840,
   o19x1664, o19x1955, o19x1827, o19x1921, o19x1932, o19x1732, o19x1733, o19x1794, o19x1829,
   o19x1933, o19x1830, o19x1721, o19x2005, o19x2006, o19x1842, o19x2007, o19x1741, o19x1757,
   o19x2008, o19x1681, o19x2009, o19x1683, o19x1751, o19x1844, o19x2010, o19x2011, o19x1882,
   o19x1759, o19x2012, o19x1941, o19x2013, o19x1818, o19x2014, o19x1693, o19x1846, o19x1695,
   o19x1823] q19x2f0Part0247 q19x2f0Part0252 q19x2f0Part0273 q19x2f0Part0282)
/-- Generated certificate helper. -/
noncomputable def q19x2f0Part0284 : Tree := (.split [] q19x2f0Part0056 q19x2f0Part0141
    q19x2f0Part0226 q19x2f0Part0283)

/-- Generated certificate tree. -/
noncomputable def q19x2f0 : Tree := q19x2f0Part0284
theorem okq19x2f0 : (covered 19 dirs19 (1, 0, 3) (1, 0, 0) (0, 1, 1) q19x2f0 |||
  (sunMask% [
      "1208z22/c30000002z134/3z12/800000000802000000008012z12/40001000000008z87/8z134",
      "/9000001z39/1080840000001z122/8z18/1z58/484z22/330000026080008001z125/4c000000",
      "030002z220/68000144a2400080002z31/160800c10082z36/4340006800000084z37/89001200",
      "008z64/2000002z17/1z257/8410082z13/4202z24/1004z15/10080400000002z36/30101z56/",
      "3z12/6z12/1808004040200100001z32/e8000001z51/1z38/40a040008z66/1008z16/2100002",
      "004z26/8800000008800000102z12/4az13/120090000028000001024z133/c000001800002z11",
      "/10404000000002020000002080000004z132/208020001z98/1z35/40101408z126/az15/4200",
      "1001z240/114000008z14/2210000c240028000802z50/1z10/1z53/12z107/2840000108004z3",
      "7/4844200001z393/4024z15/11022000000008z134/1z41/620001201az40/1000000142001z3",
      "9/1208z45/810002z69/2z24/400000"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
