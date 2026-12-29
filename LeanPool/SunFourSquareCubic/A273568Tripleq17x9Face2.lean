/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x9 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x9f2` for the tripleq17x9face2 case. -/
noncomputable def q17x9f2 : Tree :=
  (.split [] (.split [o17x5531, o17x1590, o17x5745, o17x5641, o17x5634, o17x5533, o17x5555,
    o17x5535, o17x5553, o17x5537, o17x5678, o17x1812, o17x5557, o17x5798, o17x1690, o17x5548,
    o17x1805, o17x5637, o17x1643, o17x1705, o17x1644, o17x2136, o17x5667, o17x5799, o17x2140,
    o17x1809, o17x5800, o17x2142, o17x5801, o17x2145, o17x1873, o17x2146, o17x2147, o17x5633,
    o17x5802] (.leaf [o17x1567, o17x1568, o17x1602, o17x5725, o17x1779, o17x1732, o17x2151])
 (.split [o17x1602, o17x5511, o17x5512, o17x1538, o17x5513, o17x5556, o17x5515, o17x2068,
   o17x1542, o17x2151, o17x5803, o17x1617, o17x5638, o17x5639, o17x1931, o17x5804] (.leaf
   [o17x1567, o17x1568])
 (.split [o17x1567] (.leaf [o17x1568])
 (.leaf [])
 (.leaf [o17x1841])
 (.leaf [o17x1568]))
 (.leaf [o17x1567,o17x1568])
 (.leaf [o17x1567,o17x1568]))
 (.split [o17x5656, o17x2068, o17x1542, o17x5664, o17x5676, o17x1691, o17x5805, o17x2151,
   o17x2152, o17x5806, o17x5807, o17x1617, o17x5734, o17x5808, o17x2155, o17x1931, o17x2156,
   o17x5669] (.split [o17x1568, o17x1602, o17x5512, o17x1538, o17x5725, o17x5515] (.leaf
   [o17x1567])
 (.leaf [o17x1567])
 (.leaf [o17x1934,o17x5511])
 (.leaf [o17x1567]))
 (.split [o17x1602, o17x1538, o17x1539, o17x5682, o17x1841, o17x1591, o17x1803, o17x5638,
   o17x5809] (.leaf [o17x1567])
 (.leaf [o17x1567])
 (.leaf [o17x1934,o17x5810])
 (.leaf [o17x1934,o17x5725,o17x5810,o17x5722]))
 (.split [o17x1934, o17x5724, o17x1937, o17x1591, o17x1575, o17x5735, o17x1803, o17x2163,
   o17x5810, o17x5733, o17x1974, o17x1730] (.leaf [])
 (.leaf [o17x1683])
 (.leaf [o17x5729,o17x2187])
 (.leaf [o17x2159,o17x5729]))
 (.split [o17x1934, o17x5724, o17x5725, o17x5621, o17x1575, o17x2163, o17x2159, o17x5733,
   o17x5638, o17x5722] (.leaf [o17x1568, o17x1602, o17x2160])
 (.leaf [o17x1602,o17x5810])
 (.leaf [o17x1918,o17x1937])
 (.leaf [o17x1918,o17x1602])))
 (.split [o17x1602, o17x2160, o17x5656, o17x5534, o17x5811, o17x5725, o17x5515, o17x2163,
   o17x2151, o17x5734, o17x5733, o17x5638, o17x5812, o17x5813] (.leaf [o17x1568])
 (.leaf [o17x1568])
 (.split [o17x1934,o17x1931] (.leaf [o17x1568])
 (.leaf [o17x1568])
 (.leaf [])
 (.leaf [o17x1568]))
 (.leaf [o17x1568])))
 (.split [o17x1589, o17x1538, o17x5555, o17x1841, o17x2068, o17x1542, o17x5642, o17x5657,
   o17x1574, o17x5636, o17x1600, o17x5664, o17x1796, o17x1803, o17x1836, o17x5661, o17x1805,
   o17x5637, o17x5629, o17x2158, o17x1806, o17x5814, o17x5667, o17x1730, o17x2167, o17x5815,
   o17x1852, o17x2142, o17x1810, o17x2169, o17x1815, o17x5809, o17x5778, o17x2170] (.split
   [o17x2327, o17x1570, o17x5641, o17x5634, o17x1539, o17x5535, o17x5553, o17x5537, o17x5515,
   o17x5538, o17x2171, o17x1812, o17x1591, o17x2151, o17x1643, o17x1644, o17x5816, o17x5817,
   o17x1617, o17x2138, o17x1734, o17x1619, o17x1560, o17x1931, o17x1706, o17x1850, o17x5583,
   o17x1683, o17x1873, o17x5633] (.split [o17x1590, o17x1602, o17x5511, o17x5512, o17x5517,
   o17x1701, o17x5518, o17x5638] (.leaf [o17x5533, o17x5516])
 (.leaf [])
 (.leaf [])
 (.leaf [o17x5533,o17x5669]))
 (.split [o17x1602, o17x5599, o17x5818, o17x5682, o17x5517, o17x1701, o17x5638, o17x5666,
   o17x5650] (.leaf [o17x5560])
 (.leaf [o17x5587,o17x1778])
 (.leaf [o17x1778])
 (.leaf [o17x1778]))
 (.split [o17x1590, o17x5599, o17x5818, o17x5682, o17x5668, o17x1778, o17x5648, o17x5666,
   o17x5669] (.leaf [o17x1602, o17x5517, o17x5638])
 (.leaf [o17x5662])
 (.leaf [o17x5662])
 (.leaf [o17x1602,o17x1837,o17x5638]))
 (.split [o17x1590, o17x1602, o17x5818, o17x5682, o17x1679, o17x5638, o17x2155, o17x5669] (.leaf
   [o17x5533, o17x5517, o17x5518])
 (.leaf [o17x5533,o17x5517,o17x5666])
 (.leaf [o17x5533])
 (.leaf [o17x5533])))
 (.split [o17x1590, o17x1570, o17x5656, o17x5534, o17x1539, o17x5535, o17x5537, o17x1701,
   o17x1591, o17x5668, o17x5621, o17x1802, o17x1778, o17x5819, o17x1643, o17x1644, o17x1979,
   o17x5648, o17x5666, o17x1706, o17x5640, o17x2316, o17x1731] (.split [o17x5662, o17x5634,
   o17x5627] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x5662,o17x5599,o17x5627] (.leaf [])
 (.leaf [o17x5669])
 (.leaf [o17x5669])
 (.leaf [o17x5669]))
 (.split [o17x5662,o17x5608,o17x5669] (.leaf [o17x5627])
 (.leaf [o17x5627])
 (.leaf [o17x5627])
 (.leaf []))
 (.split [o17x5662,o17x5634,o17x5820,o17x5669] (.leaf [o17x5627])
 (.leaf [o17x5627])
 (.leaf [])
 (.leaf [])))
 (.split [o17x5662, o17x1590, o17x5745, o17x5656, o17x1539, o17x5553, o17x5668, o17x5621,
   o17x1778, o17x5762, o17x5669, o17x1683, o17x2183, o17x1731] (.split [o17x5537, o17x1931,
   o17x1706, o17x5820, o17x2316] (.leaf [o17x5641])
 (.leaf [o17x1701])
 (.leaf [o17x1701,o17x2179])
 (.leaf [o17x5641,o17x2179]))
 (.split [o17x5645,o17x1701,o17x5660,o17x5608] (.leaf [o17x5820])
 (.leaf [o17x5784])
 (.leaf [o17x5784,o17x2179])
 (.leaf [o17x5784,o17x2179]))
 (.split [o17x5784,o17x2244,o17x2179,o17x5660,o17x5608,o17x2089,o17x5821] (.leaf [o17x5537])
 (.leaf [o17x1701])
 (.leaf [])
 (.leaf []))
 (.split [o17x5768,o17x2179,o17x5660,o17x5799,o17x1931] (.leaf [o17x5641,o17x5537])
 (.leaf [o17x5537,o17x2316])
 (.leaf [o17x2089,o17x5821])
 (.leaf [o17x5641,o17x5527])))
 (.split [o17x1590, o17x5745, o17x5641, o17x5634, o17x5818, o17x5553, o17x2171, o17x1812,
   o17x5668, o17x1690, o17x1691, o17x1644, o17x1979, o17x5630, o17x2083, o17x1617, o17x2138,
   o17x2155, o17x5527, o17x1931, o17x5822, o17x5669] (.split [o17x5533, o17x5656, o17x1539,
   o17x5535, o17x1937, o17x5682, o17x5537, o17x1591, o17x5676, o17x5548, o17x2151, o17x1643,
   o17x5807, o17x5583, o17x1683, o17x1983, o17x5633] (.leaf [o17x1602, o17x2180, o17x5648,
   o17x1734])
 (.leaf [o17x1837,o17x5648,o17x1734,o17x1706,o17x1850])
 (.leaf [o17x5810,o17x2180,o17x5648])
 (.leaf [o17x5810,o17x2180]))
 (.split [o17x1539, o17x5535, o17x1937, o17x5537, o17x1837, o17x1591, o17x1778, o17x2151,
   o17x1643, o17x5816, o17x5817, o17x5648, o17x5666, o17x5650, o17x5583, o17x1683] (.leaf
   [o17x5682, o17x1734, o17x1706, o17x1850, o17x1731])
 (.leaf [o17x5662,o17x1706,o17x2316,o17x1731])
 (.leaf [o17x5662,o17x1706,o17x2316,o17x2183])
 (.leaf [o17x5662,o17x5682,o17x2183,o17x5633]))
 (.split [o17x5662, o17x5656, o17x1703, o17x2179, o17x1778, o17x1683, o17x2183, o17x1731] (.leaf
   [o17x5537])
 (.leaf [o17x5537])
 (.leaf [])
 (.leaf [o17x5537]))
 (.split [o17x5533, o17x5656, o17x1937, o17x5537, o17x1837, o17x1591, o17x5735, o17x5805,
   o17x2151, o17x5810, o17x1643, o17x5807, o17x2180, o17x1683, o17x5730, o17x5823, o17x5633,
   o17x5824] (.leaf [o17x1934, o17x5535, o17x5583])
 (.leaf [o17x5535,o17x5648,o17x5583,o17x2183])
 (.leaf [o17x5662,o17x2183])
 (.leaf [o17x1934,o17x5535,o17x5716,o17x5733,o17x5722]))))
 (.split [o17x1589, o17x5745, o17x5634, o17x5656, o17x1922, o17x1937, o17x5825, o17x5553,
   o17x1841, o17x2068, o17x1966, o17x1837, o17x5545, o17x5538, o17x2171, o17x5668, o17x5621,
   o17x2179, o17x1778, o17x5810, o17x5716, o17x5630, o17x2180, o17x2138, o17x1730, o17x2331,
   o17x5783, o17x5639, o17x5763, o17x2087, o17x5826, o17x2265, o17x5729, o17x5721, o17x2183,
   o17x1731] (.split [o17x1590, o17x5641, o17x1542, o17x1842, o17x1812, o17x5735, o17x1796,
   o17x1803, o17x1836, o17x5709, o17x1979, o17x5807, o17x1617, o17x1635, o17x5667, o17x5827,
   o17x1585, o17x5632, o17x2185, o17x1931, o17x5822, o17x5669, o17x5809, o17x5778] (.split
   [o17x1934, o17x1574, o17x1691, o17x5733, o17x5730, o17x5823, o17x2187] (.leaf [o17x1918])
 (.leaf [o17x5662])
 (.leaf [o17x5662])
 (.leaf [o17x1918]))
 (.split [o17x5662,o17x1691,o17x1805] (.leaf [o17x1683])
 (.leaf [o17x1683,o17x5828])
 (.leaf [o17x1918])
 (.leaf [o17x1918]))
 (.split [o17x1918,o17x5764,o17x5759,o17x1574] (.leaf [o17x1691])
 (.leaf [o17x5784,o17x1703])
 (.leaf [o17x2082,o17x5829])
 (.leaf [o17x2082,o17x5829]))
 (.split [o17x1918,o17x5759,o17x5733,o17x5830,o17x5730] (.leaf [o17x1691])
 (.leaf [o17x1691])
 (.leaf [o17x2082])
 (.leaf [o17x2082])))
 (.split [o17x5662, o17x1590, o17x1574, o17x5768, o17x1803, o17x5660, o17x5709, o17x1585,
   o17x5669, o17x5655, o17x5809, o17x5831, o17x5723] (.split [o17x5784, o17x1703, o17x5632,
   o17x1683] (.leaf [o17x5641, o17x1931])
 (.leaf [o17x1931])
 (.leaf [])
 (.leaf [o17x5641,o17x1931]))
 (.split [o17x5784,o17x5832,o17x1683] (.leaf [o17x2244,o17x5821])
 (.leaf [o17x2244,o17x5821])
 (.leaf [o17x2244,o17x5821])
 (.leaf []))
 (.split [o17x5784,o17x5832,o17x5757] (.leaf [o17x5632,o17x1683])
 (.leaf [o17x1683])
 (.leaf [o17x1918,o17x1683])
 (.leaf [o17x1918,o17x5632]))
 (.split [o17x1918,o17x5784,o17x5632,o17x5737] (.leaf [o17x5641,o17x1931])
 (.leaf [o17x5832,o17x1683])
 (.leaf [o17x5757])
 (.leaf [o17x5757,o17x1931])))
 (.split [o17x1918, o17x5758, o17x5764, o17x5746, o17x5759, o17x5780, o17x1842, o17x1812,
   o17x5768, o17x5750, o17x1803, o17x2082, o17x5728, o17x1808, o17x5632, o17x5757, o17x1931,
   o17x5669, o17x5737, o17x5829] (.split [o17x1590] (.leaf [o17x1806])
 (.leaf [o17x5662])
 (.leaf [o17x1806])
 (.leaf []))
 (.split [o17x1590,o17x1806] (.leaf [o17x5662])
 (.leaf [o17x5662])
 (.leaf [o17x5662])
 (.leaf []))
 (.split [o17x1590] (.leaf [o17x1806])
 (.leaf [o17x1806])
 (.leaf [o17x1806])
 (.leaf []))
 (.split [] (.leaf [o17x1590])
 (.leaf [o17x1590])
 (.leaf [o17x1590])
 (.leaf [])))
 (.split [o17x1918, o17x5746, o17x5641, o17x5759, o17x5780, o17x1812, o17x2001, o17x5750,
   o17x5735, o17x1898, o17x2163, o17x2082, o17x5728, o17x1979, o17x5807, o17x5733, o17x5830,
   o17x5632, o17x2185, o17x1931, o17x5742, o17x5828] (.split [o17x1590, o17x5764, o17x1796]
   (.leaf [o17x5719])
 (.leaf [o17x5730])
 (.leaf [o17x5719])
 (.leaf [o17x5719]))
 (.split [o17x5758,o17x5764,o17x5829] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x5758,o17x5764,o17x5741] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x5758,o17x5764,o17x5719] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))))
 (.split [o17x1918, o17x5833, o17x5641, o17x5724, o17x5656, o17x5725, o17x5657, o17x5664,
   o17x5735, o17x1796, o17x2179, o17x1900, o17x2163, o17x1578, o17x2284, o17x5788, o17x1851,
   o17x2095, o17x2152, o17x1979, o17x1617, o17x5734, o17x5733, o17x2200, o17x2185, o17x2087,
   o17x1931, o17x1961, o17x2093, o17x5742, o17x5729, o17x5730, o17x5823, o17x5834, o17x5813]
   (.split [o17x1590, o17x2098, o17x1919, o17x5745, o17x5535, o17x5515, o17x5835, o17x2171,
   o17x1895, o17x5798, o17x1600, o17x1896, o17x5548, o17x5836, o17x5837, o17x1830, o17x5699,
   o17x2153, o17x1644, o17x5815, o17x5812, o17x5838] (.leaf [o17x1920, o17x1984])
 (.split [o17x1575,o17x5638,o17x5839] (.leaf [o17x5531,o17x1691])
 (.leaf [o17x5531,o17x1691])
 (.leaf [o17x1589,o17x2082])
 (.leaf [o17x5531,o17x1920]))
 (.split [o17x1984,o17x2082] (.leaf [o17x1920])
 (.leaf [])
 (.leaf [o17x1841])
 (.leaf [o17x1920]))
 (.leaf [o17x1920,o17x1984]))
 (.split [o17x1589, o17x1590, o17x5745, o17x5634, o17x5553, o17x1841, o17x5515, o17x1542,
   o17x1812, o17x2135, o17x5768, o17x5621, o17x1600, o17x5548, o17x5810, o17x5632, o17x5822,
   o17x5669, o17x2147] (.split [o17x5535, o17x1574, o17x1691, o17x1643] (.leaf [o17x1919])
 (.leaf [o17x1919])
 (.leaf [o17x1919])
 (.leaf [o17x1919,o17x1984]))
 (.split [o17x1937,o17x1574,o17x1691,o17x1805] (.leaf [o17x1803])
 (.leaf [o17x1922])
 (.leaf [o17x1919])
 (.leaf [o17x1919]))
 (.split [o17x1919,o17x1937,o17x2082,o17x5830] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.leaf [o17x1919,o17x1937,o17x1895,o17x1984,o17x2082]))
 (.split [o17x1589, o17x1919, o17x1922, o17x1937, o17x5553, o17x1841, o17x1889, o17x1837,
   o17x5642, o17x2171, o17x1895, o17x5768, o17x2071, o17x1896, o17x1898, o17x2104, o17x5837,
   o17x2082, o17x1905, o17x5728, o17x5629, o17x2153, o17x5817, o17x1980, o17x5761, o17x5632,
   o17x1949, o17x5719, o17x5838] (.split [o17x2327, o17x5745, o17x5515, o17x1984, o17x5839]
   (.leaf [o17x1590])
 (.leaf [o17x1590])
 (.leaf [o17x5780])
 (.leaf [o17x5780]))
 (.split [o17x2327,o17x5745,o17x5746] (.leaf [o17x5839])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x5745,o17x5746,o17x5545] (.leaf [o17x5744])
 (.leaf [o17x5744])
 (.leaf [o17x5744])
 (.leaf [o17x5744]))
 (.split [o17x2327,o17x5704,o17x5515,o17x2281,o17x5744] (.leaf [o17x5745])
 (.leaf [o17x5745])
 (.leaf [])
 (.leaf [o17x1984])))
 (.split [o17x1589, o17x1919, o17x1920, o17x1883, o17x1922, o17x5515, o17x1933, o17x1892,
   o17x5835, o17x2171, o17x1895, o17x5798, o17x1600, o17x2071, o17x1896, o17x1984, o17x2104,
   o17x5837, o17x5727, o17x2082, o17x1905, o17x1987, o17x5728, o17x1980, o17x5761, o17x2202,
   o17x2281, o17x5815, o17x1949, o17x5719, o17x5838, o17x5744] (.split [o17x2327] (.leaf
   [o17x5731])
 (.leaf [o17x5731])
 (.leaf [o17x5731])
 (.leaf [o17x5731]))
 (.split [o17x2327] (.leaf [o17x5745])
 (.leaf [o17x5745])
 (.leaf [o17x5704])
 (.leaf [o17x5704]))
 (.leaf [o17x2327,o17x5704])
 (.leaf [o17x5731]))))
theorem okq17x9f2 : (covered 17 dirs17 (4, 1, 2) (0, 1, 0) (1, 0, 1) q17x9f2 |||
  (sunMask% [
      "2z340/2z86/2z52/1z235/41000000004z61/1z20/4z16/2z140/6z20/2z22/13z41/600000003",
      "008z111/2z164/8z84/8z55/4z18/3z18/2z15/44004400000000100000000880014002z44/3z2",
      "2/4z13/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
