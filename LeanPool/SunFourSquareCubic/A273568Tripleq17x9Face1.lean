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


/-- Subdivision tree `q17x9f1` for the tripleq17x9face1 case. -/
noncomputable def q17x9f1 : Tree :=
  (.split [] (.split [o17x5703, o17x5704, o17x1882, o17x1883, o17x1884, o17x5705, o17x5706,
    o17x1889, o17x1892, o17x1896, o17x1897, o17x1898, o17x5707, o17x1900, o17x5708, o17x5709,
    o17x5710, o17x5711, o17x5712, o17x5713, o17x1903, o17x2095, o17x5714, o17x1905, o17x1906,
    o17x5715, o17x5716, o17x5717, o17x1908, o17x1910, o17x1911, o17x5718, o17x5719, o17x5720,
    o17x5721, o17x1914, o17x1915, o17x5722, o17x5723] (.split [o17x1589, o17x1918, o17x1919,
    o17x1920, o17x5724, o17x5725, o17x2171, o17x5726, o17x5727, o17x2082, o17x5728, o17x5683,
    o17x2281, o17x2087, o17x1949, o17x2156, o17x5729, o17x5730] (.leaf [o17x5731])
 (.split [o17x5732,o17x5733] (.leaf [o17x5731])
 (.leaf [o17x1961])
 (.leaf [o17x1567])
 (.leaf [o17x5731]))
 (.split [o17x2179,o17x5734] (.leaf [o17x1567])
 (.leaf [o17x1567])
 (.leaf [o17x2327])
 (.leaf [o17x1567]))
 (.leaf [o17x5731]))
 (.split [o17x1589, o17x5732, o17x1919, o17x1934, o17x5725, o17x1938, o17x2034, o17x5735,
   o17x5726, o17x2163, o17x1944, o17x1945, o17x2281, o17x5736, o17x1929, o17x5737, o17x1951]
   (.split [o17x1918, o17x1920, o17x2171, o17x5727, o17x2082, o17x5683, o17x5729, o17x5730]
   (.leaf [o17x5738, o17x5733])
 (.leaf [o17x5738,o17x5739])
 (.leaf [o17x5733,o17x2087])
 (.leaf [o17x5738]))
 (.split [o17x5738,o17x5739,o17x5740,o17x2245] (.leaf [o17x1918])
 (.leaf [o17x5731])
 (.leaf [o17x1918])
 (.leaf [o17x5731]))
 (.split [o17x1918, o17x2001, o17x5741, o17x2082, o17x5683, o17x5733, o17x1931, o17x5742,
   o17x1983] (.leaf [o17x2171, o17x2087, o17x5729, o17x1964])
 (.leaf [o17x5739,o17x5740])
 (.leaf [o17x1841,o17x2171])
 (.leaf [o17x5738]))
 (.leaf [o17x5738,o17x5739,o17x5743]))
 (.split [o17x1589, o17x5732, o17x1918, o17x1919, o17x5724, o17x5725, o17x2171, o17x1812,
   o17x2001, o17x5735, o17x5726, o17x2163, o17x2082, o17x5683, o17x5734, o17x5733, o17x2281,
   o17x2087, o17x1931, o17x1961, o17x5729, o17x1983] (.split [o17x1841, o17x5742, o17x5744]
   (.leaf [o17x5515, o17x1984])
 (.leaf [])
 (.leaf [])
 (.leaf [o17x1920]))
 (.split [o17x1841,o17x5742,o17x5737] (.leaf [o17x5744])
 (.leaf [])
 (.leaf [o17x5744])
 (.leaf [o17x1964]))
 (.split [o17x1841,o17x5742,o17x5744] (.leaf [])
 (.leaf [o17x5737])
 (.leaf [o17x5745])
 (.leaf [o17x5737]))
 (.split [o17x1964] (.leaf [o17x1920])
 (.leaf [o17x1920])
 (.leaf [o17x1841,o17x5742])
 (.leaf [o17x1920])))
 (.leaf [o17x5731]))
 (.leaf [o17x5731])
 (.split [o17x1918, o17x5746, o17x5747, o17x5748, o17x1937, o17x2079, o17x1966, o17x5749,
   o17x2001, o17x1954, o17x1962, o17x5750, o17x1900, o17x5741, o17x2082, o17x5751, o17x2044,
   o17x5752, o17x5753, o17x5728, o17x2058, o17x5754, o17x5755, o17x2083, o17x5756, o17x1911,
   o17x5757, o17x1931, o17x5718, o17x5742, o17x2266, o17x5737, o17x1915] (.split [o17x1589,
   o17x5758, o17x5759, o17x1883, o17x1922, o17x1841, o17x2068, o17x1889, o17x5642, o17x1812,
   o17x1895, o17x5735, o17x2104, o17x5707, o17x1778, o17x2163, o17x5637, o17x5716, o17x5760,
   o17x2180, o17x5733, o17x5761, o17x5762, o17x5763, o17x2087, o17x5729] (.split [o17x5732,
   o17x5764, o17x5765, o17x5641, o17x2171, o17x2179] (.leaf [o17x5745])
 (.leaf [o17x5745])
 (.leaf [o17x5745])
 (.leaf [o17x2281]))
 (.split [o17x5732,o17x5764,o17x5765,o17x1803,o17x2179,o17x5766] (.leaf [o17x2171,o17x5767])
 (.leaf [])
 (.leaf [o17x5745])
 (.leaf [o17x2281,o17x5767]))
 (.split [o17x5764,o17x5745,o17x5545,o17x5768,o17x5621,o17x1803,o17x2179] (.leaf [o17x5641])
 (.leaf [])
 (.leaf [o17x5641])
 (.leaf [o17x5641]))
 (.split [o17x5732,o17x5765,o17x5641,o17x5725,o17x2171,o17x2179,o17x2281] (.leaf [])
 (.leaf [o17x5766])
 (.leaf [o17x5766])
 (.leaf [])))
 (.split [o17x5662, o17x2063, o17x1882, o17x5759, o17x2068, o17x5769, o17x1938, o17x5770,
   o17x5771, o17x5740, o17x5772, o17x2095, o17x5773, o17x2257, o17x5774, o17x5775, o17x2199,
   o17x5776, o17x5658, o17x5777, o17x2018, o17x1815, o17x2254, o17x5778] (.leaf [o17x5731])
 (.leaf [o17x5731])
 (.split [o17x2098, o17x2099, o17x5634, o17x5635, o17x5779, o17x5780, o17x5781, o17x5735,
   o17x1803, o17x2052, o17x5782, o17x1956, o17x5763] (.leaf [o17x5745, o17x5739, o17x5783])
 (.leaf [o17x1754,o17x5784])
 (.leaf [o17x5745,o17x5784,o17x5783])
 (.leaf [o17x5731]))
 (.leaf [o17x5731]))
 (.split [o17x2098, o17x2099, o17x5758, o17x5764, o17x5745, o17x5759, o17x5634, o17x1922,
   o17x1841, o17x2068, o17x1837, o17x5642, o17x5780, o17x5781, o17x5735, o17x1803, o17x2163,
   o17x5785, o17x2061, o17x2325, o17x5775, o17x5783, o17x5786, o17x5763, o17x5787, o17x5766]
   (.split [o17x1589, o17x5545, o17x1895, o17x5768, o17x5621, o17x2179] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x2063,o17x5635,o17x2049,o17x5545,o17x5782,o17x2095] (.leaf [o17x5656])
 (.leaf [o17x5662,o17x5784])
 (.leaf [o17x5784,o17x5656])
 (.leaf [o17x5662]))
 (.split [o17x5656, o17x5635, o17x2049, o17x5545, o17x5768, o17x5782, o17x2088] (.leaf [o17x1589,
   o17x2179, o17x5632])
 (.leaf [o17x5784,o17x2095])
 (.leaf [o17x5784,o17x2179,o17x5632])
 (.leaf [o17x2179,o17x2095]))
 (.split [o17x1897,o17x2095,o17x5610] (.leaf [o17x1589,o17x5545,o17x1895,o17x2179,o17x2088])
 (.leaf [o17x2063,o17x1883,o17x5635,o17x2049,o17x5545,o17x1943])
 (.leaf [o17x5656,o17x2049,o17x5545,o17x5782,o17x2088])
 (.leaf [o17x5732,o17x5765])))
 (.split [o17x5732, o17x1919, o17x5758, o17x5765, o17x1882, o17x2075, o17x1938, o17x5735,
   o17x1897, o17x1898, o17x5726, o17x5740, o17x2163, o17x5788, o17x5772, o17x2095, o17x1913,
   o17x5789, o17x5790, o17x1815] (.split [o17x1589, o17x5703, o17x1889, o17x2281] (.leaf
   [o17x1841, o17x2068, o17x2171, o17x5736, o17x1914, o17x1983])
 (.leaf [o17x5739,o17x1841,o17x2068])
 (.leaf [o17x1841,o17x2068,o17x5771,o17x5763,o17x1983])
 (.leaf [o17x5739]))
 (.leaf [o17x5731])
 (.split [o17x5764, o17x1883, o17x5705, o17x1841, o17x2068, o17x5769, o17x1812, o17x5771,
   o17x1895, o17x1778, o17x5773, o17x5774, o17x5658, o17x2018] (.leaf [o17x1589, o17x2281,
   o17x5763])
 (.leaf [o17x5731])
 (.leaf [o17x1754,o17x2098,o17x5739])
 (.leaf [o17x5731]))
 (.leaf [o17x5731])))
 (.split [o17x5738, o17x5703, o17x1919, o17x2075, o17x5791, o17x2030, o17x5792, o17x5793,
   o17x2079, o17x1938, o17x2020, o17x1892, o17x5700, o17x5794, o17x2034, o17x2071, o17x5735,
   o17x1973, o17x2104, o17x5740, o17x2105, o17x5727, o17x5795, o17x5796, o17x5752, o17x5797,
   o17x5720, o17x5736, o17x1951] (.leaf [o17x5731])
 (.leaf [o17x5731])
 (.leaf [o17x5731])
 (.leaf [o17x5731])))
theorem okq17x9f1 : (covered 17 dirs17 (4, 1, 2) (-1, 0, 0) (0, 1, 1) q17x9f1 |||
  (sunMask% [
      "228z20/8z647/10088001z717/11z1102/1z259/2z352/2400000000488z18/2800004z12/8z45",
      "/8z114/440000000001z12/4z84/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
