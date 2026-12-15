/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1Classes
public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1Signature1
public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1Signature2
public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1Signature3
public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1Signature4
public import LeanPool.Freely290.GroupedCosetCommonMask

/-! # Candidate 27 kernel grouped 5278 genus 1 joint

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped5278Genus1JointSmallKey0 :
    groupedCosetKeyValid 119 candidate27KernelGrouped5278Genus1Factor13ClassesGroup
        candidate27KernelGrouped5278Genus1Factor14ClassesGroup
        candidate27KernelGrouped5278Genus1Factor29ClassesGroup (1, 0, 0) =
      true :=
  by
  apply groupedJointSet_of_common_mask 0x4000000000001f80000001ffffffff <;> decide +kernel

private def candidate27KernelGrouped5278Genus1Keys : List GroupedCosetKey :=
  [(1, 0, 0), (1, 0, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2)]
private theorem candidate27KernelGrouped5278Genus1AllKeys :
    ∀ key ∈ candidate27KernelGrouped5278Genus1Keys,
      groupedCosetKeyValid 119 candidate27KernelGrouped5278Genus1Factor13ClassesGroup
          candidate27KernelGrouped5278Genus1Factor14ClassesGroup
          candidate27KernelGrouped5278Genus1Factor29ClassesGroup key =
        true :=
  by
  intro key hk
  simp only [candidate27KernelGrouped5278Genus1Keys, List.mem_cons, List.not_mem_nil,
    or_false] at hk
  rcases hk with h | h | h | h | h
  · subst key; exact candidate27KernelGrouped5278Genus1JointSmallKey0
  · subst key; exact candidate27KernelGrouped5278Genus1Key1
  · subst key; exact candidate27KernelGrouped5278Genus1Key2
  · subst key; exact candidate27KernelGrouped5278Genus1Key3
  · subst key; exact candidate27KernelGrouped5278Genus1Key4
private def candidate27KernelGrouped5278Genus1CoversResidues (xs : List ℕ) : Bool :=
  groupedCosetSignatureCoverage xs 2639 2 candidate27KernelGrouped5278Genus1Keys
    (fun r ↦
      (candidate27KernelGrouped5278Genus1Factor13ClassesIndex (r % 13),
        candidate27KernelGrouped5278Genus1Factor14ClassesIndex (r % 14),
        candidate27KernelGrouped5278Genus1Factor29ClassesIndex (r % 29)))
private theorem candidate27KernelGrouped5278Genus1AppendCovered {xs ys : List ℕ}
    (hx : candidate27KernelGrouped5278Genus1CoversResidues xs = true)
    (hy : candidate27KernelGrouped5278Genus1CoversResidues ys = true) :
    candidate27KernelGrouped5278Genus1CoversResidues (xs ++ ys) = true :=
  by
  unfold candidate27KernelGrouped5278Genus1CoversResidues
    groupedCosetSignatureCoverage at *
  rw [List.all_append, hx, hy, Bool.true_and]
private theorem candidate27KernelGrouped5278Genus1CoveredFrom0 :
    candidate27KernelGrouped5278Genus1CoversResidues
        [5, 6, 19, 20, 21, 24, 31, 33, 34, 41, 45, 47, 54, 59, 70, 73, 76, 80, 83, 84, 89,
          96, 97, 98, 110, 111, 115, 119, 122, 124, 125, 132, 136, 138, 145, 150, 164,
          167, 171, 174, 180, 187, 188, 189, 201, 202, 203, 206, 213, 215, 216, 223, 227,
          229, 236, 241, 255, 258, 262, 265, 271, 278, 279, 280] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped5278Genus1CoveredFrom64 :
    candidate27KernelGrouped5278Genus1CoversResidues
        [292, 293, 297, 301, 304, 306, 307, 314, 318, 320, 327, 332, 336, 346, 349, 353,
          356, 362, 369, 370, 383, 384, 385, 388, 392, 395, 397, 398, 405, 409, 411, 418,
          423, 427, 437, 440, 444, 447, 453, 460, 461, 462, 474, 475, 476, 479, 483, 486,
          488, 489, 496, 500, 502, 509, 514, 525, 528, 531, 535, 538, 539, 544, 551,
          552] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped5278Genus1CoveredFrom128 :
    candidate27KernelGrouped5278Genus1CoversResidues
        [553, 565, 566, 570, 577, 579, 580, 587, 591, 593, 600, 605, 609, 619, 622, 626,
          629, 630, 635, 642, 643, 656, 657, 661, 665, 668, 670, 671, 678, 682, 684, 691,
          696, 707, 710, 713, 717, 720, 726, 733, 734, 735, 747, 748, 752, 756, 759, 761,
          762, 769, 773, 775, 782, 787, 791, 798, 801, 804, 808, 811, 812, 817, 824,
          825] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped5278Genus1CoveredFrom192 :
    candidate27KernelGrouped5278Genus1CoversResidues
        [826, 838, 839, 843, 850, 852, 853, 860, 864, 866, 873, 878, 882, 889, 892, 895,
          899, 902, 908, 915, 916, 917, 929, 930, 931, 934, 938, 941, 943, 944, 951, 955,
          957, 964, 969, 983, 986, 990, 993, 994, 999, 1006, 1007, 1020, 1021, 1025, 1029,
          1032, 1034, 1035, 1042, 1046, 1048, 1055, 1060, 1071, 1074, 1077, 1081, 1084,
          1085, 1090, 1097, 1098] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped5278Genus1CoveredFrom256 :
    candidate27KernelGrouped5278Genus1CoversResidues
        [1099, 1111, 1112, 1113, 1116, 1120, 1123, 1125, 1126, 1133, 1137, 1139, 1146,
          1151, 1162, 1165, 1168, 1172, 1175, 1181, 1188, 1189, 1202, 1203, 1204, 1207,
          1214, 1216, 1217, 1224, 1228, 1230, 1237, 1242, 1256, 1259, 1263, 1266, 1272,
          1279, 1280, 1293, 1294, 1295, 1298, 1302, 1305, 1307, 1308, 1315, 1319, 1321,
          1328, 1333, 1337, 1344, 1347, 1350, 1354, 1357, 1363, 1370, 1371, 1384] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped5278Genus1CoveredFrom320 :
    candidate27KernelGrouped5278Genus1CoversResidues
        [1385, 1389, 1396, 1398, 1399, 1406, 1410, 1412, 1419, 1424, 1435, 1438, 1441,
          1445, 1448, 1454, 1461, 1462, 1475, 1476, 1477, 1480, 1487, 1489, 1490, 1497,
          1501, 1503, 1510, 1515, 1519, 1526, 1529, 1532, 1536, 1539, 1540, 1545, 1552,
          1553, 1554, 1566, 1567, 1568, 1571, 1578, 1580, 1581, 1588, 1592, 1594, 1601,
          1606, 1610, 1620, 1623, 1627, 1630, 1636, 1643, 1644, 1645, 1657, 1658] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped5278Genus1CoveredFrom384 :
    candidate27KernelGrouped5278Genus1CoversResidues
        [1662, 1669, 1671, 1672, 1679, 1683, 1685, 1692, 1697, 1701, 1708, 1711, 1714,
          1718, 1721, 1722, 1727, 1734, 1735, 1748, 1749, 1750, 1753, 1757, 1760, 1762,
          1763, 1770, 1774, 1776, 1783, 1788, 1802, 1805, 1809, 1812, 1813, 1818, 1825,
          1826, 1827, 1839, 1840, 1841, 1844, 1848, 1851, 1853, 1854, 1861, 1865, 1867,
          1874, 1879, 1883, 1893, 1896, 1900, 1903, 1904, 1909, 1916, 1917, 1930] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped5278Genus1CoveredFrom448 :
    candidate27KernelGrouped5278Genus1CoversResidues
        [1931, 1932, 1935, 1942, 1944, 1945, 1952, 1956, 1958, 1965, 1970, 1974, 1984,
          1987, 1991, 1994, 2000, 2007, 2008, 2009, 2021, 2022, 2026, 2030, 2033, 2035,
          2036, 2043, 2047, 2049, 2056, 2061, 2075, 2078, 2082, 2085, 2086, 2091, 2098,
          2099, 2100, 2112, 2113, 2114, 2117, 2124, 2126, 2127, 2134, 2138, 2140, 2147,
          2152, 2156, 2163, 2166, 2169, 2173, 2176, 2177, 2182, 2189, 2190, 2203] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped5278Genus1CoveredFrom512 :
    candidate27KernelGrouped5278Genus1CoversResidues
        [2204, 2208, 2212, 2215, 2217, 2218, 2225, 2229, 2231, 2238, 2243, 2247, 2254,
          2257, 2260, 2264, 2267, 2273, 2280, 2281, 2294, 2295, 2299, 2303, 2306, 2308,
          2309, 2316, 2320, 2322, 2329, 2334, 2338, 2348, 2351, 2355, 2358, 2359, 2364,
          2371, 2372, 2385, 2386, 2390, 2397, 2399, 2400, 2407, 2411, 2413, 2420, 2425,
          2436, 2439, 2442, 2446, 2449, 2450, 2455, 2462, 2463, 2476, 2477, 2481] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped5278Genus1CoveredFrom576 :
    candidate27KernelGrouped5278Genus1CoversResidues
        [2488, 2490, 2491, 2498, 2502, 2504, 2511, 2516, 2520, 2530, 2533, 2537, 2540,
          2541, 2546, 2553, 2554, 2555, 2567, 2568, 2569, 2572, 2579, 2581, 2582, 2589,
          2593, 2595, 2602, 2607, 2618, 2621, 2624, 2628, 2631, 2637] =
      true :=
  by decide +kernel
/-- Admissible residues for the genus-one coset certificate. -/
def candidate27KernelGrouped5278Genus1AcceptedResidues : List ℕ :=
  (
    (
      (
        [5, 6, 19, 20, 21, 24, 31, 33, 34, 41, 45, 47, 54, 59, 70, 73, 76, 80, 83, 84, 89, 96,
          97, 98, 110, 111, 115, 119, 122, 124, 125, 132, 136, 138, 145, 150, 164, 167, 171,
          174, 180, 187, 188, 189, 201, 202, 203, 206, 213, 215, 216, 223, 227, 229, 236, 241,
          255, 258, 262, 265, 271, 278, 279, 280] ++
        [292, 293, 297, 301, 304, 306, 307, 314, 318, 320, 327, 332, 336, 346, 349, 353, 356,
          362, 369, 370, 383, 384, 385, 388, 392, 395, 397, 398, 405, 409, 411, 418, 423, 427,
          437, 440, 444, 447, 453, 460, 461, 462, 474, 475, 476, 479, 483, 486, 488, 489, 496,
          500, 502, 509, 514, 525, 528, 531, 535, 538, 539, 544, 551, 552]
      ) ++
      (
        [553, 565, 566, 570, 577, 579, 580, 587, 591, 593, 600, 605, 609, 619, 622, 626, 629,
          630, 635, 642, 643, 656, 657, 661, 665, 668, 670, 671, 678, 682, 684, 691, 696, 707,
          710, 713, 717, 720, 726, 733, 734, 735, 747, 748, 752, 756, 759, 761, 762, 769, 773,
          775, 782, 787, 791, 798, 801, 804, 808, 811, 812, 817, 824, 825] ++
        (
          [826, 838, 839, 843, 850, 852, 853, 860, 864, 866, 873, 878, 882, 889, 892, 895, 899,
            902, 908, 915, 916, 917, 929, 930, 931, 934, 938, 941, 943, 944, 951, 955, 957,
            964, 969, 983, 986, 990, 993, 994, 999, 1006, 1007, 1020, 1021, 1025, 1029, 1032,
            1034, 1035, 1042, 1046, 1048, 1055, 1060, 1071, 1074, 1077, 1081, 1084, 1085, 1090,
            1097, 1098] ++
          [1099, 1111, 1112, 1113, 1116, 1120, 1123, 1125, 1126, 1133, 1137, 1139, 1146, 1151,
            1162, 1165, 1168, 1172, 1175, 1181, 1188, 1189, 1202, 1203, 1204, 1207, 1214, 1216,
            1217, 1224, 1228, 1230, 1237, 1242, 1256, 1259, 1263, 1266, 1272, 1279, 1280, 1293,
            1294, 1295, 1298, 1302, 1305, 1307, 1308, 1315, 1319, 1321, 1328, 1333, 1337, 1344,
            1347, 1350, 1354, 1357, 1363, 1370, 1371, 1384]
        )
      )
    ) ++
    (
      (
        [1385, 1389, 1396, 1398, 1399, 1406, 1410, 1412, 1419, 1424, 1435, 1438, 1441, 1445,
          1448, 1454, 1461, 1462, 1475, 1476, 1477, 1480, 1487, 1489, 1490, 1497, 1501, 1503,
          1510, 1515, 1519, 1526, 1529, 1532, 1536, 1539, 1540, 1545, 1552, 1553, 1554, 1566,
          1567, 1568, 1571, 1578, 1580, 1581, 1588, 1592, 1594, 1601, 1606, 1610, 1620, 1623,
          1627, 1630, 1636, 1643, 1644, 1645, 1657, 1658] ++
        [1662, 1669, 1671, 1672, 1679, 1683, 1685, 1692, 1697, 1701, 1708, 1711, 1714, 1718,
          1721, 1722, 1727, 1734, 1735, 1748, 1749, 1750, 1753, 1757, 1760, 1762, 1763, 1770,
          1774, 1776, 1783, 1788, 1802, 1805, 1809, 1812, 1813, 1818, 1825, 1826, 1827, 1839,
          1840, 1841, 1844, 1848, 1851, 1853, 1854, 1861, 1865, 1867, 1874, 1879, 1883, 1893,
          1896, 1900, 1903, 1904, 1909, 1916, 1917, 1930]
      ) ++
      (
        [1931, 1932, 1935, 1942, 1944, 1945, 1952, 1956, 1958, 1965, 1970, 1974, 1984, 1987,
          1991, 1994, 2000, 2007, 2008, 2009, 2021, 2022, 2026, 2030, 2033, 2035, 2036, 2043,
          2047, 2049, 2056, 2061, 2075, 2078, 2082, 2085, 2086, 2091, 2098, 2099, 2100, 2112,
          2113, 2114, 2117, 2124, 2126, 2127, 2134, 2138, 2140, 2147, 2152, 2156, 2163, 2166,
          2169, 2173, 2176, 2177, 2182, 2189, 2190, 2203] ++
        (
          [2204, 2208, 2212, 2215, 2217, 2218, 2225, 2229, 2231, 2238, 2243, 2247, 2254, 2257,
            2260, 2264, 2267, 2273, 2280, 2281, 2294, 2295, 2299, 2303, 2306, 2308, 2309, 2316,
            2320, 2322, 2329, 2334, 2338, 2348, 2351, 2355, 2358, 2359, 2364, 2371, 2372, 2385,
            2386, 2390, 2397, 2399, 2400, 2407, 2411, 2413, 2420, 2425, 2436, 2439, 2442, 2446,
            2449, 2450, 2455, 2462, 2463, 2476, 2477, 2481] ++
          [2488, 2490, 2491, 2498, 2502, 2504, 2511, 2516, 2520, 2530, 2533, 2537, 2540, 2541,
            2546, 2553, 2554, 2555, 2567, 2568, 2569, 2572, 2579, 2581, 2582, 2589, 2593, 2595,
            2602, 2607, 2618, 2621, 2624, 2628, 2631, 2637]
        )
      )
    )
  )

private theorem candidate27KernelGrouped5278Genus1KeyCoverage :
    groupedCosetSignatureCoverage
        candidate27KernelGrouped5278Genus1AcceptedResidues
        2639 2 candidate27KernelGrouped5278Genus1Keys
        (fun r ↦
          (candidate27KernelGrouped5278Genus1Factor13ClassesIndex (r % 13),
            candidate27KernelGrouped5278Genus1Factor14ClassesIndex (r % 14),
            candidate27KernelGrouped5278Genus1Factor29ClassesIndex (r % 29))) =
      true :=
  (candidate27KernelGrouped5278Genus1AppendCovered
    (candidate27KernelGrouped5278Genus1AppendCovered
      (candidate27KernelGrouped5278Genus1AppendCovered
        candidate27KernelGrouped5278Genus1CoveredFrom0
        candidate27KernelGrouped5278Genus1CoveredFrom64)
      (candidate27KernelGrouped5278Genus1AppendCovered
        candidate27KernelGrouped5278Genus1CoveredFrom128
        (candidate27KernelGrouped5278Genus1AppendCovered
          candidate27KernelGrouped5278Genus1CoveredFrom192
          candidate27KernelGrouped5278Genus1CoveredFrom256)))
    (candidate27KernelGrouped5278Genus1AppendCovered
      (candidate27KernelGrouped5278Genus1AppendCovered
        candidate27KernelGrouped5278Genus1CoveredFrom320
        candidate27KernelGrouped5278Genus1CoveredFrom384)
      (candidate27KernelGrouped5278Genus1AppendCovered
        candidate27KernelGrouped5278Genus1CoveredFrom448
        (candidate27KernelGrouped5278Genus1AppendCovered
          candidate27KernelGrouped5278Genus1CoveredFrom512
          candidate27KernelGrouped5278Genus1CoveredFrom576))))
theorem candidate27KernelGrouped5278Genus1Joint :
    ∀ r : Fin 5278,
      groupedCosetJointCheck 119 13 14 29 2639
          candidate27KernelGrouped5278Genus1AcceptedResidues
          candidate27KernelGrouped5278Genus1Factor13Classes
          candidate27KernelGrouped5278Genus1Factor14Classes
          candidate27KernelGrouped5278Genus1Factor29Classes r.val =
        true :=
  groupedCosetJointCheck_of_signatures (count := 119) (q₀ := 13) (q₁ := 14) (q₂ := 29)
    (period := 2639) (copies := 2) (by decide) (by decide)
    candidate27KernelGrouped5278Genus1AcceptedResidues
    candidate27KernelGrouped5278Genus1Factor13ClassesIndex
    candidate27KernelGrouped5278Genus1Factor14ClassesIndex
    candidate27KernelGrouped5278Genus1Factor29ClassesIndex
    candidate27KernelGrouped5278Genus1Factor13ClassesGroup
    candidate27KernelGrouped5278Genus1Factor14ClassesGroup
    candidate27KernelGrouped5278Genus1Factor29ClassesGroup
    candidate27KernelGrouped5278Genus1Keys candidate27KernelGrouped5278Genus1AllKeys
    candidate27KernelGrouped5278Genus1KeyCoverage

end Freely290
