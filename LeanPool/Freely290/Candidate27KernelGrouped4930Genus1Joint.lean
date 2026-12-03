/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

module

public import LeanPool.Freely290.Candidate27KernelGrouped4930Genus1Classes
public import LeanPool.Freely290.Candidate27KernelGrouped4930Genus1Signature0
public import LeanPool.Freely290.Candidate27KernelGrouped4930Genus1Signature1
public import LeanPool.Freely290.Candidate27KernelGrouped4930Genus1Signature3
public import LeanPool.Freely290.Candidate27KernelGrouped4930Genus1Signature4
public import LeanPool.Freely290.Candidate27KernelGrouped4930Genus1Signature5
public import LeanPool.Freely290.GroupedCosetCommonMask

/-! # Candidate 27 kernel grouped 4930 genus 1 joint

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped4930Genus1JointSmallKey2 :
    groupedCosetKeyValid 205 candidate27KernelGrouped4930Genus1Factor10ClassesGroup
        candidate27KernelGrouped4930Genus1Factor17ClassesGroup
        candidate27KernelGrouped4930Genus1Factor29ClassesGroup (2, 0, 0) =
      true :=
  by
  apply
      groupedJointSet_of_common_mask
        0xf8001060002001980000004004001fe000070000000003ff <;>
    decide +kernel

private def candidate27KernelGrouped4930Genus1Keys : List GroupedCosetKey :=
  [(0, 0, 2), (0, 2, 2), (2, 0, 0), (2, 0, 2), (2, 2, 0), (2, 2, 2)]
private theorem candidate27KernelGrouped4930Genus1AllKeys :
    ∀ key ∈ candidate27KernelGrouped4930Genus1Keys,
      groupedCosetKeyValid 205 candidate27KernelGrouped4930Genus1Factor10ClassesGroup
          candidate27KernelGrouped4930Genus1Factor17ClassesGroup
          candidate27KernelGrouped4930Genus1Factor29ClassesGroup key =
        true :=
  by
  intro key hk
  simp only [candidate27KernelGrouped4930Genus1Keys, List.mem_cons, List.not_mem_nil,
    or_false] at hk
  rcases hk with h | h | h | h | h | h
  · subst key; exact candidate27KernelGrouped4930Genus1Key0
  · subst key; exact candidate27KernelGrouped4930Genus1Key1
  · subst key; exact candidate27KernelGrouped4930Genus1JointSmallKey2
  · subst key; exact candidate27KernelGrouped4930Genus1Key3
  · subst key; exact candidate27KernelGrouped4930Genus1Key4
  · subst key; exact candidate27KernelGrouped4930Genus1Key5
private def candidate27KernelGrouped4930Genus1CoversResidues (xs : List ℕ) : Bool :=
  groupedCosetSignatureCoverage xs 2465 2 candidate27KernelGrouped4930Genus1Keys
    (fun r ↦
      (candidate27KernelGrouped4930Genus1Factor10ClassesIndex (r % 10),
        candidate27KernelGrouped4930Genus1Factor17ClassesIndex (r % 17),
        candidate27KernelGrouped4930Genus1Factor29ClassesIndex (r % 29)))
private theorem candidate27KernelGrouped4930Genus1AppendCovered {xs ys : List ℕ}
    (hx : candidate27KernelGrouped4930Genus1CoversResidues xs = true)
    (hy : candidate27KernelGrouped4930Genus1CoversResidues ys = true) :
    candidate27KernelGrouped4930Genus1CoversResidues (xs ++ ys) = true :=
  by
  unfold candidate27KernelGrouped4930Genus1CoversResidues
    groupedCosetSignatureCoverage at *
  rw [List.all_append, hx, hy, Bool.true_and]
private theorem candidate27KernelGrouped4930Genus1CoveredFrom0 :
    candidate27KernelGrouped4930Genus1CoversResidues
        [3, 10, 12, 17, 27, 37, 40, 48, 58, 68, 73, 75, 85, 90, 95, 97, 102, 105, 108,
          113, 130, 133, 142, 143, 147, 148, 153, 160, 163, 177, 182, 192, 193, 215, 218,
          232, 235, 243, 250, 258, 272, 275, 278, 282, 292, 300, 317, 330, 333, 337, 340,
          345, 350, 360, 362, 363, 367, 377, 380, 385, 388, 398, 403, 408] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4930Genus1CoveredFrom64 :
    candidate27KernelGrouped4930Genus1CoversResidues
        [418, 420, 425, 432, 437, 445, 447, 452, 453, 462, 482, 483, 490, 493, 503, 505,
          507, 510, 520, 522, 530, 532, 533, 537, 568, 572, 578, 583, 588, 590, 592, 595,
          598, 607, 612, 617, 623, 635, 640, 652, 653, 657, 670, 675, 677, 685, 707, 708,
          717, 728, 737, 742, 743, 762, 765, 768, 772, 775, 785, 793, 802, 810, 822,
          823] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4930Genus1CoveredFrom128 :
    candidate27KernelGrouped4930Genus1CoversResidues
        [827, 830, 833, 838, 843, 853, 855, 860, 862, 867, 872, 873, 878, 887, 907, 913,
          918, 925, 928, 930, 938, 940, 942, 945, 947, 955, 957, 972, 975, 983, 997, 998,
          1000, 1003, 1013, 1017, 1023, 1025, 1027, 1030, 1032, 1042, 1047, 1065, 1083,
          1085, 1088, 1100, 1102, 1105, 1110, 1112, 1117, 1128, 1133, 1142, 1145, 1150,
          1162, 1163, 1168, 1170, 1178, 1187] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4930Genus1CoveredFrom192 :
    candidate27KernelGrouped4930Genus1CoversResidues
        [1197, 1200, 1207, 1210, 1218, 1230, 1235, 1247, 1255, 1258, 1265, 1268, 1278,
          1287, 1295, 1297, 1302, 1303, 1315, 1320, 1323, 1332, 1337, 1348, 1353, 1355,
          1360, 1363, 1365, 1377, 1380, 1382, 1400, 1418, 1423, 1433, 1435, 1438, 1440,
          1442, 1448, 1452, 1462, 1465, 1467, 1468, 1482, 1490, 1493, 1508, 1510, 1518,
          1520, 1523, 1525, 1527, 1535, 1537, 1540, 1547, 1552, 1558, 1578, 1587] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4930Genus1CoveredFrom256 :
    candidate27KernelGrouped4930Genus1CoversResidues
        [1592, 1593, 1598, 1603, 1605, 1610, 1612, 1622, 1627, 1632, 1635, 1638, 1642,
          1643, 1655, 1663, 1672, 1680, 1690, 1693, 1697, 1700, 1703, 1722, 1723, 1728,
          1737, 1748, 1757, 1758, 1780, 1788, 1790, 1795, 1808, 1812, 1813, 1825, 1830,
          1842, 1848, 1853, 1858, 1867, 1870, 1873, 1875, 1877, 1882, 1887, 1893, 1897,
          1928, 1932, 1933, 1935, 1943, 1945, 1955, 1958, 1960, 1962, 1972, 1975] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4930Genus1CoveredFrom320 :
    candidate27KernelGrouped4930Genus1CoversResidues
        [1982, 1983, 2003, 2012, 2013, 2018, 2020, 2028, 2033, 2040, 2045, 2047, 2057,
          2062, 2067, 2077, 2080, 2085, 2088, 2098, 2102, 2103, 2105, 2115, 2120, 2125,
          2128, 2132, 2135, 2148, 2165, 2173, 2183, 2187, 2190, 2193, 2207, 2215, 2222,
          2230, 2233, 2247, 2250, 2272, 2273, 2283, 2288, 2302, 2305, 2312, 2317, 2318,
          2322, 2323, 2332, 2335, 2352, 2357, 2360, 2363, 2368, 2370, 2375, 2380] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4930Genus1CoveredFrom384 :
    candidate27KernelGrouped4930Genus1CoversResidues
        [2390, 2392, 2397, 2407, 2417, 2425, 2428, 2438, 2448, 2453, 2455, 2462] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4930Genus1KeyCoverage :
    groupedCosetSignatureCoverage
        [3, 10, 12, 17, 27, 37, 40, 48, 58, 68, 73, 75, 85, 90, 95, 97, 102, 105, 108,
          113, 130, 133, 142, 143, 147, 148, 153, 160, 163, 177, 182, 192, 193, 215, 218,
          232, 235, 243, 250, 258, 272, 275, 278, 282, 292, 300, 317, 330, 333, 337, 340,
          345, 350, 360, 362, 363, 367, 377, 380, 385, 388, 398, 403, 408, 418, 420, 425,
          432, 437, 445, 447, 452, 453, 462, 482, 483, 490, 493, 503, 505, 507, 510, 520,
          522, 530, 532, 533, 537, 568, 572, 578, 583, 588, 590, 592, 595, 598, 607, 612,
          617, 623, 635, 640, 652, 653, 657, 670, 675, 677, 685, 707, 708, 717, 728, 737,
          742, 743, 762, 765, 768, 772, 775, 785, 793, 802, 810, 822, 823, 827, 830, 833,
          838, 843, 853, 855, 860, 862, 867, 872, 873, 878, 887, 907, 913, 918, 925, 928,
          930, 938, 940, 942, 945, 947, 955, 957, 972, 975, 983, 997, 998, 1000, 1003,
          1013, 1017, 1023, 1025, 1027, 1030, 1032, 1042, 1047, 1065, 1083, 1085, 1088,
          1100, 1102, 1105, 1110, 1112, 1117, 1128, 1133, 1142, 1145, 1150, 1162, 1163,
          1168, 1170, 1178, 1187, 1197, 1200, 1207, 1210, 1218, 1230, 1235, 1247, 1255,
          1258, 1265, 1268, 1278, 1287, 1295, 1297, 1302, 1303, 1315, 1320, 1323, 1332,
          1337, 1348, 1353, 1355, 1360, 1363, 1365, 1377, 1380, 1382, 1400, 1418, 1423,
          1433, 1435, 1438, 1440, 1442, 1448, 1452, 1462, 1465, 1467, 1468, 1482, 1490,
          1493, 1508, 1510, 1518, 1520, 1523, 1525, 1527, 1535, 1537, 1540, 1547, 1552,
          1558, 1578, 1587, 1592, 1593, 1598, 1603, 1605, 1610, 1612, 1622, 1627, 1632,
          1635, 1638, 1642, 1643, 1655, 1663, 1672, 1680, 1690, 1693, 1697, 1700, 1703,
          1722, 1723, 1728, 1737, 1748, 1757, 1758, 1780, 1788, 1790, 1795, 1808, 1812,
          1813, 1825, 1830, 1842, 1848, 1853, 1858, 1867, 1870, 1873, 1875, 1877, 1882,
          1887, 1893, 1897, 1928, 1932, 1933, 1935, 1943, 1945, 1955, 1958, 1960, 1962,
          1972, 1975, 1982, 1983, 2003, 2012, 2013, 2018, 2020, 2028, 2033, 2040, 2045,
          2047, 2057, 2062, 2067, 2077, 2080, 2085, 2088, 2098, 2102, 2103, 2105, 2115,
          2120, 2125, 2128, 2132, 2135, 2148, 2165, 2173, 2183, 2187, 2190, 2193, 2207,
          2215, 2222, 2230, 2233, 2247, 2250, 2272, 2273, 2283, 2288, 2302, 2305, 2312,
          2317, 2318, 2322, 2323, 2332, 2335, 2352, 2357, 2360, 2363, 2368, 2370, 2375,
          2380, 2390, 2392, 2397, 2407, 2417, 2425, 2428, 2438, 2448, 2453, 2455, 2462]
        2465 2 candidate27KernelGrouped4930Genus1Keys
        (fun r ↦
          (candidate27KernelGrouped4930Genus1Factor10ClassesIndex (r % 10),
            candidate27KernelGrouped4930Genus1Factor17ClassesIndex (r % 17),
            candidate27KernelGrouped4930Genus1Factor29ClassesIndex (r % 29))) =
      true :=
  (candidate27KernelGrouped4930Genus1AppendCovered
    (candidate27KernelGrouped4930Genus1AppendCovered
      candidate27KernelGrouped4930Genus1CoveredFrom0
      (candidate27KernelGrouped4930Genus1AppendCovered
        candidate27KernelGrouped4930Genus1CoveredFrom64
        candidate27KernelGrouped4930Genus1CoveredFrom128))
    (candidate27KernelGrouped4930Genus1AppendCovered
      (candidate27KernelGrouped4930Genus1AppendCovered
        candidate27KernelGrouped4930Genus1CoveredFrom192
        candidate27KernelGrouped4930Genus1CoveredFrom256)
      (candidate27KernelGrouped4930Genus1AppendCovered
        candidate27KernelGrouped4930Genus1CoveredFrom320
        candidate27KernelGrouped4930Genus1CoveredFrom384)))
theorem candidate27KernelGrouped4930Genus1Joint :
    ∀ r : Fin 4930,
      groupedCosetJointCheck 205 10 17 29 2465
          [3, 10, 12, 17, 27, 37, 40, 48, 58, 68, 73, 75, 85, 90, 95, 97, 102, 105, 108,
            113, 130, 133, 142, 143, 147, 148, 153, 160, 163, 177, 182, 192, 193, 215,
            218, 232, 235, 243, 250, 258, 272, 275, 278, 282, 292, 300, 317, 330, 333,
            337, 340, 345, 350, 360, 362, 363, 367, 377, 380, 385, 388, 398, 403, 408,
            418, 420, 425, 432, 437, 445, 447, 452, 453, 462, 482, 483, 490, 493, 503,
            505, 507, 510, 520, 522, 530, 532, 533, 537, 568, 572, 578, 583, 588, 590,
            592, 595, 598, 607, 612, 617, 623, 635, 640, 652, 653, 657, 670, 675, 677,
            685, 707, 708, 717, 728, 737, 742, 743, 762, 765, 768, 772, 775, 785, 793,
            802, 810, 822, 823, 827, 830, 833, 838, 843, 853, 855, 860, 862, 867, 872,
            873, 878, 887, 907, 913, 918, 925, 928, 930, 938, 940, 942, 945, 947, 955,
            957, 972, 975, 983, 997, 998, 1000, 1003, 1013, 1017, 1023, 1025, 1027, 1030,
            1032, 1042, 1047, 1065, 1083, 1085, 1088, 1100, 1102, 1105, 1110, 1112, 1117,
            1128, 1133, 1142, 1145, 1150, 1162, 1163, 1168, 1170, 1178, 1187, 1197, 1200,
            1207, 1210, 1218, 1230, 1235, 1247, 1255, 1258, 1265, 1268, 1278, 1287, 1295,
            1297, 1302, 1303, 1315, 1320, 1323, 1332, 1337, 1348, 1353, 1355, 1360, 1363,
            1365, 1377, 1380, 1382, 1400, 1418, 1423, 1433, 1435, 1438, 1440, 1442, 1448,
            1452, 1462, 1465, 1467, 1468, 1482, 1490, 1493, 1508, 1510, 1518, 1520, 1523,
            1525, 1527, 1535, 1537, 1540, 1547, 1552, 1558, 1578, 1587, 1592, 1593, 1598,
            1603, 1605, 1610, 1612, 1622, 1627, 1632, 1635, 1638, 1642, 1643, 1655, 1663,
            1672, 1680, 1690, 1693, 1697, 1700, 1703, 1722, 1723, 1728, 1737, 1748, 1757,
            1758, 1780, 1788, 1790, 1795, 1808, 1812, 1813, 1825, 1830, 1842, 1848, 1853,
            1858, 1867, 1870, 1873, 1875, 1877, 1882, 1887, 1893, 1897, 1928, 1932, 1933,
            1935, 1943, 1945, 1955, 1958, 1960, 1962, 1972, 1975, 1982, 1983, 2003, 2012,
            2013, 2018, 2020, 2028, 2033, 2040, 2045, 2047, 2057, 2062, 2067, 2077, 2080,
            2085, 2088, 2098, 2102, 2103, 2105, 2115, 2120, 2125, 2128, 2132, 2135, 2148,
            2165, 2173, 2183, 2187, 2190, 2193, 2207, 2215, 2222, 2230, 2233, 2247, 2250,
            2272, 2273, 2283, 2288, 2302, 2305, 2312, 2317, 2318, 2322, 2323, 2332, 2335,
            2352, 2357, 2360, 2363, 2368, 2370, 2375, 2380, 2390, 2392, 2397, 2407, 2417,
            2425, 2428, 2438, 2448, 2453, 2455, 2462]
          candidate27KernelGrouped4930Genus1Factor10Classes
          candidate27KernelGrouped4930Genus1Factor17Classes
          candidate27KernelGrouped4930Genus1Factor29Classes r.val =
        true :=
  groupedCosetJointCheck_of_signatures (count := 205) (q₀ := 10) (q₁ := 17) (q₂ := 29)
    (period := 2465) (copies := 2) (by decide) (by decide)
    [3, 10, 12, 17, 27, 37, 40, 48, 58, 68, 73, 75, 85, 90, 95, 97, 102, 105, 108, 113,
      130, 133, 142, 143, 147, 148, 153, 160, 163, 177, 182, 192, 193, 215, 218, 232, 235,
      243, 250, 258, 272, 275, 278, 282, 292, 300, 317, 330, 333, 337, 340, 345, 350, 360,
      362, 363, 367, 377, 380, 385, 388, 398, 403, 408, 418, 420, 425, 432, 437, 445, 447,
      452, 453, 462, 482, 483, 490, 493, 503, 505, 507, 510, 520, 522, 530, 532, 533, 537,
      568, 572, 578, 583, 588, 590, 592, 595, 598, 607, 612, 617, 623, 635, 640, 652, 653,
      657, 670, 675, 677, 685, 707, 708, 717, 728, 737, 742, 743, 762, 765, 768, 772, 775,
      785, 793, 802, 810, 822, 823, 827, 830, 833, 838, 843, 853, 855, 860, 862, 867, 872,
      873, 878, 887, 907, 913, 918, 925, 928, 930, 938, 940, 942, 945, 947, 955, 957, 972,
      975, 983, 997, 998, 1000, 1003, 1013, 1017, 1023, 1025, 1027, 1030, 1032, 1042,
      1047, 1065, 1083, 1085, 1088, 1100, 1102, 1105, 1110, 1112, 1117, 1128, 1133, 1142,
      1145, 1150, 1162, 1163, 1168, 1170, 1178, 1187, 1197, 1200, 1207, 1210, 1218, 1230,
      1235, 1247, 1255, 1258, 1265, 1268, 1278, 1287, 1295, 1297, 1302, 1303, 1315, 1320,
      1323, 1332, 1337, 1348, 1353, 1355, 1360, 1363, 1365, 1377, 1380, 1382, 1400, 1418,
      1423, 1433, 1435, 1438, 1440, 1442, 1448, 1452, 1462, 1465, 1467, 1468, 1482, 1490,
      1493, 1508, 1510, 1518, 1520, 1523, 1525, 1527, 1535, 1537, 1540, 1547, 1552, 1558,
      1578, 1587, 1592, 1593, 1598, 1603, 1605, 1610, 1612, 1622, 1627, 1632, 1635, 1638,
      1642, 1643, 1655, 1663, 1672, 1680, 1690, 1693, 1697, 1700, 1703, 1722, 1723, 1728,
      1737, 1748, 1757, 1758, 1780, 1788, 1790, 1795, 1808, 1812, 1813, 1825, 1830, 1842,
      1848, 1853, 1858, 1867, 1870, 1873, 1875, 1877, 1882, 1887, 1893, 1897, 1928, 1932,
      1933, 1935, 1943, 1945, 1955, 1958, 1960, 1962, 1972, 1975, 1982, 1983, 2003, 2012,
      2013, 2018, 2020, 2028, 2033, 2040, 2045, 2047, 2057, 2062, 2067, 2077, 2080, 2085,
      2088, 2098, 2102, 2103, 2105, 2115, 2120, 2125, 2128, 2132, 2135, 2148, 2165, 2173,
      2183, 2187, 2190, 2193, 2207, 2215, 2222, 2230, 2233, 2247, 2250, 2272, 2273, 2283,
      2288, 2302, 2305, 2312, 2317, 2318, 2322, 2323, 2332, 2335, 2352, 2357, 2360, 2363,
      2368, 2370, 2375, 2380, 2390, 2392, 2397, 2407, 2417, 2425, 2428, 2438, 2448, 2453,
      2455, 2462]
    candidate27KernelGrouped4930Genus1Factor10ClassesIndex
    candidate27KernelGrouped4930Genus1Factor17ClassesIndex
    candidate27KernelGrouped4930Genus1Factor29ClassesIndex
    candidate27KernelGrouped4930Genus1Factor10ClassesGroup
    candidate27KernelGrouped4930Genus1Factor17ClassesGroup
    candidate27KernelGrouped4930Genus1Factor29ClassesGroup
    candidate27KernelGrouped4930Genus1Keys candidate27KernelGrouped4930Genus1AllKeys
    candidate27KernelGrouped4930Genus1KeyCoverage

end Freely290
