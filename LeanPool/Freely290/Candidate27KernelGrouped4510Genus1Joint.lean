/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

module

public import LeanPool.Freely290.Candidate27KernelGrouped4510Genus1Classes
public import LeanPool.Freely290.Candidate27KernelGrouped4510Genus1Signature1
public import LeanPool.Freely290.Candidate27KernelGrouped4510Genus1Signature3
public import LeanPool.Freely290.Candidate27KernelGrouped4510Genus1Signature4
public import LeanPool.Freely290.Candidate27KernelGrouped4510Genus1Signature5
public import LeanPool.Freely290.Candidate27KernelGrouped4510Genus1Signature6
public import LeanPool.Freely290.GroupedCosetCommonMask

/-! # Candidate 27 kernel grouped 4510 genus 1 joint

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped4510Genus1JointSmallKey0 :
    groupedCosetKeyValid 226 candidate27KernelGrouped4510Genus1Factor10ClassesGroup
        candidate27KernelGrouped4510Genus1Factor11ClassesGroup
        candidate27KernelGrouped4510Genus1Factor41ClassesGroup (0, 2, 0) =
      true :=
  by
  apply
      groupedJointSet_of_common_mask
        0x2003e00000000000000fc000000000000001e00000000007fff <;>
    decide +kernel

theorem candidate27KernelGrouped4510Genus1JointSmallKey2 :
    groupedCosetKeyValid 226 candidate27KernelGrouped4510Genus1Factor10ClassesGroup
        candidate27KernelGrouped4510Genus1Factor11ClassesGroup
        candidate27KernelGrouped4510Genus1Factor41ClassesGroup (2, 0, 0) =
      true :=
  by
  apply
      groupedJointSet_of_common_mask
        0x2003e00000000000000fc000000000000001e00000000007fff <;>
    decide +kernel

private def candidate27KernelGrouped4510Genus1Keys : List GroupedCosetKey :=
  [(0, 2, 0), (0, 2, 1), (2, 0, 0), (2, 0, 1), (2, 1, 1), (2, 2, 0), (2, 2, 1)]
private theorem candidate27KernelGrouped4510Genus1AllKeys :
    ∀ key ∈ candidate27KernelGrouped4510Genus1Keys,
      groupedCosetKeyValid 226 candidate27KernelGrouped4510Genus1Factor10ClassesGroup
          candidate27KernelGrouped4510Genus1Factor11ClassesGroup
          candidate27KernelGrouped4510Genus1Factor41ClassesGroup key =
        true :=
  by
  intro key hk
  simp only [candidate27KernelGrouped4510Genus1Keys, List.mem_cons, List.not_mem_nil,
    or_false] at hk
  rcases hk with h | h | h | h | h | h | h
  · subst key; exact candidate27KernelGrouped4510Genus1JointSmallKey0
  · subst key; exact candidate27KernelGrouped4510Genus1Key1
  · subst key; exact candidate27KernelGrouped4510Genus1JointSmallKey2
  · subst key; exact candidate27KernelGrouped4510Genus1Key3
  · subst key; exact candidate27KernelGrouped4510Genus1Key4
  · subst key; exact candidate27KernelGrouped4510Genus1Key5
  · subst key; exact candidate27KernelGrouped4510Genus1Key6
private def candidate27KernelGrouped4510Genus1CoversResidues (xs : List ℕ) : Bool :=
  groupedCosetSignatureCoverage xs 2255 2 candidate27KernelGrouped4510Genus1Keys
    (fun r ↦
      (candidate27KernelGrouped4510Genus1Factor10ClassesIndex (r % 10),
        candidate27KernelGrouped4510Genus1Factor11ClassesIndex (r % 11),
        candidate27KernelGrouped4510Genus1Factor41ClassesIndex (r % 41)))
private theorem candidate27KernelGrouped4510Genus1AppendCovered {xs ys : List ℕ}
    (hx : candidate27KernelGrouped4510Genus1CoversResidues xs = true)
    (hy : candidate27KernelGrouped4510Genus1CoversResidues ys = true) :
    candidate27KernelGrouped4510Genus1CoversResidues (xs ++ ys) = true :=
  by
  unfold candidate27KernelGrouped4510Genus1CoversResidues
    groupedCosetSignatureCoverage at *
  rw [List.all_append, hx, hy, Bool.true_and]
private theorem candidate27KernelGrouped4510Genus1CoveredFrom0 :
    candidate27KernelGrouped4510Genus1CoversResidues
        [2, 8, 10, 18, 23, 32, 33, 37, 40, 42, 43, 50, 57, 62, 72, 73, 77, 78, 83, 87, 90,
          92, 98, 102, 103, 105, 107, 113, 118, 122, 123, 127, 128, 132, 133, 143, 148,
          160, 162, 163, 168, 172, 173, 182, 187, 195, 197, 200, 203, 205, 207, 213, 215,
          223, 228, 230, 237, 238, 242, 247, 248, 250, 255, 262] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1CoveredFrom64 :
    candidate27KernelGrouped4510Genus1CoversResidues
        [267, 277, 278, 282, 283, 285, 288, 292, 297, 303, 305, 307, 308, 310, 312, 318,
          323, 327, 332, 333, 337, 338, 348, 353, 360, 365, 367, 368, 370, 373, 377, 378,
          387, 392, 402, 408, 412, 415, 418, 420, 428, 433, 435, 442, 443, 447, 450, 452,
          453, 467, 472, 482, 483, 487, 488, 490, 492, 493, 497, 502, 508, 512, 513,
          517] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1CoveredFrom128 :
    candidate27KernelGrouped4510Genus1CoversResidues
        [523, 525, 528, 532, 535, 537, 538, 542, 543, 553, 558, 572, 573, 578, 582, 583,
          590, 592, 597, 607, 613, 615, 617, 623, 633, 635, 638, 640, 647, 648, 652, 655,
          657, 658, 672, 677, 687, 688, 692, 693, 695, 698, 702, 707, 713, 717, 718, 722,
          728, 733, 737, 742, 743, 747, 748, 758, 763, 777, 778, 780, 783, 787, 788,
          797] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1CoveredFrom192 :
    candidate27KernelGrouped4510Genus1CoversResidues
        [800, 802, 810, 812, 818, 820, 822, 828, 838, 843, 852, 853, 857, 860, 862, 863,
          865, 877, 882, 892, 893, 897, 898, 902, 903, 907, 910, 912, 918, 920, 922, 923,
          927, 933, 938, 942, 943, 945, 947, 948, 952, 953, 963, 968, 975, 982, 983, 985,
          988, 992, 993, 1000, 1002, 1007, 1017, 1020, 1023, 1025, 1027, 1030, 1033, 1043,
          1048, 1057] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1CoveredFrom256 :
    candidate27KernelGrouped4510Genus1CoversResidues
        [1058, 1062, 1067, 1068, 1075, 1082, 1087, 1097, 1098, 1102, 1103, 1107, 1108,
          1112, 1117, 1123, 1127, 1128, 1130, 1132, 1138, 1140, 1143, 1147, 1150, 1152,
          1153, 1157, 1158, 1168, 1173, 1185, 1187, 1188, 1190, 1193, 1197, 1198, 1205,
          1207, 1212, 1220, 1222, 1228, 1232, 1238, 1240, 1248, 1250, 1253, 1262, 1263,
          1267, 1272, 1273, 1275, 1287, 1292, 1302, 1303, 1307, 1308, 1313, 1317] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1CoveredFrom320 :
    candidate27KernelGrouped4510Genus1CoversResidues
        [1322, 1328, 1330, 1332, 1333, 1337, 1343, 1348, 1352, 1353, 1355, 1357, 1358,
          1362, 1363, 1373, 1378, 1385, 1392, 1393, 1398, 1402, 1403, 1410, 1412, 1415,
          1417, 1425, 1427, 1433, 1437, 1440, 1443, 1453, 1458, 1460, 1467, 1468, 1472,
          1477, 1478, 1480, 1492, 1497, 1507, 1508, 1512, 1513, 1515, 1517, 1518, 1522,
          1525, 1527, 1533, 1535, 1537, 1538, 1542, 1548, 1550, 1553, 1557, 1558] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1CoveredFrom384 :
    candidate27KernelGrouped4510Genus1CoversResidues
        [1562, 1563, 1567, 1568, 1578, 1583, 1590, 1597, 1598, 1603, 1607, 1608, 1617,
          1622, 1630, 1632, 1635, 1638, 1642, 1645, 1648, 1658, 1660, 1663, 1672, 1673,
          1677, 1680, 1682, 1683, 1685, 1690, 1697, 1702, 1712, 1713, 1717, 1718, 1722,
          1723, 1727, 1732, 1738, 1740, 1742, 1743, 1745, 1747, 1753, 1755, 1758, 1762,
          1767, 1768, 1772, 1773, 1783, 1788, 1795, 1800, 1802, 1803, 1808, 1812] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1CoveredFrom448 :
    candidate27KernelGrouped4510Genus1CoversResidues
        [1813, 1822, 1825, 1827, 1837, 1843, 1845, 1847, 1850, 1853, 1855, 1863, 1865,
          1868, 1877, 1878, 1882, 1887, 1888, 1902, 1907, 1917, 1918, 1922, 1923, 1927,
          1928, 1932, 1935, 1937, 1943, 1947, 1948, 1952, 1958, 1960, 1963, 1967, 1968,
          1972, 1973, 1977, 1978, 1988, 1993, 2007, 2008, 2010, 2013, 2017, 2018, 2027,
          2030, 2032, 2042, 2045, 2048, 2052, 2058, 2068, 2070, 2073, 2075, 2082] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1CoveredFrom512 :
    candidate27KernelGrouped4510Genus1CoversResidues
        [2083, 2087, 2092, 2093, 2100, 2107, 2112, 2122, 2123, 2127, 2128, 2130, 2133,
          2137, 2140, 2142, 2148, 2152, 2153, 2155, 2157, 2163, 2168, 2172, 2173, 2175,
          2177, 2178, 2182, 2183, 2193, 2198, 2210, 2212, 2213, 2218, 2222, 2223, 2230,
          2232, 2235, 2237, 2247, 2250, 2253] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1KeyCoverage :
    groupedCosetSignatureCoverage
        [2, 8, 10, 18, 23, 32, 33, 37, 40, 42, 43, 50, 57, 62, 72, 73, 77, 78, 83, 87, 90,
          92, 98, 102, 103, 105, 107, 113, 118, 122, 123, 127, 128, 132, 133, 143, 148,
          160, 162, 163, 168, 172, 173, 182, 187, 195, 197, 200, 203, 205, 207, 213, 215,
          223, 228, 230, 237, 238, 242, 247, 248, 250, 255, 262, 267, 277, 278, 282, 283,
          285, 288, 292, 297, 303, 305, 307, 308, 310, 312, 318, 323, 327, 332, 333, 337,
          338, 348, 353, 360, 365, 367, 368, 370, 373, 377, 378, 387, 392, 402, 408, 412,
          415, 418, 420, 428, 433, 435, 442, 443, 447, 450, 452, 453, 467, 472, 482, 483,
          487, 488, 490, 492, 493, 497, 502, 508, 512, 513, 517, 523, 525, 528, 532, 535,
          537, 538, 542, 543, 553, 558, 572, 573, 578, 582, 583, 590, 592, 597, 607, 613,
          615, 617, 623, 633, 635, 638, 640, 647, 648, 652, 655, 657, 658, 672, 677, 687,
          688, 692, 693, 695, 698, 702, 707, 713, 717, 718, 722, 728, 733, 737, 742, 743,
          747, 748, 758, 763, 777, 778, 780, 783, 787, 788, 797, 800, 802, 810, 812, 818,
          820, 822, 828, 838, 843, 852, 853, 857, 860, 862, 863, 865, 877, 882, 892, 893,
          897, 898, 902, 903, 907, 910, 912, 918, 920, 922, 923, 927, 933, 938, 942, 943,
          945, 947, 948, 952, 953, 963, 968, 975, 982, 983, 985, 988, 992, 993, 1000,
          1002, 1007, 1017, 1020, 1023, 1025, 1027, 1030, 1033, 1043, 1048, 1057, 1058,
          1062, 1067, 1068, 1075, 1082, 1087, 1097, 1098, 1102, 1103, 1107, 1108, 1112,
          1117, 1123, 1127, 1128, 1130, 1132, 1138, 1140, 1143, 1147, 1150, 1152, 1153,
          1157, 1158, 1168, 1173, 1185, 1187, 1188, 1190, 1193, 1197, 1198, 1205, 1207,
          1212, 1220, 1222, 1228, 1232, 1238, 1240, 1248, 1250, 1253, 1262, 1263, 1267,
          1272, 1273, 1275, 1287, 1292, 1302, 1303, 1307, 1308, 1313, 1317, 1322, 1328,
          1330, 1332, 1333, 1337, 1343, 1348, 1352, 1353, 1355, 1357, 1358, 1362, 1363,
          1373, 1378, 1385, 1392, 1393, 1398, 1402, 1403, 1410, 1412, 1415, 1417, 1425,
          1427, 1433, 1437, 1440, 1443, 1453, 1458, 1460, 1467, 1468, 1472, 1477, 1478,
          1480, 1492, 1497, 1507, 1508, 1512, 1513, 1515, 1517, 1518, 1522, 1525, 1527,
          1533, 1535, 1537, 1538, 1542, 1548, 1550, 1553, 1557, 1558, 1562, 1563, 1567,
          1568, 1578, 1583, 1590, 1597, 1598, 1603, 1607, 1608, 1617, 1622, 1630, 1632,
          1635, 1638, 1642, 1645, 1648, 1658, 1660, 1663, 1672, 1673, 1677, 1680, 1682,
          1683, 1685, 1690, 1697, 1702, 1712, 1713, 1717, 1718, 1722, 1723, 1727, 1732,
          1738, 1740, 1742, 1743, 1745, 1747, 1753, 1755, 1758, 1762, 1767, 1768, 1772,
          1773, 1783, 1788, 1795, 1800, 1802, 1803, 1808, 1812, 1813, 1822, 1825, 1827,
          1837, 1843, 1845, 1847, 1850, 1853, 1855, 1863, 1865, 1868, 1877, 1878, 1882,
          1887, 1888, 1902, 1907, 1917, 1918, 1922, 1923, 1927, 1928, 1932, 1935, 1937,
          1943, 1947, 1948, 1952, 1958, 1960, 1963, 1967, 1968, 1972, 1973, 1977, 1978,
          1988, 1993, 2007, 2008, 2010, 2013, 2017, 2018, 2027, 2030, 2032, 2042, 2045,
          2048, 2052, 2058, 2068, 2070, 2073, 2075, 2082, 2083, 2087, 2092, 2093, 2100,
          2107, 2112, 2122, 2123, 2127, 2128, 2130, 2133, 2137, 2140, 2142, 2148, 2152,
          2153, 2155, 2157, 2163, 2168, 2172, 2173, 2175, 2177, 2178, 2182, 2183, 2193,
          2198, 2210, 2212, 2213, 2218, 2222, 2223, 2230, 2232, 2235, 2237, 2247, 2250,
          2253]
        2255 2 candidate27KernelGrouped4510Genus1Keys
        (fun r ↦
          (candidate27KernelGrouped4510Genus1Factor10ClassesIndex (r % 10),
            candidate27KernelGrouped4510Genus1Factor11ClassesIndex (r % 11),
            candidate27KernelGrouped4510Genus1Factor41ClassesIndex (r % 41))) =
      true :=
  (candidate27KernelGrouped4510Genus1AppendCovered
    (candidate27KernelGrouped4510Genus1AppendCovered
      (candidate27KernelGrouped4510Genus1AppendCovered
        candidate27KernelGrouped4510Genus1CoveredFrom0
        candidate27KernelGrouped4510Genus1CoveredFrom64)
      (candidate27KernelGrouped4510Genus1AppendCovered
        candidate27KernelGrouped4510Genus1CoveredFrom128
        candidate27KernelGrouped4510Genus1CoveredFrom192))
    (candidate27KernelGrouped4510Genus1AppendCovered
      (candidate27KernelGrouped4510Genus1AppendCovered
        candidate27KernelGrouped4510Genus1CoveredFrom256
        candidate27KernelGrouped4510Genus1CoveredFrom320)
      (candidate27KernelGrouped4510Genus1AppendCovered
        candidate27KernelGrouped4510Genus1CoveredFrom384
        (candidate27KernelGrouped4510Genus1AppendCovered
          candidate27KernelGrouped4510Genus1CoveredFrom448
          candidate27KernelGrouped4510Genus1CoveredFrom512))))
theorem candidate27KernelGrouped4510Genus1Joint :
    ∀ r : Fin 4510,
      groupedCosetJointCheck 226 10 11 41 2255
          [2, 8, 10, 18, 23, 32, 33, 37, 40, 42, 43, 50, 57, 62, 72, 73, 77, 78, 83, 87,
            90, 92, 98, 102, 103, 105, 107, 113, 118, 122, 123, 127, 128, 132, 133, 143,
            148, 160, 162, 163, 168, 172, 173, 182, 187, 195, 197, 200, 203, 205, 207,
            213, 215, 223, 228, 230, 237, 238, 242, 247, 248, 250, 255, 262, 267, 277,
            278, 282, 283, 285, 288, 292, 297, 303, 305, 307, 308, 310, 312, 318, 323,
            327, 332, 333, 337, 338, 348, 353, 360, 365, 367, 368, 370, 373, 377, 378,
            387, 392, 402, 408, 412, 415, 418, 420, 428, 433, 435, 442, 443, 447, 450,
            452, 453, 467, 472, 482, 483, 487, 488, 490, 492, 493, 497, 502, 508, 512,
            513, 517, 523, 525, 528, 532, 535, 537, 538, 542, 543, 553, 558, 572, 573,
            578, 582, 583, 590, 592, 597, 607, 613, 615, 617, 623, 633, 635, 638, 640,
            647, 648, 652, 655, 657, 658, 672, 677, 687, 688, 692, 693, 695, 698, 702,
            707, 713, 717, 718, 722, 728, 733, 737, 742, 743, 747, 748, 758, 763, 777,
            778, 780, 783, 787, 788, 797, 800, 802, 810, 812, 818, 820, 822, 828, 838,
            843, 852, 853, 857, 860, 862, 863, 865, 877, 882, 892, 893, 897, 898, 902,
            903, 907, 910, 912, 918, 920, 922, 923, 927, 933, 938, 942, 943, 945, 947,
            948, 952, 953, 963, 968, 975, 982, 983, 985, 988, 992, 993, 1000, 1002, 1007,
            1017, 1020, 1023, 1025, 1027, 1030, 1033, 1043, 1048, 1057, 1058, 1062, 1067,
            1068, 1075, 1082, 1087, 1097, 1098, 1102, 1103, 1107, 1108, 1112, 1117, 1123,
            1127, 1128, 1130, 1132, 1138, 1140, 1143, 1147, 1150, 1152, 1153, 1157, 1158,
            1168, 1173, 1185, 1187, 1188, 1190, 1193, 1197, 1198, 1205, 1207, 1212, 1220,
            1222, 1228, 1232, 1238, 1240, 1248, 1250, 1253, 1262, 1263, 1267, 1272, 1273,
            1275, 1287, 1292, 1302, 1303, 1307, 1308, 1313, 1317, 1322, 1328, 1330, 1332,
            1333, 1337, 1343, 1348, 1352, 1353, 1355, 1357, 1358, 1362, 1363, 1373, 1378,
            1385, 1392, 1393, 1398, 1402, 1403, 1410, 1412, 1415, 1417, 1425, 1427, 1433,
            1437, 1440, 1443, 1453, 1458, 1460, 1467, 1468, 1472, 1477, 1478, 1480, 1492,
            1497, 1507, 1508, 1512, 1513, 1515, 1517, 1518, 1522, 1525, 1527, 1533, 1535,
            1537, 1538, 1542, 1548, 1550, 1553, 1557, 1558, 1562, 1563, 1567, 1568, 1578,
            1583, 1590, 1597, 1598, 1603, 1607, 1608, 1617, 1622, 1630, 1632, 1635, 1638,
            1642, 1645, 1648, 1658, 1660, 1663, 1672, 1673, 1677, 1680, 1682, 1683, 1685,
            1690, 1697, 1702, 1712, 1713, 1717, 1718, 1722, 1723, 1727, 1732, 1738, 1740,
            1742, 1743, 1745, 1747, 1753, 1755, 1758, 1762, 1767, 1768, 1772, 1773, 1783,
            1788, 1795, 1800, 1802, 1803, 1808, 1812, 1813, 1822, 1825, 1827, 1837, 1843,
            1845, 1847, 1850, 1853, 1855, 1863, 1865, 1868, 1877, 1878, 1882, 1887, 1888,
            1902, 1907, 1917, 1918, 1922, 1923, 1927, 1928, 1932, 1935, 1937, 1943, 1947,
            1948, 1952, 1958, 1960, 1963, 1967, 1968, 1972, 1973, 1977, 1978, 1988, 1993,
            2007, 2008, 2010, 2013, 2017, 2018, 2027, 2030, 2032, 2042, 2045, 2048, 2052,
            2058, 2068, 2070, 2073, 2075, 2082, 2083, 2087, 2092, 2093, 2100, 2107, 2112,
            2122, 2123, 2127, 2128, 2130, 2133, 2137, 2140, 2142, 2148, 2152, 2153, 2155,
            2157, 2163, 2168, 2172, 2173, 2175, 2177, 2178, 2182, 2183, 2193, 2198, 2210,
            2212, 2213, 2218, 2222, 2223, 2230, 2232, 2235, 2237, 2247, 2250, 2253]
          candidate27KernelGrouped4510Genus1Factor10Classes
          candidate27KernelGrouped4510Genus1Factor11Classes
          candidate27KernelGrouped4510Genus1Factor41Classes r.val =
        true :=
  groupedCosetJointCheck_of_signatures (count := 226) (q₀ := 10) (q₁ := 11) (q₂ := 41)
    (period := 2255) (copies := 2) (by decide) (by decide)
    [2, 8, 10, 18, 23, 32, 33, 37, 40, 42, 43, 50, 57, 62, 72, 73, 77, 78, 83, 87, 90, 92,
      98, 102, 103, 105, 107, 113, 118, 122, 123, 127, 128, 132, 133, 143, 148, 160, 162,
      163, 168, 172, 173, 182, 187, 195, 197, 200, 203, 205, 207, 213, 215, 223, 228, 230,
      237, 238, 242, 247, 248, 250, 255, 262, 267, 277, 278, 282, 283, 285, 288, 292, 297,
      303, 305, 307, 308, 310, 312, 318, 323, 327, 332, 333, 337, 338, 348, 353, 360, 365,
      367, 368, 370, 373, 377, 378, 387, 392, 402, 408, 412, 415, 418, 420, 428, 433, 435,
      442, 443, 447, 450, 452, 453, 467, 472, 482, 483, 487, 488, 490, 492, 493, 497, 502,
      508, 512, 513, 517, 523, 525, 528, 532, 535, 537, 538, 542, 543, 553, 558, 572, 573,
      578, 582, 583, 590, 592, 597, 607, 613, 615, 617, 623, 633, 635, 638, 640, 647, 648,
      652, 655, 657, 658, 672, 677, 687, 688, 692, 693, 695, 698, 702, 707, 713, 717, 718,
      722, 728, 733, 737, 742, 743, 747, 748, 758, 763, 777, 778, 780, 783, 787, 788, 797,
      800, 802, 810, 812, 818, 820, 822, 828, 838, 843, 852, 853, 857, 860, 862, 863, 865,
      877, 882, 892, 893, 897, 898, 902, 903, 907, 910, 912, 918, 920, 922, 923, 927, 933,
      938, 942, 943, 945, 947, 948, 952, 953, 963, 968, 975, 982, 983, 985, 988, 992, 993,
      1000, 1002, 1007, 1017, 1020, 1023, 1025, 1027, 1030, 1033, 1043, 1048, 1057, 1058,
      1062, 1067, 1068, 1075, 1082, 1087, 1097, 1098, 1102, 1103, 1107, 1108, 1112, 1117,
      1123, 1127, 1128, 1130, 1132, 1138, 1140, 1143, 1147, 1150, 1152, 1153, 1157, 1158,
      1168, 1173, 1185, 1187, 1188, 1190, 1193, 1197, 1198, 1205, 1207, 1212, 1220, 1222,
      1228, 1232, 1238, 1240, 1248, 1250, 1253, 1262, 1263, 1267, 1272, 1273, 1275, 1287,
      1292, 1302, 1303, 1307, 1308, 1313, 1317, 1322, 1328, 1330, 1332, 1333, 1337, 1343,
      1348, 1352, 1353, 1355, 1357, 1358, 1362, 1363, 1373, 1378, 1385, 1392, 1393, 1398,
      1402, 1403, 1410, 1412, 1415, 1417, 1425, 1427, 1433, 1437, 1440, 1443, 1453, 1458,
      1460, 1467, 1468, 1472, 1477, 1478, 1480, 1492, 1497, 1507, 1508, 1512, 1513, 1515,
      1517, 1518, 1522, 1525, 1527, 1533, 1535, 1537, 1538, 1542, 1548, 1550, 1553, 1557,
      1558, 1562, 1563, 1567, 1568, 1578, 1583, 1590, 1597, 1598, 1603, 1607, 1608, 1617,
      1622, 1630, 1632, 1635, 1638, 1642, 1645, 1648, 1658, 1660, 1663, 1672, 1673, 1677,
      1680, 1682, 1683, 1685, 1690, 1697, 1702, 1712, 1713, 1717, 1718, 1722, 1723, 1727,
      1732, 1738, 1740, 1742, 1743, 1745, 1747, 1753, 1755, 1758, 1762, 1767, 1768, 1772,
      1773, 1783, 1788, 1795, 1800, 1802, 1803, 1808, 1812, 1813, 1822, 1825, 1827, 1837,
      1843, 1845, 1847, 1850, 1853, 1855, 1863, 1865, 1868, 1877, 1878, 1882, 1887, 1888,
      1902, 1907, 1917, 1918, 1922, 1923, 1927, 1928, 1932, 1935, 1937, 1943, 1947, 1948,
      1952, 1958, 1960, 1963, 1967, 1968, 1972, 1973, 1977, 1978, 1988, 1993, 2007, 2008,
      2010, 2013, 2017, 2018, 2027, 2030, 2032, 2042, 2045, 2048, 2052, 2058, 2068, 2070,
      2073, 2075, 2082, 2083, 2087, 2092, 2093, 2100, 2107, 2112, 2122, 2123, 2127, 2128,
      2130, 2133, 2137, 2140, 2142, 2148, 2152, 2153, 2155, 2157, 2163, 2168, 2172, 2173,
      2175, 2177, 2178, 2182, 2183, 2193, 2198, 2210, 2212, 2213, 2218, 2222, 2223, 2230,
      2232, 2235, 2237, 2247, 2250, 2253]
    candidate27KernelGrouped4510Genus1Factor10ClassesIndex
    candidate27KernelGrouped4510Genus1Factor11ClassesIndex
    candidate27KernelGrouped4510Genus1Factor41ClassesIndex
    candidate27KernelGrouped4510Genus1Factor10ClassesGroup
    candidate27KernelGrouped4510Genus1Factor11ClassesGroup
    candidate27KernelGrouped4510Genus1Factor41ClassesGroup
    candidate27KernelGrouped4510Genus1Keys candidate27KernelGrouped4510Genus1AllKeys
    candidate27KernelGrouped4510Genus1KeyCoverage

end Freely290
