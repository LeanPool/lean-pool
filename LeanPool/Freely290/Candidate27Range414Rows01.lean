/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Range414Core

/-! # Candidate 27 range 414 rows 01

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The candidate 27 range 414 active part 3 entry in the finite verification table. -/
def candidate27Range414ActivePart3 : List ℕ :=
  [714, 718, 722, 734, 738, 742, 750, 754, 758, 762, 766, 770, 778, 782, 786, 790, 794,
    798, 802, 814, 826, 830, 850, 854, 862, 866, 870, 882, 886, 890, 898, 902, 910, 914,
    918, 922, 934, 938, 946, 954, 958, 962, 966, 986, 994, 1018, 1022, 1030, 1034, 1038,
    1050, 1058, 1062, 1066, 1078, 1094, 1102, 1106, 1114, 1122, 1126, 1130, 1134, 1138]

theorem candidate27Range414ActivePart3Word :
    normResidueBits candidate27Range414ActivePart3 =
      ((freelyPackedNat%[
          0x1111101011010001001110100111011000001010000,
          0x1111010110011110110111001110110000110010011111110111111011100111
        ] :
          ℕ) <<<
        714) :=
  by decide +kernel

theorem candidate27Range414ActivePart3Valid :
    candidate27Range414ActivePart3.all candidate27Range414ActiveTest = true := by
  decide +kernel

/-- The candidate 27 range 414 active part 4 entry in the finite verification table. -/
def candidate27Range414ActivePart4 : List ℕ :=
  [1142, 1150, 1162, 1182, 1186, 1190, 1194, 1198, 1202, 1206, 1214, 1218, 1226, 1230,
    1242, 1246, 1250, 1274, 1278, 1302, 1306, 1310, 1322, 1330, 1334, 1354, 1358, 1362,
    1366, 1370, 1382, 1386, 1394, 1402, 1414, 1422, 1430, 1438, 1442, 1470, 1478, 1486,
    1490, 1498, 1506, 1526, 1534, 1538, 1542, 1554, 1558, 1562, 1570, 1574, 1578, 1582,
    1598, 1610, 1622, 1626, 1630, 1634, 1638, 1650]

theorem candidate27Range414ActivePart4Word :
    normResidueBits candidate27Range414ActivePart4 =
      ((freelyPackedNat%[
          0x1001111100100100011110111001110100001010110101000000110101010010,
          0x1011001111100001101001110000011000001110011011011111110000100101
        ] :
          ℕ) <<<
        1142) :=
  by decide +kernel

theorem candidate27Range414ActivePart4Valid :
    candidate27Range414ActivePart4.all candidate27Range414ActiveTest = true := by
  decide +kernel

/-- The candidate 27 range 414 active part 5 entry in the finite verification table. -/
def candidate27Range414ActivePart5 : List ℕ :=
  [1658, 1666, 1670, 1674, 1686, 1690, 1694, 1722, 1734, 1738, 1742, 1750, 1758, 1762,
    1770, 1774, 1778, 1806, 1814, 1826, 1834, 1850, 1854, 1862, 1882, 1886, 1890, 1914,
    1918, 1926, 1934, 1946, 1950, 1970, 1974, 1978, 1990, 1998, 2002, 2018, 2030, 2046,
    2050, 2054, 2058, 2062, 2070, 2078, 2086, 2098, 2114, 2126, 2142, 2146, 2170, 2178,
    2190, 2198, 2214, 2226, 2234, 2242, 2254, 2270]

theorem candidate27Range414ActivePart5Word :
    normResidueBits candidate27Range414ActivePart5 =
      ((freelyPackedNat%[
          0x10001001010100100010100101,
          0x0000011000100100010010101011111000100100011010011100001100101011,
          0x0000011100001011000101001010000001110110101110010000001110011101
        ] :
          ℕ) <<<
        1658) :=
  by decide +kernel

theorem candidate27Range414ActivePart5Valid :
    candidate27Range414ActivePart5.all candidate27Range414ActiveTest = true := by
  decide +kernel

end Freely290
