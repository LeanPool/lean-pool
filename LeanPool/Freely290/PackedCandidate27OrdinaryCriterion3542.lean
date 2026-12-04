/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27OrdinaryCriterion3542
public import LeanPool.Freely290.PackedNormResidue

/-! # Packed candidate 27 ordinary criterion 3542 -/

@[expose] public section
namespace Freely290

/-- The packed integer data used for packed candidate 27 ordinary criterion 3542 mask. -/
def packedCandidate27OrdinaryCriterion3542Mask : ℕ :=
  freelyPackedNat%[
      0x110300040804081000028812006000214008120000800102010a24001,
      0x081040018100011200401000400c080028110040840a00404000008800104000,
      0x02020008240090a0020010000841000480182400000002001004084020020002,
      0x14408021400c000000008000090a202800810001122040118000080004008000,
      0x028412000040200488100000d003000002204000830280080000510204841004,
      0x000080400110202041a004040210088121460800300000200008081020008000,
      0x81000040118300000800209000400c08006040214080020040d0020001002040
    ]
private theorem packedCandidate27OrdinaryCriterion3542Checked :
    packedCandidate27OrdinaryCriterion3542Mask =
      normResidueBits
        [6, 13, 24, 41, 52, 54, 55, 62, 73, 87, 94, 96, 101, 110, 117, 118, 131, 138, 139,
          150, 164, 167, 173, 187, 208, 209, 215, 216, 220, 230, 248, 255, 271, 285, 292,
          299, 307, 325, 348, 349, 363, 369, 370, 374, 376, 381, 384, 391, 395, 404, 409,
          418, 426, 437, 439, 440, 446, 453, 461, 468, 472, 486, 495, 514, 524, 530, 535,
          538, 545, 552, 556, 558, 579, 591, 593, 600, 601, 607, 622, 629, 633, 656, 657,
          668, 670, 671, 692, 699, 703, 706, 717, 726, 745, 748, 754, 759, 761, 783, 794,
          811, 831, 832, 836, 846, 853, 857, 860, 864, 880, 887, 899, 901, 909, 913, 915,
          920, 923, 943, 978, 979, 990, 992, 997, 1007, 1014, 1018, 1020, 1025, 1041,
          1053, 1062, 1067, 1074, 1084, 1097, 1130, 1133, 1139, 1140, 1151, 1154, 1168,
          1174, 1179, 1196, 1209, 1221, 1223, 1228, 1231, 1242, 1245, 1251, 1265, 1273,
          1294, 1300, 1315, 1319, 1342, 1350, 1361, 1363, 1370, 1375, 1382, 1392, 1396,
          1403, 1405, 1419, 1426, 1427, 1438, 1452, 1462, 1473, 1476, 1480, 1496, 1503,
          1504, 1518, 1524, 1531, 1536, 1550, 1553, 1557, 1559, 1564, 1573, 1580, 1595,
          1613, 1616, 1623, 1634, 1636, 1641, 1657, 1658, 1669, 1672, 1679, 1683, 1685,
          1704, 1711, 1718, 1727, 1734, 1748, 1749, 1756, 1760] :=
  by decide +kernel

/-- The packed candidate 27 ordinary criterion 3542 data used in the quadratic-form certificates.
-/
def packedCandidate27OrdinaryCriterion3542 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 1771
    where
  good := packedNormResidueGood packedCandidate27OrdinaryCriterion3542Mask 1771
  congr x y h := by simp only [packedNormResidueGood, h]
  family {n} hg
    h := by
    apply candidate27OrdinaryCriterion3542.family ?_ h
    change PrimeCosetLocalGood _ 1771 (n : ℤ) = true
    rw [←
      packedNormResidueGood_eq _ packedCandidate27OrdinaryCriterion3542Checked 1771
        (n : ℤ)]
    exact hg

end Freely290
