/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks

/-! Check the graph relabelings and weight data used by the degree transfer identities. -/

@[expose] public section
namespace EN.Certificate.DegreeTransfer.P005

/-- The checked relabeling at position 1600 in the degree row witness data. -/
noncomputable def m1600 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[5, 4, 0, 2, 1, 3], #[2, 4, 3, 5, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1601 in the degree row witness data. -/
noncomputable def m1601 : CheckedMaskMove where
  level := 5
  source := 131322
  destination := 2428
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1602 in the degree row witness data. -/
noncomputable def m1602 : CheckedMaskMove where
  level := 5
  source := 1180890
  destination := 6904
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1603 in the degree row witness data. -/
noncomputable def m1603 : CheckedMaskMove where
  level := 5
  source := 1179866
  destination := 6840
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1604 in the degree row witness data. -/
noncomputable def m1604 : CheckedMaskMove where
  level := 5
  source := 1242
  destination := 498
  witness := ⟨#[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1605 in the degree row witness data. -/
noncomputable def m1605 : CheckedMaskMove where
  level := 5
  source := 1049818
  destination := 2924
  witness := ⟨#[1, 0, 4, 6, 5, 2, 3], #[1, 0, 5, 6, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1606 in the degree row witness data. -/
noncomputable def m1606 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1607 in the degree row witness data. -/
noncomputable def m1607 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 5, 0, 1, 3, 4], #[2, 3, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1608 in the degree row witness data. -/
noncomputable def m1608 : CheckedMaskMove where
  level := 5
  source := 1704186
  destination := 7865
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1609 in the degree row witness data. -/
noncomputable def m1609 : CheckedMaskMove where
  level := 5
  source := 525530
  destination := 2924
  witness := ⟨#[1, 0, 4, 6, 2, 5, 3], #[1, 0, 4, 6, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1610 in the degree row witness data. -/
noncomputable def m1610 : CheckedMaskMove where
  level := 5
  source := 1704154
  destination := 7864
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1611 in the degree row witness data. -/
noncomputable def m1611 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1612 in the degree row witness data. -/
noncomputable def m1612 : CheckedMaskMove where
  level := 5
  source := 251
  destination := 251
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1613 in the degree row witness data. -/
noncomputable def m1613 : CheckedMaskMove where
  level := 5
  source := 1275
  destination := 503
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1614 in the degree row witness data. -/
noncomputable def m1614 : CheckedMaskMove where
  level := 5
  source := 16635
  destination := 2423
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1615 in the degree row witness data. -/
noncomputable def m1615 : CheckedMaskMove where
  level := 5
  source := 17659
  destination := 2551
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1616 in the degree row witness data. -/
noncomputable def m1616 : CheckedMaskMove where
  level := 5
  source := 131323
  destination := 2429
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1617 in the degree row witness data. -/
noncomputable def m1617 : CheckedMaskMove where
  level := 5
  source := 132347
  destination := 2555
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1618 in the degree row witness data. -/
noncomputable def m1618 : CheckedMaskMove where
  level := 5
  source := 147707
  destination := 6583
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1619 in the degree row witness data. -/
noncomputable def m1619 : CheckedMaskMove where
  level := 5
  source := 148731
  destination := 6647
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1620 in the degree row witness data. -/
noncomputable def m1620 : CheckedMaskMove where
  level := 5
  source := 524539
  destination := 2863
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1621 in the degree row witness data. -/
noncomputable def m1621 : CheckedMaskMove where
  level := 5
  source := 525563
  destination := 2927
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1622 in the degree row witness data. -/
noncomputable def m1622 : CheckedMaskMove where
  level := 5
  source := 540923
  destination := 6831
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1623 in the degree row witness data. -/
noncomputable def m1623 : CheckedMaskMove where
  level := 5
  source := 541947
  destination := 6895
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1624 in the degree row witness data. -/
noncomputable def m1624 : CheckedMaskMove where
  level := 5
  source := 655611
  destination := 6843
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1625 in the degree row witness data. -/
noncomputable def m1625 : CheckedMaskMove where
  level := 5
  source := 656635
  destination := 6907
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1626 in the degree row witness data. -/
noncomputable def m1626 : CheckedMaskMove where
  level := 5
  source := 671995
  destination := 7095
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1627 in the degree row witness data. -/
noncomputable def m1627 : CheckedMaskMove where
  level := 5
  source := 673019
  destination := 7159
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1628 in the degree row witness data. -/
noncomputable def m1628 : CheckedMaskMove where
  level := 5
  source := 1048827
  destination := 2863
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1629 in the degree row witness data. -/
noncomputable def m1629 : CheckedMaskMove where
  level := 5
  source := 1049851
  destination := 2927
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1630 in the degree row witness data. -/
noncomputable def m1630 : CheckedMaskMove where
  level := 5
  source := 1065211
  destination := 6831
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1631 in the degree row witness data. -/
noncomputable def m1631 : CheckedMaskMove where
  level := 5
  source := 1066235
  destination := 6895
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1632 in the degree row witness data. -/
noncomputable def m1632 : CheckedMaskMove where
  level := 5
  source := 1179899
  destination := 6843
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1633 in the degree row witness data. -/
noncomputable def m1633 : CheckedMaskMove where
  level := 5
  source := 1180923
  destination := 6907
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1634 in the degree row witness data. -/
noncomputable def m1634 : CheckedMaskMove where
  level := 5
  source := 1196283
  destination := 7095
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1635 in the degree row witness data. -/
noncomputable def m1635 : CheckedMaskMove where
  level := 5
  source := 1197307
  destination := 7159
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1636 in the degree row witness data. -/
noncomputable def m1636 : CheckedMaskMove where
  level := 5
  source := 1573115
  destination := 7153
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1637 in the degree row witness data. -/
noncomputable def m1637 : CheckedMaskMove where
  level := 5
  source := 1574139
  destination := 7155
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1638 in the degree row witness data. -/
noncomputable def m1638 : CheckedMaskMove where
  level := 5
  source := 1589499
  destination := 7863
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1639 in the degree row witness data. -/
noncomputable def m1639 : CheckedMaskMove where
  level := 5
  source := 1590523
  destination := 7927
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1640 in the degree row witness data. -/
noncomputable def m1640 : CheckedMaskMove where
  level := 5
  source := 1704187
  destination := 7867
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1641 in the degree row witness data. -/
noncomputable def m1641 : CheckedMaskMove where
  level := 5
  source := 1705211
  destination := 7931
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1642 in the degree row witness data. -/
noncomputable def m1642 : CheckedMaskMove where
  level := 5
  source := 1720571
  destination := 7933
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1643 in the degree row witness data. -/
noncomputable def m1643 : CheckedMaskMove where
  level := 5
  source := 1721595
  destination := 7935
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1644 in the degree row witness data. -/
noncomputable def m1644 : CheckedMaskMove where
  level := 5
  source := 1243
  destination := 499
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1645 in the degree row witness data. -/
noncomputable def m1645 : CheckedMaskMove where
  level := 5
  source := 17627
  destination := 2547
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1646 in the degree row witness data. -/
noncomputable def m1646 : CheckedMaskMove where
  level := 5
  source := 132315
  destination := 2553
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1647 in the degree row witness data. -/
noncomputable def m1647 : CheckedMaskMove where
  level := 5
  source := 148699
  destination := 6645
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1648 in the degree row witness data. -/
noncomputable def m1648 : CheckedMaskMove where
  level := 5
  source := 525531
  destination := 2925
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1649 in the degree row witness data. -/
noncomputable def m1649 : CheckedMaskMove where
  level := 5
  source := 541915
  destination := 6893
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1650 in the degree row witness data. -/
noncomputable def m1650 : CheckedMaskMove where
  level := 5
  source := 656603
  destination := 6905
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1651 in the degree row witness data. -/
noncomputable def m1651 : CheckedMaskMove where
  level := 5
  source := 672987
  destination := 7158
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1652 in the degree row witness data. -/
noncomputable def m1652 : CheckedMaskMove where
  level := 5
  source := 1049819
  destination := 2925
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1653 in the degree row witness data. -/
noncomputable def m1653 : CheckedMaskMove where
  level := 5
  source := 1066203
  destination := 6893
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1654 in the degree row witness data. -/
noncomputable def m1654 : CheckedMaskMove where
  level := 5
  source := 1180891
  destination := 6905
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1655 in the degree row witness data. -/
noncomputable def m1655 : CheckedMaskMove where
  level := 5
  source := 1197275
  destination := 7158
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1656 in the degree row witness data. -/
noncomputable def m1656 : CheckedMaskMove where
  level := 5
  source := 1574107
  destination := 7091
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1657 in the degree row witness data. -/
noncomputable def m1657 : CheckedMaskMove where
  level := 5
  source := 1590491
  destination := 7926
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1658 in the degree row witness data. -/
noncomputable def m1658 : CheckedMaskMove where
  level := 5
  source := 1705179
  destination := 7930
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1659 in the degree row witness data. -/
noncomputable def m1659 : CheckedMaskMove where
  level := 5
  source := 1721563
  destination := 7934
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1660 in the degree row witness data. -/
noncomputable def m1660 : CheckedMaskMove where
  level := 5
  source := 16603
  destination := 2419
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1661 in the degree row witness data. -/
noncomputable def m1661 : CheckedMaskMove where
  level := 5
  source := 147675
  destination := 6581
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1662 in the degree row witness data. -/
noncomputable def m1662 : CheckedMaskMove where
  level := 5
  source := 540891
  destination := 6829
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1663 in the degree row witness data. -/
noncomputable def m1663 : CheckedMaskMove where
  level := 5
  source := 671963
  destination := 7094
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1664 in the degree row witness data. -/
noncomputable def m1664 : CheckedMaskMove where
  level := 5
  source := 1065179
  destination := 6829
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1665 in the degree row witness data. -/
noncomputable def m1665 : CheckedMaskMove where
  level := 5
  source := 1196251
  destination := 7094
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1666 in the degree row witness data. -/
noncomputable def m1666 : CheckedMaskMove where
  level := 5
  source := 1589467
  destination := 7862
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1667 in the degree row witness data. -/
noncomputable def m1667 : CheckedMaskMove where
  level := 5
  source := 1720539
  destination := 7932
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1668 in the degree row witness data. -/
noncomputable def m1668 : CheckedMaskMove where
  level := 5
  source := 131291
  destination := 2422
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1669 in the degree row witness data. -/
noncomputable def m1669 : CheckedMaskMove where
  level := 5
  source := 655579
  destination := 6841
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1670 in the degree row witness data. -/
noncomputable def m1670 : CheckedMaskMove where
  level := 5
  source := 1179867
  destination := 6841
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1671 in the degree row witness data. -/
noncomputable def m1671 : CheckedMaskMove where
  level := 5
  source := 1704155
  destination := 7866
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1672 in the degree row witness data. -/
noncomputable def m1672 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1673 in the degree row witness data. -/
noncomputable def m1673 : CheckedMaskMove where
  level := 5
  source := 524507
  destination := 2859
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1674 in the degree row witness data. -/
noncomputable def m1674 : CheckedMaskMove where
  level := 5
  source := 1573083
  destination := 7089
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1675 in the degree row witness data. -/
noncomputable def m1675 : CheckedMaskMove where
  level := 5
  source := 1048795
  destination := 2859
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1676 in the degree row witness data. -/
noncomputable def m1676 : CheckedMaskMove where
  level := 5
  source := 1243
  destination := 499
  witness := ⟨#[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1677 in the degree row witness data. -/
noncomputable def m1677 : CheckedMaskMove where
  level := 5
  source := 525531
  destination := 2925
  witness := ⟨#[1, 0, 4, 6, 2, 5, 3], #[1, 0, 4, 6, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1678 in the degree row witness data. -/
noncomputable def m1678 : CheckedMaskMove where
  level := 5
  source := 1049819
  destination := 2925
  witness := ⟨#[1, 0, 4, 6, 5, 2, 3], #[1, 0, 5, 6, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1679 in the degree row witness data. -/
noncomputable def m1679 : CheckedMaskMove where
  level := 4
  source := 319
  destination := 127
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1680 in the degree row witness data. -/
noncomputable def m1680 : CheckedMaskMove where
  level := 4
  source := 2367
  destination := 639
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1681 in the degree row witness data. -/
noncomputable def m1681 : CheckedMaskMove where
  level := 5
  source := 655611
  destination := 6843
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1682 in the degree row witness data. -/
noncomputable def m1682 : CheckedMaskMove where
  level := 5
  source := 656635
  destination := 6907
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1683 in the degree row witness data. -/
noncomputable def m1683 : CheckedMaskMove where
  level := 5
  source := 1179899
  destination := 6843
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1684 in the degree row witness data. -/
noncomputable def m1684 : CheckedMaskMove where
  level := 5
  source := 1180923
  destination := 6907
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1685 in the degree row witness data. -/
noncomputable def m1685 : CheckedMaskMove where
  level := 5
  source := 16603
  destination := 2419
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1686 in the degree row witness data. -/
noncomputable def m1686 : CheckedMaskMove where
  level := 5
  source := 147675
  destination := 6581
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1687 in the degree row witness data. -/
noncomputable def m1687 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1688 in the degree row witness data. -/
noncomputable def m1688 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1689 in the degree row witness data. -/
noncomputable def m1689 : CheckedMaskMove where
  level := 5
  source := 1705211
  destination := 7931
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1690 in the degree row witness data. -/
noncomputable def m1690 : CheckedMaskMove where
  level := 5
  source := 1705179
  destination := 7930
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1691 in the degree row witness data. -/
noncomputable def m1691 : CheckedMaskMove where
  level := 5
  source := 254
  destination := 254
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1692 in the degree row witness data. -/
noncomputable def m1692 : CheckedMaskMove where
  level := 5
  source := 1278
  destination := 510
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1693 in the degree row witness data. -/
noncomputable def m1693 : CheckedMaskMove where
  level := 5
  source := 16638
  destination := 2429
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1694 in the degree row witness data. -/
noncomputable def m1694 : CheckedMaskMove where
  level := 5
  source := 17662
  destination := 2558
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1695 in the degree row witness data. -/
noncomputable def m1695 : CheckedMaskMove where
  level := 5
  source := 131326
  destination := 2429
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1696 in the degree row witness data. -/
noncomputable def m1696 : CheckedMaskMove where
  level := 5
  source := 132350
  destination := 2558
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1697 in the degree row witness data. -/
noncomputable def m1697 : CheckedMaskMove where
  level := 5
  source := 147710
  destination := 6583
  witness := ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1698 in the degree row witness data. -/
noncomputable def m1698 : CheckedMaskMove where
  level := 5
  source := 148734
  destination := 6653
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1699 in the degree row witness data. -/
noncomputable def m1699 : CheckedMaskMove where
  level := 5
  source := 524542
  destination := 2878
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1700 in the degree row witness data. -/
noncomputable def m1700 : CheckedMaskMove where
  level := 5
  source := 525566
  destination := 2942
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1701 in the degree row witness data. -/
noncomputable def m1701 : CheckedMaskMove where
  level := 5
  source := 540926
  destination := 6845
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1702 in the degree row witness data. -/
noncomputable def m1702 : CheckedMaskMove where
  level := 5
  source := 541950
  destination := 6909
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1703 in the degree row witness data. -/
noncomputable def m1703 : CheckedMaskMove where
  level := 5
  source := 655614
  destination := 6845
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1704 in the degree row witness data. -/
noncomputable def m1704 : CheckedMaskMove where
  level := 5
  source := 656638
  destination := 6909
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1705 in the degree row witness data. -/
noncomputable def m1705 : CheckedMaskMove where
  level := 5
  source := 671998
  destination := 7101
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1706 in the degree row witness data. -/
noncomputable def m1706 : CheckedMaskMove where
  level := 5
  source := 673022
  destination := 7165
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1707 in the degree row witness data. -/
noncomputable def m1707 : CheckedMaskMove where
  level := 5
  source := 1048830
  destination := 2878
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1708 in the degree row witness data. -/
noncomputable def m1708 : CheckedMaskMove where
  level := 5
  source := 1049854
  destination := 2942
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1709 in the degree row witness data. -/
noncomputable def m1709 : CheckedMaskMove where
  level := 5
  source := 1065214
  destination := 6845
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1710 in the degree row witness data. -/
noncomputable def m1710 : CheckedMaskMove where
  level := 5
  source := 1066238
  destination := 6909
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1711 in the degree row witness data. -/
noncomputable def m1711 : CheckedMaskMove where
  level := 5
  source := 1179902
  destination := 6845
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1712 in the degree row witness data. -/
noncomputable def m1712 : CheckedMaskMove where
  level := 5
  source := 1180926
  destination := 6909
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1713 in the degree row witness data. -/
noncomputable def m1713 : CheckedMaskMove where
  level := 5
  source := 1196286
  destination := 7101
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1714 in the degree row witness data. -/
noncomputable def m1714 : CheckedMaskMove where
  level := 5
  source := 1197310
  destination := 7165
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1715 in the degree row witness data. -/
noncomputable def m1715 : CheckedMaskMove where
  level := 5
  source := 1573118
  destination := 7741
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1716 in the degree row witness data. -/
noncomputable def m1716 : CheckedMaskMove where
  level := 5
  source := 1574142
  destination := 7805
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1717 in the degree row witness data. -/
noncomputable def m1717 : CheckedMaskMove where
  level := 5
  source := 1589502
  destination := 7869
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1718 in the degree row witness data. -/
noncomputable def m1718 : CheckedMaskMove where
  level := 5
  source := 1590526
  destination := 7933
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1719 in the degree row witness data. -/
noncomputable def m1719 : CheckedMaskMove where
  level := 5
  source := 1704190
  destination := 7869
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1720 in the degree row witness data. -/
noncomputable def m1720 : CheckedMaskMove where
  level := 5
  source := 1705214
  destination := 7933
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1721 in the degree row witness data. -/
noncomputable def m1721 : CheckedMaskMove where
  level := 5
  source := 1720574
  destination := 8125
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1722 in the degree row witness data. -/
noncomputable def m1722 : CheckedMaskMove where
  level := 5
  source := 1721598
  destination := 8127
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1723 in the degree row witness data. -/
noncomputable def m1723 : CheckedMaskMove where
  level := 5
  source := 1246
  destination := 502
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1724 in the degree row witness data. -/
noncomputable def m1724 : CheckedMaskMove where
  level := 5
  source := 17630
  destination := 2554
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1725 in the degree row witness data. -/
noncomputable def m1725 : CheckedMaskMove where
  level := 5
  source := 132318
  destination := 2554
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1726 in the degree row witness data. -/
noncomputable def m1726 : CheckedMaskMove where
  level := 5
  source := 148702
  destination := 6652
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1727 in the degree row witness data. -/
noncomputable def m1727 : CheckedMaskMove where
  level := 5
  source := 525534
  destination := 2940
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1728 in the degree row witness data. -/
noncomputable def m1728 : CheckedMaskMove where
  level := 5
  source := 541918
  destination := 6908
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1729 in the degree row witness data. -/
noncomputable def m1729 : CheckedMaskMove where
  level := 5
  source := 656606
  destination := 6908
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1730 in the degree row witness data. -/
noncomputable def m1730 : CheckedMaskMove where
  level := 5
  source := 672990
  destination := 7164
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1731 in the degree row witness data. -/
noncomputable def m1731 : CheckedMaskMove where
  level := 5
  source := 1049822
  destination := 2940
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1732 in the degree row witness data. -/
noncomputable def m1732 : CheckedMaskMove where
  level := 5
  source := 1066206
  destination := 6908
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1733 in the degree row witness data. -/
noncomputable def m1733 : CheckedMaskMove where
  level := 5
  source := 1180894
  destination := 6908
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1734 in the degree row witness data. -/
noncomputable def m1734 : CheckedMaskMove where
  level := 5
  source := 1197278
  destination := 7164
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1735 in the degree row witness data. -/
noncomputable def m1735 : CheckedMaskMove where
  level := 5
  source := 1574110
  destination := 7804
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1736 in the degree row witness data. -/
noncomputable def m1736 : CheckedMaskMove where
  level := 5
  source := 1590494
  destination := 7932
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1737 in the degree row witness data. -/
noncomputable def m1737 : CheckedMaskMove where
  level := 5
  source := 1705182
  destination := 7932
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1738 in the degree row witness data. -/
noncomputable def m1738 : CheckedMaskMove where
  level := 5
  source := 1721566
  destination := 8126
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1739 in the degree row witness data. -/
noncomputable def m1739 : CheckedMaskMove where
  level := 5
  source := 16606
  destination := 2421
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1740 in the degree row witness data. -/
noncomputable def m1740 : CheckedMaskMove where
  level := 5
  source := 147678
  destination := 6579
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1741 in the degree row witness data. -/
noncomputable def m1741 : CheckedMaskMove where
  level := 5
  source := 540894
  destination := 6844
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1742 in the degree row witness data. -/
noncomputable def m1742 : CheckedMaskMove where
  level := 5
  source := 671966
  destination := 7100
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1743 in the degree row witness data. -/
noncomputable def m1743 : CheckedMaskMove where
  level := 5
  source := 1065182
  destination := 6844
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1744 in the degree row witness data. -/
noncomputable def m1744 : CheckedMaskMove where
  level := 5
  source := 1196254
  destination := 7100
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1745 in the degree row witness data. -/
noncomputable def m1745 : CheckedMaskMove where
  level := 5
  source := 1589470
  destination := 7868
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1746 in the degree row witness data. -/
noncomputable def m1746 : CheckedMaskMove where
  level := 5
  source := 1720542
  destination := 8124
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1747 in the degree row witness data. -/
noncomputable def m1747 : CheckedMaskMove where
  level := 5
  source := 131294
  destination := 2421
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1748 in the degree row witness data. -/
noncomputable def m1748 : CheckedMaskMove where
  level := 5
  source := 655582
  destination := 6844
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1749 in the degree row witness data. -/
noncomputable def m1749 : CheckedMaskMove where
  level := 5
  source := 1179870
  destination := 6844
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1750 in the degree row witness data. -/
noncomputable def m1750 : CheckedMaskMove where
  level := 5
  source := 1704158
  destination := 7868
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1751 in the degree row witness data. -/
noncomputable def m1751 : CheckedMaskMove where
  level := 4
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1752 in the degree row witness data. -/
noncomputable def m1752 : CheckedMaskMove where
  level := 5
  source := 524510
  destination := 2874
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1753 in the degree row witness data. -/
noncomputable def m1753 : CheckedMaskMove where
  level := 5
  source := 1573086
  destination := 7740
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1754 in the degree row witness data. -/
noncomputable def m1754 : CheckedMaskMove where
  level := 5
  source := 541918
  destination := 6908
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1755 in the degree row witness data. -/
noncomputable def m1755 : CheckedMaskMove where
  level := 5
  source := 1066206
  destination := 6908
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1756 in the degree row witness data. -/
noncomputable def m1756 : CheckedMaskMove where
  level := 4
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1757 in the degree row witness data. -/
noncomputable def m1757 : CheckedMaskMove where
  level := 5
  source := 540894
  destination := 6844
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1758 in the degree row witness data. -/
noncomputable def m1758 : CheckedMaskMove where
  level := 5
  source := 1065182
  destination := 6844
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1759 in the degree row witness data. -/
noncomputable def m1759 : CheckedMaskMove where
  level := 5
  source := 656606
  destination := 6908
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1760 in the degree row witness data. -/
noncomputable def m1760 : CheckedMaskMove where
  level := 5
  source := 1574110
  destination := 7804
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1761 in the degree row witness data. -/
noncomputable def m1761 : CheckedMaskMove where
  level := 5
  source := 655582
  destination := 6844
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1762 in the degree row witness data. -/
noncomputable def m1762 : CheckedMaskMove where
  level := 5
  source := 1573086
  destination := 7740
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1763 in the degree row witness data. -/
noncomputable def m1763 : CheckedMaskMove where
  level := 5
  source := 1048798
  destination := 2874
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1764 in the degree row witness data. -/
noncomputable def m1764 : CheckedMaskMove where
  level := 4
  source := 366
  destination := 246
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1765 in the degree row witness data. -/
noncomputable def m1765 : CheckedMaskMove where
  level := 4
  source := 16750
  destination := 956
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1766 in the degree row witness data. -/
noncomputable def m1766 : CheckedMaskMove where
  level := 4
  source := 8302
  destination := 693
  witness := ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1767 in the degree row witness data. -/
noncomputable def m1767 : CheckedMaskMove where
  level := 5
  source := 1180894
  destination := 6908
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1768 in the degree row witness data. -/
noncomputable def m1768 : CheckedMaskMove where
  level := 5
  source := 1179870
  destination := 6844
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1769 in the degree row witness data. -/
noncomputable def m1769 : CheckedMaskMove where
  level := 4
  source := 26750
  destination := 2013
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1770 in the degree row witness data. -/
noncomputable def m1770 : CheckedMaskMove where
  level := 4
  source := 26734
  destination := 2012
  witness := ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1771 in the degree row witness data. -/
noncomputable def m1771 : CheckedMaskMove where
  level := 5
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1772 in the degree row witness data. -/
noncomputable def m1772 : CheckedMaskMove where
  level := 5
  source := 1279
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1773 in the degree row witness data. -/
noncomputable def m1773 : CheckedMaskMove where
  level := 5
  source := 16639
  destination := 2431
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1774 in the degree row witness data. -/
noncomputable def m1774 : CheckedMaskMove where
  level := 5
  source := 17663
  destination := 2559
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1775 in the degree row witness data. -/
noncomputable def m1775 : CheckedMaskMove where
  level := 5
  source := 131327
  destination := 2431
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1776 in the degree row witness data. -/
noncomputable def m1776 : CheckedMaskMove where
  level := 5
  source := 132351
  destination := 2559
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1777 in the degree row witness data. -/
noncomputable def m1777 : CheckedMaskMove where
  level := 5
  source := 147711
  destination := 6591
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1778 in the degree row witness data. -/
noncomputable def m1778 : CheckedMaskMove where
  level := 5
  source := 148735
  destination := 6655
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1779 in the degree row witness data. -/
noncomputable def m1779 : CheckedMaskMove where
  level := 5
  source := 524543
  destination := 2879
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1780 in the degree row witness data. -/
noncomputable def m1780 : CheckedMaskMove where
  level := 5
  source := 525567
  destination := 2943
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1781 in the degree row witness data. -/
noncomputable def m1781 : CheckedMaskMove where
  level := 5
  source := 540927
  destination := 6847
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1782 in the degree row witness data. -/
noncomputable def m1782 : CheckedMaskMove where
  level := 5
  source := 541951
  destination := 6911
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1783 in the degree row witness data. -/
noncomputable def m1783 : CheckedMaskMove where
  level := 5
  source := 655615
  destination := 6847
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1784 in the degree row witness data. -/
noncomputable def m1784 : CheckedMaskMove where
  level := 5
  source := 656639
  destination := 6911
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1785 in the degree row witness data. -/
noncomputable def m1785 : CheckedMaskMove where
  level := 5
  source := 671999
  destination := 7103
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1786 in the degree row witness data. -/
noncomputable def m1786 : CheckedMaskMove where
  level := 5
  source := 673023
  destination := 7167
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1787 in the degree row witness data. -/
noncomputable def m1787 : CheckedMaskMove where
  level := 5
  source := 1048831
  destination := 2879
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1788 in the degree row witness data. -/
noncomputable def m1788 : CheckedMaskMove where
  level := 5
  source := 1049855
  destination := 2943
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1789 in the degree row witness data. -/
noncomputable def m1789 : CheckedMaskMove where
  level := 5
  source := 1065215
  destination := 6847
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1790 in the degree row witness data. -/
noncomputable def m1790 : CheckedMaskMove where
  level := 5
  source := 1066239
  destination := 6911
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1791 in the degree row witness data. -/
noncomputable def m1791 : CheckedMaskMove where
  level := 5
  source := 1179903
  destination := 6847
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1792 in the degree row witness data. -/
noncomputable def m1792 : CheckedMaskMove where
  level := 5
  source := 1180927
  destination := 6911
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1793 in the degree row witness data. -/
noncomputable def m1793 : CheckedMaskMove where
  level := 5
  source := 1196287
  destination := 7103
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1794 in the degree row witness data. -/
noncomputable def m1794 : CheckedMaskMove where
  level := 5
  source := 1197311
  destination := 7167
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1795 in the degree row witness data. -/
noncomputable def m1795 : CheckedMaskMove where
  level := 5
  source := 1573119
  destination := 7743
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1796 in the degree row witness data. -/
noncomputable def m1796 : CheckedMaskMove where
  level := 5
  source := 1574143
  destination := 7807
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1797 in the degree row witness data. -/
noncomputable def m1797 : CheckedMaskMove where
  level := 5
  source := 1589503
  destination := 7871
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1798 in the degree row witness data. -/
noncomputable def m1798 : CheckedMaskMove where
  level := 5
  source := 1590527
  destination := 7935
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1799 in the degree row witness data. -/
noncomputable def m1799 : CheckedMaskMove where
  level := 5
  source := 1704191
  destination := 7871
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1800 in the degree row witness data. -/
noncomputable def m1800 : CheckedMaskMove where
  level := 5
  source := 1705215
  destination := 7935
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1801 in the degree row witness data. -/
noncomputable def m1801 : CheckedMaskMove where
  level := 5
  source := 1720575
  destination := 8127
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1802 in the degree row witness data. -/
noncomputable def m1802 : CheckedMaskMove where
  level := 5
  source := 1721599
  destination := 8191
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1803 in the degree row witness data. -/
noncomputable def m1803 : CheckedMaskMove where
  level := 5
  source := 1247
  destination := 503
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1804 in the degree row witness data. -/
noncomputable def m1804 : CheckedMaskMove where
  level := 5
  source := 17631
  destination := 2555
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1805 in the degree row witness data. -/
noncomputable def m1805 : CheckedMaskMove where
  level := 5
  source := 132319
  destination := 2555
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1806 in the degree row witness data. -/
noncomputable def m1806 : CheckedMaskMove where
  level := 5
  source := 148703
  destination := 6653
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1807 in the degree row witness data. -/
noncomputable def m1807 : CheckedMaskMove where
  level := 5
  source := 525535
  destination := 2941
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1808 in the degree row witness data. -/
noncomputable def m1808 : CheckedMaskMove where
  level := 5
  source := 541919
  destination := 6909
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1809 in the degree row witness data. -/
noncomputable def m1809 : CheckedMaskMove where
  level := 5
  source := 656607
  destination := 6909
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1810 in the degree row witness data. -/
noncomputable def m1810 : CheckedMaskMove where
  level := 5
  source := 672991
  destination := 7166
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1811 in the degree row witness data. -/
noncomputable def m1811 : CheckedMaskMove where
  level := 5
  source := 1049823
  destination := 2941
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1812 in the degree row witness data. -/
noncomputable def m1812 : CheckedMaskMove where
  level := 5
  source := 1066207
  destination := 6909
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1813 in the degree row witness data. -/
noncomputable def m1813 : CheckedMaskMove where
  level := 5
  source := 1180895
  destination := 6909
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1814 in the degree row witness data. -/
noncomputable def m1814 : CheckedMaskMove where
  level := 5
  source := 1197279
  destination := 7166
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1815 in the degree row witness data. -/
noncomputable def m1815 : CheckedMaskMove where
  level := 5
  source := 1574111
  destination := 7805
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1816 in the degree row witness data. -/
noncomputable def m1816 : CheckedMaskMove where
  level := 5
  source := 1590495
  destination := 7934
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1817 in the degree row witness data. -/
noncomputable def m1817 : CheckedMaskMove where
  level := 5
  source := 1705183
  destination := 7934
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1818 in the degree row witness data. -/
noncomputable def m1818 : CheckedMaskMove where
  level := 5
  source := 1721567
  destination := 8190
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1819 in the degree row witness data. -/
noncomputable def m1819 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1820 in the degree row witness data. -/
noncomputable def m1820 : CheckedMaskMove where
  level := 5
  source := 16607
  destination := 2423
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1821 in the degree row witness data. -/
noncomputable def m1821 : CheckedMaskMove where
  level := 5
  source := 147679
  destination := 6583
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1822 in the degree row witness data. -/
noncomputable def m1822 : CheckedMaskMove where
  level := 5
  source := 540895
  destination := 6845
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1823 in the degree row witness data. -/
noncomputable def m1823 : CheckedMaskMove where
  level := 5
  source := 671967
  destination := 7102
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1824 in the degree row witness data. -/
noncomputable def m1824 : CheckedMaskMove where
  level := 5
  source := 1065183
  destination := 6845
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1825 in the degree row witness data. -/
noncomputable def m1825 : CheckedMaskMove where
  level := 5
  source := 1196255
  destination := 7102
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1826 in the degree row witness data. -/
noncomputable def m1826 : CheckedMaskMove where
  level := 5
  source := 1589471
  destination := 7870
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1827 in the degree row witness data. -/
noncomputable def m1827 : CheckedMaskMove where
  level := 5
  source := 1720543
  destination := 8126
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1828 in the degree row witness data. -/
noncomputable def m1828 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1829 in the degree row witness data. -/
noncomputable def m1829 : CheckedMaskMove where
  level := 5
  source := 524511
  destination := 2875
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1830 in the degree row witness data. -/
noncomputable def m1830 : CheckedMaskMove where
  level := 5
  source := 655583
  destination := 6845
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1831 in the degree row witness data. -/
noncomputable def m1831 : CheckedMaskMove where
  level := 5
  source := 1573087
  destination := 7741
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1832 in the degree row witness data. -/
noncomputable def m1832 : CheckedMaskMove where
  level := 5
  source := 1704159
  destination := 7870
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1833 in the degree row witness data. -/
noncomputable def m1833 : CheckedMaskMove where
  level := 5
  source := 147711
  destination := 6591
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1834 in the degree row witness data. -/
noncomputable def m1834 : CheckedMaskMove where
  level := 5
  source := 131295
  destination := 2423
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1835 in the degree row witness data. -/
noncomputable def m1835 : CheckedMaskMove where
  level := 5
  source := 1179871
  destination := 6845
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1836 in the degree row witness data. -/
noncomputable def m1836 : CheckedMaskMove where
  level := 5
  source := 1048799
  destination := 2875
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1837 in the degree row witness data. -/
noncomputable def m1837 : CheckedMaskMove where
  level := 5
  source := 16639
  destination := 2431
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1838 in the degree row witness data. -/
noncomputable def m1838 : CheckedMaskMove where
  level := 5
  source := 131327
  destination := 2431
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1839 in the degree row witness data. -/
noncomputable def m1839 : CheckedMaskMove where
  level := 5
  source := 655615
  destination := 6847
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1840 in the degree row witness data. -/
noncomputable def m1840 : CheckedMaskMove where
  level := 5
  source := 656639
  destination := 6911
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1841 in the degree row witness data. -/
noncomputable def m1841 : CheckedMaskMove where
  level := 5
  source := 1179903
  destination := 6847
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1842 in the degree row witness data. -/
noncomputable def m1842 : CheckedMaskMove where
  level := 5
  source := 1180927
  destination := 6911
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1843 in the degree row witness data. -/
noncomputable def m1843 : CheckedMaskMove where
  level := 5
  source := 1573119
  destination := 7743
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1844 in the degree row witness data. -/
noncomputable def m1844 : CheckedMaskMove where
  level := 5
  source := 1574143
  destination := 7807
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1845 in the degree row witness data. -/
noncomputable def m1845 : CheckedMaskMove where
  level := 5
  source := 540927
  destination := 6847
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1846 in the degree row witness data. -/
noncomputable def m1846 : CheckedMaskMove where
  level := 5
  source := 541951
  destination := 6911
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1847 in the degree row witness data. -/
noncomputable def m1847 : CheckedMaskMove where
  level := 5
  source := 1065215
  destination := 6847
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1848 in the degree row witness data. -/
noncomputable def m1848 : CheckedMaskMove where
  level := 5
  source := 1066239
  destination := 6911
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1849 in the degree row witness data. -/
noncomputable def m1849 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1850 in the degree row witness data. -/
noncomputable def m1850 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1851 in the degree row witness data. -/
noncomputable def m1851 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1852 in the degree row witness data. -/
noncomputable def m1852 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1853 in the degree row witness data. -/
noncomputable def m1853 : CheckedMaskMove where
  level := 4
  source := 10606
  destination := 1788
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1854 in the degree row witness data. -/
noncomputable def m1854 : CheckedMaskMove where
  level := 4
  source := 10350
  destination := 954
  witness := ⟨#[2, 5, 0, 1, 3, 4], #[2, 3, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1855 in the degree row witness data. -/
noncomputable def m1855 : CheckedMaskMove where
  level := 4
  source := 246
  destination := 246
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1856 in the degree row witness data. -/
noncomputable def m1856 : CheckedMaskMove where
  level := 5
  source := 502
  destination := 502
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1857 in the degree row witness data. -/
noncomputable def m1857 : CheckedMaskMove where
  level := 5
  source := 1526
  destination := 1006
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1858 in the degree row witness data. -/
noncomputable def m1858 : CheckedMaskMove where
  level := 5
  source := 16886
  destination := 2926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1859 in the degree row witness data. -/
noncomputable def m1859 : CheckedMaskMove where
  level := 5
  source := 17910
  destination := 3054
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1860 in the degree row witness data. -/
noncomputable def m1860 : CheckedMaskMove where
  level := 5
  source := 131574
  destination := 2926
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1861 in the degree row witness data. -/
noncomputable def m1861 : CheckedMaskMove where
  level := 5
  source := 132598
  destination := 3054
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1862 in the degree row witness data. -/
noncomputable def m1862 : CheckedMaskMove where
  level := 5
  source := 147958
  destination := 7086
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1863 in the degree row witness data. -/
noncomputable def m1863 : CheckedMaskMove where
  level := 5
  source := 148982
  destination := 7150
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1864 in the degree row witness data. -/
noncomputable def m1864 : CheckedMaskMove where
  level := 5
  source := 524790
  destination := 2940
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1865 in the degree row witness data. -/
noncomputable def m1865 : CheckedMaskMove where
  level := 5
  source := 525814
  destination := 3066
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1866 in the degree row witness data. -/
noncomputable def m1866 : CheckedMaskMove where
  level := 5
  source := 541174
  destination := 7094
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1867 in the degree row witness data. -/
noncomputable def m1867 : CheckedMaskMove where
  level := 5
  source := 542198
  destination := 7158
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1868 in the degree row witness data. -/
noncomputable def m1868 : CheckedMaskMove where
  level := 5
  source := 655862
  destination := 7094
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1869 in the degree row witness data. -/
noncomputable def m1869 : CheckedMaskMove where
  level := 5
  source := 656886
  destination := 7158
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1870 in the degree row witness data. -/
noncomputable def m1870 : CheckedMaskMove where
  level := 5
  source := 672246
  destination := 15277
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1871 in the degree row witness data. -/
noncomputable def m1871 : CheckedMaskMove where
  level := 5
  source := 673270
  destination := 15341
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1872 in the degree row witness data. -/
noncomputable def m1872 : CheckedMaskMove where
  level := 5
  source := 1049078
  destination := 3064
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1873 in the degree row witness data. -/
noncomputable def m1873 : CheckedMaskMove where
  level := 5
  source := 1050102
  destination := 3066
  witness := ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1874 in the degree row witness data. -/
noncomputable def m1874 : CheckedMaskMove where
  level := 5
  source := 1065462
  destination := 7156
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1875 in the degree row witness data. -/
noncomputable def m1875 : CheckedMaskMove where
  level := 5
  source := 1066486
  destination := 7158
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1876 in the degree row witness data. -/
noncomputable def m1876 : CheckedMaskMove where
  level := 5
  source := 1180150
  destination := 7156
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1877 in the degree row witness data. -/
noncomputable def m1877 : CheckedMaskMove where
  level := 5
  source := 1181174
  destination := 7158
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1878 in the degree row witness data. -/
noncomputable def m1878 : CheckedMaskMove where
  level := 5
  source := 1196534
  destination := 15340
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1879 in the degree row witness data. -/
noncomputable def m1879 : CheckedMaskMove where
  level := 5
  source := 1197558
  destination := 15341
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1880 in the degree row witness data. -/
noncomputable def m1880 : CheckedMaskMove where
  level := 5
  source := 1573366
  destination := 7866
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1881 in the degree row witness data. -/
noncomputable def m1881 : CheckedMaskMove where
  level := 5
  source := 1574390
  destination := 7930
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1882 in the degree row witness data. -/
noncomputable def m1882 : CheckedMaskMove where
  level := 5
  source := 1589750
  destination := 15797
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1883 in the degree row witness data. -/
noncomputable def m1883 : CheckedMaskMove where
  level := 5
  source := 1590774
  destination := 15799
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1884 in the degree row witness data. -/
noncomputable def m1884 : CheckedMaskMove where
  level := 5
  source := 1704438
  destination := 15797
  witness := ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1885 in the degree row witness data. -/
noncomputable def m1885 : CheckedMaskMove where
  level := 5
  source := 1705462
  destination := 15799
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1886 in the degree row witness data. -/
noncomputable def m1886 : CheckedMaskMove where
  level := 5
  source := 1720822
  destination := 15805
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1887 in the degree row witness data. -/
noncomputable def m1887 : CheckedMaskMove where
  level := 5
  source := 1721846
  destination := 15807
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1888 in the degree row witness data. -/
noncomputable def m1888 : CheckedMaskMove where
  level := 5
  source := 1494
  destination := 502
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1889 in the degree row witness data. -/
noncomputable def m1889 : CheckedMaskMove where
  level := 5
  source := 17878
  destination := 2926
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1890 in the degree row witness data. -/
noncomputable def m1890 : CheckedMaskMove where
  level := 5
  source := 132566
  destination := 2926
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1891 in the degree row witness data. -/
noncomputable def m1891 : CheckedMaskMove where
  level := 5
  source := 148950
  destination := 7086
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1892 in the degree row witness data. -/
noncomputable def m1892 : CheckedMaskMove where
  level := 5
  source := 525782
  destination := 3064
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1893 in the degree row witness data. -/
noncomputable def m1893 : CheckedMaskMove where
  level := 5
  source := 542166
  destination := 7156
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1894 in the degree row witness data. -/
noncomputable def m1894 : CheckedMaskMove where
  level := 5
  source := 656854
  destination := 7156
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1895 in the degree row witness data. -/
noncomputable def m1895 : CheckedMaskMove where
  level := 5
  source := 673238
  destination := 15340
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1896 in the degree row witness data. -/
noncomputable def m1896 : CheckedMaskMove where
  level := 5
  source := 1050070
  destination := 2940
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1897 in the degree row witness data. -/
noncomputable def m1897 : CheckedMaskMove where
  level := 5
  source := 1066454
  destination := 7094
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1898 in the degree row witness data. -/
noncomputable def m1898 : CheckedMaskMove where
  level := 5
  source := 1181142
  destination := 7094
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1899 in the degree row witness data. -/
noncomputable def m1899 : CheckedMaskMove where
  level := 5
  source := 1197526
  destination := 15277
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1900 in the degree row witness data. -/
noncomputable def m1900 : CheckedMaskMove where
  level := 5
  source := 1574358
  destination := 7866
  witness := ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1901 in the degree row witness data. -/
noncomputable def m1901 : CheckedMaskMove where
  level := 5
  source := 1590742
  destination := 15797
  witness := ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1902 in the degree row witness data. -/
noncomputable def m1902 : CheckedMaskMove where
  level := 5
  source := 1705430
  destination := 15797
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1903 in the degree row witness data. -/
noncomputable def m1903 : CheckedMaskMove where
  level := 5
  source := 1721814
  destination := 15805
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1904 in the degree row witness data. -/
noncomputable def m1904 : CheckedMaskMove where
  level := 5
  source := 16854
  destination := 2922
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1905 in the degree row witness data. -/
noncomputable def m1905 : CheckedMaskMove where
  level := 5
  source := 147926
  destination := 7084
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1906 in the degree row witness data. -/
noncomputable def m1906 : CheckedMaskMove where
  level := 5
  source := 541142
  destination := 7092
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1907 in the degree row witness data. -/
noncomputable def m1907 : CheckedMaskMove where
  level := 5
  source := 672214
  destination := 15276
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1908 in the degree row witness data. -/
noncomputable def m1908 : CheckedMaskMove where
  level := 5
  source := 1065430
  destination := 7092
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1909 in the degree row witness data. -/
noncomputable def m1909 : CheckedMaskMove where
  level := 5
  source := 1196502
  destination := 15276
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1910 in the degree row witness data. -/
noncomputable def m1910 : CheckedMaskMove where
  level := 5
  source := 1589718
  destination := 15796
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1911 in the degree row witness data. -/
noncomputable def m1911 : CheckedMaskMove where
  level := 5
  source := 1720790
  destination := 15804
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1912 in the degree row witness data. -/
noncomputable def m1912 : CheckedMaskMove where
  level := 5
  source := 131542
  destination := 2922
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1913 in the degree row witness data. -/
noncomputable def m1913 : CheckedMaskMove where
  level := 5
  source := 655830
  destination := 7092
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1914 in the degree row witness data. -/
noncomputable def m1914 : CheckedMaskMove where
  level := 5
  source := 1180118
  destination := 7092
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1915 in the degree row witness data. -/
noncomputable def m1915 : CheckedMaskMove where
  level := 5
  source := 1704406
  destination := 15796
  witness := ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1916 in the degree row witness data. -/
noncomputable def m1916 : CheckedMaskMove where
  level := 5
  source := 524758
  destination := 2936
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1917 in the degree row witness data. -/
noncomputable def m1917 : CheckedMaskMove where
  level := 5
  source := 1573334
  destination := 7864
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1918 in the degree row witness data. -/
noncomputable def m1918 : CheckedMaskMove where
  level := 5
  source := 1049046
  destination := 2936
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1919 in the degree row witness data. -/
noncomputable def m1919 : CheckedMaskMove where
  level := 5
  source := 1590742
  destination := 15797
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.DegreeTransfer.P005
