/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves

/-! Check pattern relabelings used in the degree rows for blocks 0 through 325. -/

@[expose] public section

/- ENReplay.RowMoves000325.P004 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 1600 in the degree row witness data. -/
noncomputable def m1600 : CheckedMaskMove where
  level := 5
  source := 75839
  destination := 2303
  witness := ⟨#[0, 5, 1, 3, 4, 2, 6], #[0, 2, 5, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1601 in the degree row witness data. -/
noncomputable def m1601 : CheckedMaskMove where
  level := 5
  source := 75839
  destination := 2303
  witness := ⟨#[0, 5, 2, 1, 6, 3, 4], #[0, 3, 2, 5, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1602 in the degree row witness data. -/
noncomputable def m1602 : CheckedMaskMove where
  level := 5
  source := 75839
  destination := 2303
  witness := ⟨#[0, 6, 1, 2, 5, 3, 4], #[0, 2, 3, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1603 in the degree row witness data. -/
noncomputable def m1603 : CheckedMaskMove where
  level := 5
  source := 76335
  destination := 2558
  witness := ⟨#[0, 4, 3, 2, 5, 1, 6], #[0, 5, 3, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1604 in the degree row witness data. -/
noncomputable def m1604 : CheckedMaskMove where
  level := 5
  source := 76335
  destination := 2558
  witness := ⟨#[0, 4, 3, 2, 6, 1, 5], #[0, 5, 3, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1605 in the degree row witness data. -/
noncomputable def m1605 : CheckedMaskMove where
  level := 5
  source := 76459
  destination := 6652
  witness := ⟨#[0, 3, 4, 1, 5, 2, 6], #[0, 3, 5, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1606 in the degree row witness data. -/
noncomputable def m1606 : CheckedMaskMove where
  level := 5
  source := 76459
  destination := 6652
  witness := ⟨#[0, 3, 4, 1, 6, 2, 5], #[0, 3, 5, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1607 in the degree row witness data. -/
noncomputable def m1607 : CheckedMaskMove where
  level := 5
  source := 141375
  destination := 2431
  witness := ⟨#[0, 6, 1, 2, 5, 4, 3], #[0, 2, 3, 6, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1608 in the degree row witness data. -/
noncomputable def m1608 : CheckedMaskMove where
  level := 5
  source := 141995
  destination := 7100
  witness := ⟨#[0, 3, 4, 1, 6, 2, 5], #[0, 3, 5, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1609 in the degree row witness data. -/
noncomputable def m1609 : CheckedMaskMove where
  level := 5
  source := 206911
  destination := 2559
  witness := ⟨#[0, 6, 2, 1, 5, 3, 4], #[0, 3, 2, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1610 in the degree row witness data. -/
noncomputable def m1610 : CheckedMaskMove where
  level := 5
  source := 207531
  destination := 7164
  witness := ⟨#[0, 3, 4, 1, 6, 2, 5], #[0, 3, 5, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1611 in the degree row witness data. -/
noncomputable def m1611 : CheckedMaskMove where
  level := 5
  source := 272447
  destination := 2431
  witness := ⟨#[0, 6, 2, 3, 4, 1, 5], #[0, 5, 2, 3, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1612 in the degree row witness data. -/
noncomputable def m1612 : CheckedMaskMove where
  level := 5
  source := 272943
  destination := 2942
  witness := ⟨#[0, 5, 2, 3, 4, 1, 6], #[0, 5, 2, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1613 in the degree row witness data. -/
noncomputable def m1613 : CheckedMaskMove where
  level := 5
  source := 273067
  destination := 7100
  witness := ⟨#[0, 3, 4, 2, 5, 1, 6], #[0, 5, 3, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1614 in the degree row witness data. -/
noncomputable def m1614 : CheckedMaskMove where
  level := 5
  source := 337983
  destination := 2559
  witness := ⟨#[0, 5, 3, 2, 4, 1, 6], #[0, 5, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1615 in the degree row witness data. -/
noncomputable def m1615 : CheckedMaskMove where
  level := 5
  source := 337983
  destination := 2559
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1616 in the degree row witness data. -/
noncomputable def m1616 : CheckedMaskMove where
  level := 5
  source := 338479
  destination := 3070
  witness := ⟨#[0, 4, 3, 2, 5, 1, 6], #[0, 5, 3, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1617 in the degree row witness data. -/
noncomputable def m1617 : CheckedMaskMove where
  level := 5
  source := 338479
  destination := 3070
  witness := ⟨#[0, 5, 2, 3, 4, 1, 6], #[0, 5, 2, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1618 in the degree row witness data. -/
noncomputable def m1618 : CheckedMaskMove where
  level := 5
  source := 338603
  destination := 7164
  witness := ⟨#[0, 3, 4, 2, 5, 1, 6], #[0, 5, 3, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1619 in the degree row witness data. -/
noncomputable def m1619 : CheckedMaskMove where
  level := 5
  source := 403519
  destination := 6847
  witness := ⟨#[0, 6, 3, 1, 4, 2, 5], #[0, 3, 5, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1620 in the degree row witness data. -/
noncomputable def m1620 : CheckedMaskMove where
  level := 5
  source := 404015
  destination := 7870
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1621 in the degree row witness data. -/
noncomputable def m1621 : CheckedMaskMove where
  level := 5
  source := 404139
  destination := 15804
  witness := ⟨#[0, 3, 4, 2, 6, 1, 5], #[0, 5, 3, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1622 in the degree row witness data. -/
noncomputable def m1622 : CheckedMaskMove where
  level := 5
  source := 469055
  destination := 6911
  witness := ⟨#[0, 6, 3, 1, 4, 2, 5], #[0, 3, 5, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1623 in the degree row witness data. -/
noncomputable def m1623 : CheckedMaskMove where
  level := 5
  source := 469551
  destination := 7934
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1624 in the degree row witness data. -/
noncomputable def m1624 : CheckedMaskMove where
  level := 5
  source := 469675
  destination := 15868
  witness := ⟨#[0, 3, 4, 2, 6, 1, 5], #[0, 5, 3, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1625 in the degree row witness data. -/
noncomputable def m1625 : CheckedMaskMove where
  level := 5
  source := 535211
  destination := 40562
  witness := ⟨#[2, 0, 1, 5, 3, 6, 4], #[1, 2, 0, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1626 in the degree row witness data. -/
noncomputable def m1626 : CheckedMaskMove where
  level := 5
  source := 535211
  destination := 40562
  witness := ⟨#[2, 0, 1, 5, 4, 6, 3], #[1, 2, 0, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1627 in the degree row witness data. -/
noncomputable def m1627 : CheckedMaskMove where
  level := 5
  source := 600127
  destination := 39487
  witness := ⟨#[0, 6, 3, 2, 1, 4, 5], #[0, 4, 3, 2, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1628 in the degree row witness data. -/
noncomputable def m1628 : CheckedMaskMove where
  level := 5
  source := 600127
  destination := 39487
  witness := ⟨#[0, 6, 3, 2, 5, 4, 1], #[0, 6, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1629 in the degree row witness data. -/
noncomputable def m1629 : CheckedMaskMove where
  level := 5
  source := 600127
  destination := 39487
  witness := ⟨#[0, 6, 4, 3, 1, 2, 5], #[0, 4, 5, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1630 in the degree row witness data. -/
noncomputable def m1630 : CheckedMaskMove where
  level := 5
  source := 600623
  destination := 42430
  witness := ⟨#[0, 6, 4, 3, 2, 1, 5], #[0, 5, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1631 in the degree row witness data. -/
noncomputable def m1631 : CheckedMaskMove where
  level := 5
  source := 600623
  destination := 42430
  witness := ⟨#[0, 6, 4, 3, 5, 1, 2], #[0, 5, 6, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1632 in the degree row witness data. -/
noncomputable def m1632 : CheckedMaskMove where
  level := 5
  source := 600747
  destination := 59004
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1633 in the degree row witness data. -/
noncomputable def m1633 : CheckedMaskMove where
  level := 5
  source := 600747
  destination := 59004
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1634 in the degree row witness data. -/
noncomputable def m1634 : CheckedMaskMove where
  level := 5
  source := 666283
  destination := 48820
  witness := ⟨#[3, 0, 1, 5, 4, 6, 2], #[1, 2, 6, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1635 in the degree row witness data. -/
noncomputable def m1635 : CheckedMaskMove where
  level := 5
  source := 731819
  destination := 59132
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1636 in the degree row witness data. -/
noncomputable def m1636 : CheckedMaskMove where
  level := 5
  source := 796735
  destination := 6847
  witness := ⟨#[0, 6, 2, 4, 1, 3, 5], #[0, 4, 2, 5, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1637 in the degree row witness data. -/
noncomputable def m1637 : CheckedMaskMove where
  level := 5
  source := 797231
  destination := 42238
  witness := ⟨#[0, 6, 3, 4, 2, 1, 5], #[0, 5, 4, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1638 in the degree row witness data. -/
noncomputable def m1638 : CheckedMaskMove where
  level := 5
  source := 797355
  destination := 48820
  witness := ⟨#[3, 0, 1, 6, 2, 5, 4], #[1, 2, 4, 0, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1639 in the degree row witness data. -/
noncomputable def m1639 : CheckedMaskMove where
  level := 5
  source := 862271
  destination := 39551
  witness := ⟨#[0, 6, 4, 3, 1, 2, 5], #[0, 4, 5, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1640 in the degree row witness data. -/
noncomputable def m1640 : CheckedMaskMove where
  level := 5
  source := 862767
  destination := 42494
  witness := ⟨#[0, 6, 4, 3, 2, 1, 5], #[0, 5, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1641 in the degree row witness data. -/
noncomputable def m1641 : CheckedMaskMove where
  level := 5
  source := 862891
  destination := 59132
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1642 in the degree row witness data. -/
noncomputable def m1642 : CheckedMaskMove where
  level := 5
  source := 927807
  destination := 43839
  witness := ⟨#[0, 6, 2, 3, 1, 5, 4], #[0, 4, 2, 3, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1643 in the degree row witness data. -/
noncomputable def m1643 : CheckedMaskMove where
  level := 5
  source := 927807
  destination := 43839
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1644 in the degree row witness data. -/
noncomputable def m1644 : CheckedMaskMove where
  level := 5
  source := 928427
  destination := 61244
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1645 in the degree row witness data. -/
noncomputable def m1645 : CheckedMaskMove where
  level := 5
  source := 993343
  destination := 43903
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1646 in the degree row witness data. -/
noncomputable def m1646 : CheckedMaskMove where
  level := 5
  source := 993963
  destination := 61308
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1647 in the degree row witness data. -/
noncomputable def m1647 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1648 in the degree row witness data. -/
noncomputable def m1648 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[1, 2, 4, 3, 0], #[4, 0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1649 in the degree row witness data. -/
noncomputable def m1649 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[1, 3, 2, 4, 0], #[4, 0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1650 in the degree row witness data. -/
noncomputable def m1650 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[1, 4, 2, 3, 0], #[4, 0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1651 in the degree row witness data. -/
noncomputable def m1651 : CheckedMaskMove where
  level := 4
  source := 1287
  destination := 659
  witness := ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1652 in the degree row witness data. -/
noncomputable def m1652 : CheckedMaskMove where
  level := 4
  source := 1287
  destination := 659
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1653 in the degree row witness data. -/
noncomputable def m1653 : CheckedMaskMove where
  level := 4
  source := 1295
  destination := 663
  witness := ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1654 in the degree row witness data. -/
noncomputable def m1654 : CheckedMaskMove where
  level := 4
  source := 1295
  destination := 663
  witness := ⟨#[0, 1, 3, 5, 2, 4], #[0, 1, 4, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1655 in the degree row witness data. -/
noncomputable def m1655 : CheckedMaskMove where
  level := 4
  source := 5383
  destination := 922
  witness := ⟨#[0, 2, 4, 5, 1, 3], #[0, 4, 1, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1656 in the degree row witness data. -/
noncomputable def m1656 : CheckedMaskMove where
  level := 4
  source := 5383
  destination := 922
  witness := ⟨#[0, 2, 5, 4, 1, 3], #[0, 4, 1, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1657 in the degree row witness data. -/
noncomputable def m1657 : CheckedMaskMove where
  level := 4
  source := 5391
  destination := 923
  witness := ⟨#[0, 2, 4, 5, 1, 3], #[0, 4, 1, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1658 in the degree row witness data. -/
noncomputable def m1658 : CheckedMaskMove where
  level := 4
  source := 5391
  destination := 923
  witness := ⟨#[0, 2, 5, 4, 1, 3], #[0, 4, 1, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1659 in the degree row witness data. -/
noncomputable def m1659 : CheckedMaskMove where
  level := 4
  source := 9479
  destination := 922
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1660 in the degree row witness data. -/
noncomputable def m1660 : CheckedMaskMove where
  level := 4
  source := 9479
  destination := 922
  witness := ⟨#[0, 5, 2, 4, 3, 1], #[0, 5, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1661 in the degree row witness data. -/
noncomputable def m1661 : CheckedMaskMove where
  level := 4
  source := 9487
  destination := 926
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1662 in the degree row witness data. -/
noncomputable def m1662 : CheckedMaskMove where
  level := 4
  source := 9487
  destination := 926
  witness := ⟨#[0, 4, 3, 5, 2, 1], #[0, 5, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1663 in the degree row witness data. -/
noncomputable def m1663 : CheckedMaskMove where
  level := 4
  source := 9487
  destination := 926
  witness := ⟨#[0, 5, 2, 4, 3, 1], #[0, 5, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1664 in the degree row witness data. -/
noncomputable def m1664 : CheckedMaskMove where
  level := 4
  source := 9487
  destination := 926
  witness := ⟨#[0, 5, 3, 4, 2, 1], #[0, 5, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1665 in the degree row witness data. -/
noncomputable def m1665 : CheckedMaskMove where
  level := 4
  source := 13575
  destination := 1884
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1666 in the degree row witness data. -/
noncomputable def m1666 : CheckedMaskMove where
  level := 4
  source := 13575
  destination := 1884
  witness := ⟨#[0, 5, 4, 3, 2, 1], #[0, 5, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1667 in the degree row witness data. -/
noncomputable def m1667 : CheckedMaskMove where
  level := 4
  source := 13575
  destination := 1884
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1668 in the degree row witness data. -/
noncomputable def m1668 : CheckedMaskMove where
  level := 4
  source := 13575
  destination := 1884
  witness := ⟨#[3, 2, 1, 0, 5, 4], #[3, 2, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1669 in the degree row witness data. -/
noncomputable def m1669 : CheckedMaskMove where
  level := 4
  source := 13583
  destination := 1885
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1670 in the degree row witness data. -/
noncomputable def m1670 : CheckedMaskMove where
  level := 3
  source := 303
  destination := 207
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1671 in the degree row witness data. -/
noncomputable def m1671 : CheckedMaskMove where
  level := 3
  source := 803
  destination := 220
  witness := ⟨#[2, 1, 3, 4, 0], #[4, 1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1672 in the degree row witness data. -/
noncomputable def m1672 : CheckedMaskMove where
  level := 4
  source := 1347
  destination := 122
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1673 in the degree row witness data. -/
noncomputable def m1673 : CheckedMaskMove where
  level := 4
  source := 1347
  destination := 122
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1674 in the degree row witness data. -/
noncomputable def m1674 : CheckedMaskMove where
  level := 4
  source := 1351
  destination := 694
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1675 in the degree row witness data. -/
noncomputable def m1675 : CheckedMaskMove where
  level := 4
  source := 1355
  destination := 633
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1676 in the degree row witness data. -/
noncomputable def m1676 : CheckedMaskMove where
  level := 4
  source := 1355
  destination := 633
  witness := ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1677 in the degree row witness data. -/
noncomputable def m1677 : CheckedMaskMove where
  level := 4
  source := 1355
  destination := 633
  witness := ⟨#[1, 0, 3, 4, 2, 5], #[1, 0, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1678 in the degree row witness data. -/
noncomputable def m1678 : CheckedMaskMove where
  level := 4
  source := 1359
  destination := 761
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1679 in the degree row witness data. -/
noncomputable def m1679 : CheckedMaskMove where
  level := 4
  source := 1359
  destination := 761
  witness := ⟨#[1, 0, 3, 4, 2, 5], #[1, 0, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1680 in the degree row witness data. -/
noncomputable def m1680 : CheckedMaskMove where
  level := 4
  source := 5443
  destination := 700
  witness := ⟨#[3, 0, 2, 4, 1, 5], #[1, 4, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1681 in the degree row witness data. -/
noncomputable def m1681 : CheckedMaskMove where
  level := 4
  source := 5443
  destination := 700
  witness := ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1682 in the degree row witness data. -/
noncomputable def m1682 : CheckedMaskMove where
  level := 4
  source := 5447
  destination := 1749
  witness := ⟨#[1, 0, 4, 3, 2, 5], #[1, 0, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1683 in the degree row witness data. -/
noncomputable def m1683 : CheckedMaskMove where
  level := 4
  source := 5447
  destination := 1749
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1684 in the degree row witness data. -/
noncomputable def m1684 : CheckedMaskMove where
  level := 4
  source := 5451
  destination := 762
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1685 in the degree row witness data. -/
noncomputable def m1685 : CheckedMaskMove where
  level := 4
  source := 5455
  destination := 1781
  witness := ⟨#[1, 0, 4, 3, 2, 5], #[1, 0, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1686 in the degree row witness data. -/
noncomputable def m1686 : CheckedMaskMove where
  level := 4
  source := 9427
  destination := 1884
  witness := ⟨#[3, 0, 2, 5, 4, 1], #[1, 5, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1687 in the degree row witness data. -/
noncomputable def m1687 : CheckedMaskMove where
  level := 4
  source := 9539
  destination := 760
  witness := ⟨#[4, 1, 0, 2, 5, 3], #[2, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1688 in the degree row witness data. -/
noncomputable def m1688 : CheckedMaskMove where
  level := 4
  source := 9539
  destination := 760
  witness := ⟨#[4, 1, 0, 3, 5, 2], #[2, 1, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1689 in the degree row witness data. -/
noncomputable def m1689 : CheckedMaskMove where
  level := 4
  source := 9543
  destination := 1780
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1690 in the degree row witness data. -/
noncomputable def m1690 : CheckedMaskMove where
  level := 4
  source := 9543
  destination := 1780
  witness := ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1691 in the degree row witness data. -/
noncomputable def m1691 : CheckedMaskMove where
  level := 4
  source := 9547
  destination := 5907
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1692 in the degree row witness data. -/
noncomputable def m1692 : CheckedMaskMove where
  level := 4
  source := 9547
  destination := 5907
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1693 in the degree row witness data. -/
noncomputable def m1693 : CheckedMaskMove where
  level := 4
  source := 9547
  destination := 5907
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1694 in the degree row witness data. -/
noncomputable def m1694 : CheckedMaskMove where
  level := 4
  source := 9547
  destination := 5907
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1695 in the degree row witness data. -/
noncomputable def m1695 : CheckedMaskMove where
  level := 4
  source := 9547
  destination := 5907
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1696 in the degree row witness data. -/
noncomputable def m1696 : CheckedMaskMove where
  level := 4
  source := 9551
  destination := 5911
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1697 in the degree row witness data. -/
noncomputable def m1697 : CheckedMaskMove where
  level := 4
  source := 9551
  destination := 5911
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1698 in the degree row witness data. -/
noncomputable def m1698 : CheckedMaskMove where
  level := 4
  source := 9551
  destination := 5911
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1699 in the degree row witness data. -/
noncomputable def m1699 : CheckedMaskMove where
  level := 4
  source := 9551
  destination := 5911
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1700 in the degree row witness data. -/
noncomputable def m1700 : CheckedMaskMove where
  level := 4
  source := 13635
  destination := 1881
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1701 in the degree row witness data. -/
noncomputable def m1701 : CheckedMaskMove where
  level := 4
  source := 13635
  destination := 1881
  witness := ⟨#[4, 0, 2, 1, 3, 5], #[1, 3, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1702 in the degree row witness data. -/
noncomputable def m1702 : CheckedMaskMove where
  level := 4
  source := 13639
  destination := 1885
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1703 in the degree row witness data. -/
noncomputable def m1703 : CheckedMaskMove where
  level := 4
  source := 13643
  destination := 5941
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1704 in the degree row witness data. -/
noncomputable def m1704 : CheckedMaskMove where
  level := 4
  source := 13643
  destination := 5941
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1705 in the degree row witness data. -/
noncomputable def m1705 : CheckedMaskMove where
  level := 4
  source := 13643
  destination := 5941
  witness := ⟨#[3, 0, 4, 1, 2, 5], #[1, 3, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1706 in the degree row witness data. -/
noncomputable def m1706 : CheckedMaskMove where
  level := 4
  source := 13647
  destination := 5943
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1707 in the degree row witness data. -/
noncomputable def m1707 : CheckedMaskMove where
  level := 4
  source := 13647
  destination := 5943
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1708 in the degree row witness data. -/
noncomputable def m1708 : CheckedMaskMove where
  level := 4
  source := 1795
  destination := 122
  witness := ⟨#[2, 1, 0, 4, 5, 3], #[2, 1, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1709 in the degree row witness data. -/
noncomputable def m1709 : CheckedMaskMove where
  level := 4
  source := 1795
  destination := 122
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1710 in the degree row witness data. -/
noncomputable def m1710 : CheckedMaskMove where
  level := 4
  source := 1799
  destination := 694
  witness := ⟨#[2, 1, 0, 3, 5, 4], #[2, 1, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1711 in the degree row witness data. -/
noncomputable def m1711 : CheckedMaskMove where
  level := 4
  source := 1803
  destination := 694
  witness := ⟨#[2, 1, 0, 5, 3, 4], #[2, 1, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1712 in the degree row witness data. -/
noncomputable def m1712 : CheckedMaskMove where
  level := 4
  source := 1807
  destination := 923
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1713 in the degree row witness data. -/
noncomputable def m1713 : CheckedMaskMove where
  level := 4
  source := 1807
  destination := 923
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1714 in the degree row witness data. -/
noncomputable def m1714 : CheckedMaskMove where
  level := 4
  source := 5891
  destination := 760
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1715 in the degree row witness data. -/
noncomputable def m1715 : CheckedMaskMove where
  level := 4
  source := 5891
  destination := 760
  witness := ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1716 in the degree row witness data. -/
noncomputable def m1716 : CheckedMaskMove where
  level := 4
  source := 5895
  destination := 1780
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1717 in the degree row witness data. -/
noncomputable def m1717 : CheckedMaskMove where
  level := 4
  source := 5895
  destination := 1780
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1718 in the degree row witness data. -/
noncomputable def m1718 : CheckedMaskMove where
  level := 4
  source := 5899
  destination := 1780
  witness := ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1719 in the degree row witness data. -/
noncomputable def m1719 : CheckedMaskMove where
  level := 4
  source := 5899
  destination := 1780
  witness := ⟨#[3, 0, 2, 4, 1, 5], #[1, 4, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1720 in the degree row witness data. -/
noncomputable def m1720 : CheckedMaskMove where
  level := 4
  source := 5903
  destination := 5873
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1721 in the degree row witness data. -/
noncomputable def m1721 : CheckedMaskMove where
  level := 4
  source := 5903
  destination := 5873
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1722 in the degree row witness data. -/
noncomputable def m1722 : CheckedMaskMove where
  level := 4
  source := 5903
  destination := 5873
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1723 in the degree row witness data. -/
noncomputable def m1723 : CheckedMaskMove where
  level := 4
  source := 5903
  destination := 5873
  witness := ⟨#[1, 0, 3, 4, 2, 5], #[1, 0, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1724 in the degree row witness data. -/
noncomputable def m1724 : CheckedMaskMove where
  level := 4
  source := 5903
  destination := 5873
  witness := ⟨#[1, 0, 4, 3, 2, 5], #[1, 0, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1725 in the degree row witness data. -/
noncomputable def m1725 : CheckedMaskMove where
  level := 4
  source := 9875
  destination := 1884
  witness := ⟨#[3, 2, 0, 5, 4, 1], #[2, 5, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1726 in the degree row witness data. -/
noncomputable def m1726 : CheckedMaskMove where
  level := 4
  source := 9987
  destination := 700
  witness := ⟨#[3, 2, 0, 4, 5, 1], #[2, 5, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1727 in the degree row witness data. -/
noncomputable def m1727 : CheckedMaskMove where
  level := 4
  source := 9987
  destination := 700
  witness := ⟨#[4, 1, 0, 3, 5, 2], #[2, 1, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1728 in the degree row witness data. -/
noncomputable def m1728 : CheckedMaskMove where
  level := 4
  source := 9991
  destination := 1749
  witness := ⟨#[1, 4, 0, 3, 5, 2], #[2, 0, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1729 in the degree row witness data. -/
noncomputable def m1729 : CheckedMaskMove where
  level := 4
  source := 9995
  destination := 1881
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1730 in the degree row witness data. -/
noncomputable def m1730 : CheckedMaskMove where
  level := 4
  source := 9995
  destination := 1881
  witness := ⟨#[1, 3, 0, 4, 5, 2], #[2, 0, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1731 in the degree row witness data. -/
noncomputable def m1731 : CheckedMaskMove where
  level := 4
  source := 9999
  destination := 1885
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1732 in the degree row witness data. -/
noncomputable def m1732 : CheckedMaskMove where
  level := 4
  source := 14083
  destination := 1881
  witness := ⟨#[3, 2, 1, 0, 5, 4], #[3, 2, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1733 in the degree row witness data. -/
noncomputable def m1733 : CheckedMaskMove where
  level := 4
  source := 14083
  destination := 1881
  witness := ⟨#[4, 2, 0, 1, 5, 3], #[2, 3, 1, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1734 in the degree row witness data. -/
noncomputable def m1734 : CheckedMaskMove where
  level := 4
  source := 14087
  destination := 1885
  witness := ⟨#[3, 2, 1, 0, 5, 4], #[3, 2, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1735 in the degree row witness data. -/
noncomputable def m1735 : CheckedMaskMove where
  level := 4
  source := 14091
  destination := 5948
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1736 in the degree row witness data. -/
noncomputable def m1736 : CheckedMaskMove where
  level := 4
  source := 14091
  destination := 5948
  witness := ⟨#[0, 5, 4, 2, 3, 1], #[0, 5, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1737 in the degree row witness data. -/
noncomputable def m1737 : CheckedMaskMove where
  level := 4
  source := 14091
  destination := 5948
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1738 in the degree row witness data. -/
noncomputable def m1738 : CheckedMaskMove where
  level := 4
  source := 14095
  destination := 5950
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1739 in the degree row witness data. -/
noncomputable def m1739 : CheckedMaskMove where
  level := 4
  source := 14095
  destination := 5950
  witness := ⟨#[0, 5, 4, 2, 3, 1], #[0, 5, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1740 in the degree row witness data. -/
noncomputable def m1740 : CheckedMaskMove where
  level := 4
  source := 14095
  destination := 5950
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1741 in the degree row witness data. -/
noncomputable def m1741 : CheckedMaskMove where
  level := 3
  source := 483
  destination := 126
  witness := ⟨#[3, 1, 0, 4, 2], #[2, 1, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1742 in the degree row witness data. -/
noncomputable def m1742 : CheckedMaskMove where
  level := 3
  source := 999
  destination := 495
  witness := ⟨#[4, 1, 2, 0, 3], #[3, 1, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1743 in the degree row witness data. -/
noncomputable def m1743 : CheckedMaskMove where
  level := 3
  source := 999
  destination := 495
  witness := ⟨#[4, 2, 1, 0, 3], #[3, 2, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1744 in the degree row witness data. -/
noncomputable def m1744 : CheckedMaskMove where
  level := 4
  source := 1747
  destination := 954
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1745 in the degree row witness data. -/
noncomputable def m1745 : CheckedMaskMove where
  level := 4
  source := 1747
  destination := 954
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1746 in the degree row witness data. -/
noncomputable def m1746 : CheckedMaskMove where
  level := 4
  source := 1859
  destination := 246
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1747 in the degree row witness data. -/
noncomputable def m1747 : CheckedMaskMove where
  level := 4
  source := 1859
  destination := 246
  witness := ⟨#[2, 1, 0, 3, 5, 4], #[2, 1, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1748 in the degree row witness data. -/
noncomputable def m1748 : CheckedMaskMove where
  level := 4
  source := 1859
  destination := 246
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1749 in the degree row witness data. -/
noncomputable def m1749 : CheckedMaskMove where
  level := 4
  source := 1859
  destination := 246
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1750 in the degree row witness data. -/
noncomputable def m1750 : CheckedMaskMove where
  level := 4
  source := 1863
  destination := 758
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1751 in the degree row witness data. -/
noncomputable def m1751 : CheckedMaskMove where
  level := 4
  source := 1863
  destination := 758
  witness := ⟨#[2, 1, 0, 3, 5, 4], #[2, 1, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1752 in the degree row witness data. -/
noncomputable def m1752 : CheckedMaskMove where
  level := 4
  source := 1867
  destination := 762
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1753 in the degree row witness data. -/
noncomputable def m1753 : CheckedMaskMove where
  level := 4
  source := 1871
  destination := 1781
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1754 in the degree row witness data. -/
noncomputable def m1754 : CheckedMaskMove where
  level := 4
  source := 5843
  destination := 1788
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1755 in the degree row witness data. -/
noncomputable def m1755 : CheckedMaskMove where
  level := 4
  source := 5843
  destination := 1788
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1756 in the degree row witness data. -/
noncomputable def m1756 : CheckedMaskMove where
  level := 4
  source := 5955
  destination := 762
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1757 in the degree row witness data. -/
noncomputable def m1757 : CheckedMaskMove where
  level := 4
  source := 5959
  destination := 1781
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1758 in the degree row witness data. -/
noncomputable def m1758 : CheckedMaskMove where
  level := 4
  source := 5963
  destination := 1788
  witness := ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1759 in the degree row witness data. -/
noncomputable def m1759 : CheckedMaskMove where
  level := 4
  source := 5963
  destination := 1788
  witness := ⟨#[3, 0, 2, 4, 1, 5], #[1, 4, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1760 in the degree row witness data. -/
noncomputable def m1760 : CheckedMaskMove where
  level := 4
  source := 5963
  destination := 1788
  witness := ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1761 in the degree row witness data. -/
noncomputable def m1761 : CheckedMaskMove where
  level := 4
  source := 5963
  destination := 1788
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1762 in the degree row witness data. -/
noncomputable def m1762 : CheckedMaskMove where
  level := 4
  source := 5967
  destination := 5875
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1763 in the degree row witness data. -/
noncomputable def m1763 : CheckedMaskMove where
  level := 4
  source := 5967
  destination := 5875
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1764 in the degree row witness data. -/
noncomputable def m1764 : CheckedMaskMove where
  level := 4
  source := 9939
  destination := 2012
  witness := ⟨#[4, 1, 0, 3, 5, 2], #[2, 1, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1765 in the degree row witness data. -/
noncomputable def m1765 : CheckedMaskMove where
  level := 4
  source := 9991
  destination := 1749
  witness := ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1766 in the degree row witness data. -/
noncomputable def m1766 : CheckedMaskMove where
  level := 4
  source := 10051
  destination := 762
  witness := ⟨#[4, 1, 0, 2, 5, 3], #[2, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1767 in the degree row witness data. -/
noncomputable def m1767 : CheckedMaskMove where
  level := 4
  source := 10055
  destination := 1781
  witness := ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1768 in the degree row witness data. -/
noncomputable def m1768 : CheckedMaskMove where
  level := 4
  source := 10059
  destination := 5941
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1769 in the degree row witness data. -/
noncomputable def m1769 : CheckedMaskMove where
  level := 4
  source := 10059
  destination := 5941
  witness := ⟨#[1, 2, 0, 3, 5, 4], #[2, 0, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1770 in the degree row witness data. -/
noncomputable def m1770 : CheckedMaskMove where
  level := 4
  source := 10059
  destination := 5941
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1771 in the degree row witness data. -/
noncomputable def m1771 : CheckedMaskMove where
  level := 4
  source := 10059
  destination := 5941
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1772 in the degree row witness data. -/
noncomputable def m1772 : CheckedMaskMove where
  level := 4
  source := 10063
  destination := 5943
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1773 in the degree row witness data. -/
noncomputable def m1773 : CheckedMaskMove where
  level := 4
  source := 10063
  destination := 5943
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1774 in the degree row witness data. -/
noncomputable def m1774 : CheckedMaskMove where
  level := 4
  source := 14147
  destination := 1883
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1775 in the degree row witness data. -/
noncomputable def m1775 : CheckedMaskMove where
  level := 4
  source := 14147
  destination := 1883
  witness := ⟨#[3, 2, 1, 0, 5, 4], #[3, 2, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1776 in the degree row witness data. -/
noncomputable def m1776 : CheckedMaskMove where
  level := 4
  source := 14151
  destination := 1887
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1777 in the degree row witness data. -/
noncomputable def m1777 : CheckedMaskMove where
  level := 4
  source := 14151
  destination := 1887
  witness := ⟨#[3, 2, 1, 0, 5, 4], #[3, 2, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1778 in the degree row witness data. -/
noncomputable def m1778 : CheckedMaskMove where
  level := 4
  source := 14155
  destination := 5949
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1779 in the degree row witness data. -/
noncomputable def m1779 : CheckedMaskMove where
  level := 4
  source := 14155
  destination := 5949
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1780 in the degree row witness data. -/
noncomputable def m1780 : CheckedMaskMove where
  level := 4
  source := 14159
  destination := 5951
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1781 in the degree row witness data. -/
noncomputable def m1781 : CheckedMaskMove where
  level := 4
  source := 14159
  destination := 5951
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1782 in the degree row witness data. -/
noncomputable def m1782 : CheckedMaskMove where
  level := 4
  source := 843
  destination := 693
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1783 in the degree row witness data. -/
noncomputable def m1783 : CheckedMaskMove where
  level := 4
  source := 843
  destination := 693
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1784 in the degree row witness data. -/
noncomputable def m1784 : CheckedMaskMove where
  level := 4
  source := 1863
  destination := 758
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1785 in the degree row witness data. -/
noncomputable def m1785 : CheckedMaskMove where
  level := 4
  source := 1863
  destination := 758
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1786 in the degree row witness data. -/
noncomputable def m1786 : CheckedMaskMove where
  level := 4
  source := 2635
  destination := 693
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1787 in the degree row witness data. -/
noncomputable def m1787 : CheckedMaskMove where
  level := 4
  source := 2635
  destination := 693
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1788 in the degree row witness data. -/
noncomputable def m1788 : CheckedMaskMove where
  level := 4
  source := 2651
  destination := 701
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1789 in the degree row witness data. -/
noncomputable def m1789 : CheckedMaskMove where
  level := 4
  source := 5967
  destination := 5875
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1790 in the degree row witness data. -/
noncomputable def m1790 : CheckedMaskMove where
  level := 4
  source := 5967
  destination := 5875
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1791 in the degree row witness data. -/
noncomputable def m1791 : CheckedMaskMove where
  level := 4
  source := 9035
  destination := 762
  witness := ⟨#[0, 2, 4, 1, 5, 3], #[0, 3, 1, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1792 in the degree row witness data. -/
noncomputable def m1792 : CheckedMaskMove where
  level := 4
  source := 10827
  destination := 762
  witness := ⟨#[0, 4, 2, 1, 5, 3], #[0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1793 in the degree row witness data. -/
noncomputable def m1793 : CheckedMaskMove where
  level := 4
  source := 10843
  destination := 766
  witness := ⟨#[0, 4, 2, 1, 5, 3], #[0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1794 in the degree row witness data. -/
noncomputable def m1794 : CheckedMaskMove where
  level := 4
  source := 10843
  destination := 766
  witness := ⟨#[0, 4, 3, 1, 5, 2], #[0, 3, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1795 in the degree row witness data. -/
noncomputable def m1795 : CheckedMaskMove where
  level := 4
  source := 17227
  destination := 1884
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1796 in the degree row witness data. -/
noncomputable def m1796 : CheckedMaskMove where
  level := 4
  source := 17227
  destination := 1884
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1797 in the degree row witness data. -/
noncomputable def m1797 : CheckedMaskMove where
  level := 4
  source := 17227
  destination := 1884
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1798 in the degree row witness data. -/
noncomputable def m1798 : CheckedMaskMove where
  level := 4
  source := 17227
  destination := 1884
  witness := ⟨#[3, 0, 2, 4, 1, 5], #[1, 4, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1799 in the degree row witness data. -/
noncomputable def m1799 : CheckedMaskMove where
  level := 4
  source := 19019
  destination := 1884
  witness := ⟨#[0, 4, 3, 2, 5, 1], #[0, 5, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1800 in the degree row witness data. -/
noncomputable def m1800 : CheckedMaskMove where
  level := 4
  source := 19019
  destination := 1884
  witness := ⟨#[0, 5, 3, 1, 4, 2], #[0, 3, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1801 in the degree row witness data. -/
noncomputable def m1801 : CheckedMaskMove where
  level := 4
  source := 19019
  destination := 1884
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1802 in the degree row witness data. -/
noncomputable def m1802 : CheckedMaskMove where
  level := 4
  source := 19019
  destination := 1884
  witness := ⟨#[3, 2, 0, 4, 1, 5], #[2, 4, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1803 in the degree row witness data. -/
noncomputable def m1803 : CheckedMaskMove where
  level := 4
  source := 19035
  destination := 1885
  witness := ⟨#[0, 4, 3, 2, 5, 1], #[0, 5, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1804 in the degree row witness data. -/
noncomputable def m1804 : CheckedMaskMove where
  level := 4
  source := 19275
  destination := 2012
  witness := ⟨#[4, 1, 0, 5, 2, 3], #[2, 1, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1805 in the degree row witness data. -/
noncomputable def m1805 : CheckedMaskMove where
  level := 4
  source := 25419
  destination := 1916
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1806 in the degree row witness data. -/
noncomputable def m1806 : CheckedMaskMove where
  level := 4
  source := 25419
  destination := 1916
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1807 in the degree row witness data. -/
noncomputable def m1807 : CheckedMaskMove where
  level := 4
  source := 27211
  destination := 1916
  witness := ⟨#[0, 4, 3, 2, 5, 1], #[0, 5, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1808 in the degree row witness data. -/
noncomputable def m1808 : CheckedMaskMove where
  level := 4
  source := 27211
  destination := 1916
  witness := ⟨#[0, 5, 3, 1, 4, 2], #[0, 3, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1809 in the degree row witness data. -/
noncomputable def m1809 : CheckedMaskMove where
  level := 4
  source := 27227
  destination := 1917
  witness := ⟨#[0, 4, 3, 2, 5, 1], #[0, 5, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1810 in the degree row witness data. -/
noncomputable def m1810 : CheckedMaskMove where
  level := 4
  source := 27467
  destination := 2014
  witness := ⟨#[1, 4, 3, 2, 5, 0], #[5, 0, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1811 in the degree row witness data. -/
noncomputable def m1811 : CheckedMaskMove where
  level := 5
  source := 10923
  destination := 6579
  witness := ⟨#[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1812 in the degree row witness data. -/
noncomputable def m1812 : CheckedMaskMove where
  level := 5
  source := 11403
  destination := 2922
  witness := ⟨#[2, 0, 1, 4, 3, 5, 6], #[1, 2, 0, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1813 in the degree row witness data. -/
noncomputable def m1813 : CheckedMaskMove where
  level := 5
  source := 11403
  destination := 2922
  witness := ⟨#[2, 1, 0, 4, 3, 6, 5], #[2, 1, 0, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1814 in the degree row witness data. -/
noncomputable def m1814 : CheckedMaskMove where
  level := 5
  source := 11419
  destination := 6827
  witness := ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1815 in the degree row witness data. -/
noncomputable def m1815 : CheckedMaskMove where
  level := 5
  source := 76459
  destination := 6652
  witness := ⟨#[0, 4, 3, 1, 5, 2, 6], #[0, 3, 5, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1816 in the degree row witness data. -/
noncomputable def m1816 : CheckedMaskMove where
  level := 5
  source := 76939
  destination := 39525
  witness := ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1817 in the degree row witness data. -/
noncomputable def m1817 : CheckedMaskMove where
  level := 5
  source := 76939
  destination := 39525
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1818 in the degree row witness data. -/
noncomputable def m1818 : CheckedMaskMove where
  level := 5
  source := 76955
  destination := 39533
  witness := ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1819 in the degree row witness data. -/
noncomputable def m1819 : CheckedMaskMove where
  level := 5
  source := 76955
  destination := 39533
  witness := ⟨#[0, 1, 4, 2, 6, 3, 5], #[0, 1, 3, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1820 in the degree row witness data. -/
noncomputable def m1820 : CheckedMaskMove where
  level := 5
  source := 141995
  destination := 7100
  witness := ⟨#[0, 4, 3, 1, 6, 2, 5], #[0, 3, 5, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1821 in the degree row witness data. -/
noncomputable def m1821 : CheckedMaskMove where
  level := 5
  source := 142475
  destination := 39525
  witness := ⟨#[0, 3, 1, 2, 6, 5, 4], #[0, 2, 3, 1, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1822 in the degree row witness data. -/
noncomputable def m1822 : CheckedMaskMove where
  level := 5
  source := 142475
  destination := 39525
  witness := ⟨#[1, 2, 0, 3, 5, 6, 4], #[2, 0, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1823 in the degree row witness data. -/
noncomputable def m1823 : CheckedMaskMove where
  level := 5
  source := 142491
  destination := 39541
  witness := ⟨#[0, 3, 1, 2, 6, 5, 4], #[0, 2, 3, 1, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1824 in the degree row witness data. -/
noncomputable def m1824 : CheckedMaskMove where
  level := 5
  source := 207531
  destination := 7164
  witness := ⟨#[0, 4, 3, 1, 6, 2, 5], #[0, 3, 5, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1825 in the degree row witness data. -/
noncomputable def m1825 : CheckedMaskMove where
  level := 5
  source := 208011
  destination := 41958
  witness := ⟨#[0, 2, 3, 1, 6, 4, 5], #[0, 3, 1, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1826 in the degree row witness data. -/
noncomputable def m1826 : CheckedMaskMove where
  level := 5
  source := 208011
  destination := 41958
  witness := ⟨#[0, 3, 2, 1, 6, 5, 4], #[0, 3, 2, 1, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1827 in the degree row witness data. -/
noncomputable def m1827 : CheckedMaskMove where
  level := 5
  source := 208027
  destination := 41966
  witness := ⟨#[0, 2, 3, 1, 6, 4, 5], #[0, 3, 1, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1828 in the degree row witness data. -/
noncomputable def m1828 : CheckedMaskMove where
  level := 5
  source := 208027
  destination := 41966
  witness := ⟨#[0, 2, 4, 1, 6, 3, 5], #[0, 3, 1, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1829 in the degree row witness data. -/
noncomputable def m1829 : CheckedMaskMove where
  level := 5
  source := 273067
  destination := 7100
  witness := ⟨#[0, 4, 3, 2, 5, 1, 6], #[0, 5, 3, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1830 in the degree row witness data. -/
noncomputable def m1830 : CheckedMaskMove where
  level := 5
  source := 273547
  destination := 7092
  witness := ⟨#[3, 0, 1, 5, 2, 4, 6], #[1, 2, 4, 0, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1831 in the degree row witness data. -/
noncomputable def m1831 : CheckedMaskMove where
  level := 5
  source := 273563
  destination := 39666
  witness := ⟨#[2, 0, 1, 5, 4, 3, 6], #[1, 2, 0, 5, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1832 in the degree row witness data. -/
noncomputable def m1832 : CheckedMaskMove where
  level := 5
  source := 338603
  destination := 7164
  witness := ⟨#[0, 4, 3, 2, 5, 1, 6], #[0, 5, 3, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1833 in the degree row witness data. -/
noncomputable def m1833 : CheckedMaskMove where
  level := 5
  source := 339083
  destination := 43892
  witness := ⟨#[3, 0, 2, 5, 4, 1, 6], #[1, 5, 2, 0, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1834 in the degree row witness data. -/
noncomputable def m1834 : CheckedMaskMove where
  level := 5
  source := 339099
  destination := 44010
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1835 in the degree row witness data. -/
noncomputable def m1835 : CheckedMaskMove where
  level := 5
  source := 404139
  destination := 15804
  witness := ⟨#[0, 4, 3, 2, 6, 1, 5], #[0, 5, 3, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1836 in the degree row witness data. -/
noncomputable def m1836 : CheckedMaskMove where
  level := 5
  source := 404619
  destination := 48692
  witness := ⟨#[0, 3, 5, 2, 6, 1, 4], #[0, 5, 3, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1837 in the degree row witness data. -/
noncomputable def m1837 : CheckedMaskMove where
  level := 5
  source := 404619
  destination := 48692
  witness := ⟨#[5, 2, 0, 3, 1, 6, 4], #[2, 4, 1, 3, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1838 in the degree row witness data. -/
noncomputable def m1838 : CheckedMaskMove where
  level := 5
  source := 404635
  destination := 48693
  witness := ⟨#[0, 3, 5, 2, 6, 1, 4], #[0, 5, 3, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1839 in the degree row witness data. -/
noncomputable def m1839 : CheckedMaskMove where
  level := 5
  source := 469675
  destination := 15868
  witness := ⟨#[0, 4, 3, 2, 6, 1, 5], #[0, 5, 3, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1840 in the degree row witness data. -/
noncomputable def m1840 : CheckedMaskMove where
  level := 5
  source := 470155
  destination := 48756
  witness := ⟨#[0, 3, 5, 2, 6, 1, 4], #[0, 5, 3, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1841 in the degree row witness data. -/
noncomputable def m1841 : CheckedMaskMove where
  level := 5
  source := 470171
  destination := 48757
  witness := ⟨#[0, 3, 5, 2, 6, 1, 4], #[0, 5, 3, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1842 in the degree row witness data. -/
noncomputable def m1842 : CheckedMaskMove where
  level := 5
  source := 535211
  destination := 40562
  witness := ⟨#[2, 1, 0, 5, 3, 6, 4], #[2, 1, 0, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1843 in the degree row witness data. -/
noncomputable def m1843 : CheckedMaskMove where
  level := 5
  source := 535691
  destination := 7092
  witness := ⟨#[3, 1, 0, 5, 2, 6, 4], #[2, 1, 4, 0, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1844 in the degree row witness data. -/
noncomputable def m1844 : CheckedMaskMove where
  level := 5
  source := 535707
  destination := 44341
  witness := ⟨#[0, 3, 1, 4, 5, 6, 2], #[0, 2, 6, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1845 in the degree row witness data. -/
noncomputable def m1845 : CheckedMaskMove where
  level := 5
  source := 600747
  destination := 59004
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1846 in the degree row witness data. -/
noncomputable def m1846 : CheckedMaskMove where
  level := 5
  source := 601227
  destination := 48692
  witness := ⟨#[0, 5, 3, 2, 6, 4, 1], #[0, 6, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1847 in the degree row witness data. -/
noncomputable def m1847 : CheckedMaskMove where
  level := 5
  source := 601227
  destination := 48692
  witness := ⟨#[5, 0, 2, 3, 1, 4, 6], #[1, 4, 2, 3, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1848 in the degree row witness data. -/
noncomputable def m1848 : CheckedMaskMove where
  level := 5
  source := 601243
  destination := 48700
  witness := ⟨#[0, 5, 3, 2, 6, 4, 1], #[0, 6, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1849 in the degree row witness data. -/
noncomputable def m1849 : CheckedMaskMove where
  level := 5
  source := 601243
  destination := 48700
  witness := ⟨#[0, 5, 4, 2, 6, 3, 1], #[0, 6, 3, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1850 in the degree row witness data. -/
noncomputable def m1850 : CheckedMaskMove where
  level := 5
  source := 666283
  destination := 48820
  witness := ⟨#[3, 1, 0, 5, 4, 6, 2], #[2, 1, 6, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1851 in the degree row witness data. -/
noncomputable def m1851 : CheckedMaskMove where
  level := 5
  source := 666763
  destination := 43892
  witness := ⟨#[3, 2, 0, 5, 4, 6, 1], #[2, 6, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1852 in the degree row witness data. -/
noncomputable def m1852 : CheckedMaskMove where
  level := 5
  source := 666779
  destination := 44474
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1853 in the degree row witness data. -/
noncomputable def m1853 : CheckedMaskMove where
  level := 5
  source := 731819
  destination := 59132
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1854 in the degree row witness data. -/
noncomputable def m1854 : CheckedMaskMove where
  level := 5
  source := 732299
  destination := 48756
  witness := ⟨#[0, 5, 3, 2, 6, 4, 1], #[0, 6, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1855 in the degree row witness data. -/
noncomputable def m1855 : CheckedMaskMove where
  level := 5
  source := 732315
  destination := 48764
  witness := ⟨#[0, 5, 3, 2, 6, 4, 1], #[0, 6, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1856 in the degree row witness data. -/
noncomputable def m1856 : CheckedMaskMove where
  level := 5
  source := 732315
  destination := 48764
  witness := ⟨#[0, 5, 4, 2, 6, 3, 1], #[0, 6, 3, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1857 in the degree row witness data. -/
noncomputable def m1857 : CheckedMaskMove where
  level := 5
  source := 797355
  destination := 48820
  witness := ⟨#[3, 1, 0, 6, 2, 5, 4], #[2, 1, 4, 0, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1858 in the degree row witness data. -/
noncomputable def m1858 : CheckedMaskMove where
  level := 5
  source := 797835
  destination := 15796
  witness := ⟨#[3, 0, 1, 6, 2, 4, 5], #[1, 2, 4, 0, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1859 in the degree row witness data. -/
noncomputable def m1859 : CheckedMaskMove where
  level := 5
  source := 797835
  destination := 15796
  witness := ⟨#[3, 0, 2, 5, 1, 4, 6], #[1, 4, 2, 0, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1860 in the degree row witness data. -/
noncomputable def m1860 : CheckedMaskMove where
  level := 5
  source := 797835
  destination := 15796
  witness := ⟨#[3, 1, 0, 6, 2, 5, 4], #[2, 1, 4, 0, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1861 in the degree row witness data. -/
noncomputable def m1861 : CheckedMaskMove where
  level := 5
  source := 797835
  destination := 15796
  witness := ⟨#[3, 2, 0, 5, 1, 6, 4], #[2, 4, 1, 0, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1862 in the degree row witness data. -/
noncomputable def m1862 : CheckedMaskMove where
  level := 5
  source := 797851
  destination := 48564
  witness := ⟨#[3, 0, 1, 6, 2, 4, 5], #[1, 2, 4, 0, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1863 in the degree row witness data. -/
noncomputable def m1863 : CheckedMaskMove where
  level := 5
  source := 797851
  destination := 48564
  witness := ⟨#[3, 0, 2, 5, 1, 4, 6], #[1, 4, 2, 0, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1864 in the degree row witness data. -/
noncomputable def m1864 : CheckedMaskMove where
  level := 5
  source := 862891
  destination := 59132
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1865 in the degree row witness data. -/
noncomputable def m1865 : CheckedMaskMove where
  level := 5
  source := 863371
  destination := 48824
  witness := ⟨#[5, 0, 2, 4, 1, 3, 6], #[1, 4, 2, 5, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1866 in the degree row witness data. -/
noncomputable def m1866 : CheckedMaskMove where
  level := 5
  source := 863371
  destination := 48824
  witness := ⟨#[5, 1, 2, 3, 0, 4, 6], #[4, 1, 2, 3, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1867 in the degree row witness data. -/
noncomputable def m1867 : CheckedMaskMove where
  level := 5
  source := 863387
  destination := 114040
  witness := ⟨#[4, 0, 3, 5, 1, 2, 6], #[1, 4, 5, 2, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1868 in the degree row witness data. -/
noncomputable def m1868 : CheckedMaskMove where
  level := 5
  source := 928427
  destination := 61244
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1869 in the degree row witness data. -/
noncomputable def m1869 : CheckedMaskMove where
  level := 5
  source := 928907
  destination := 48824
  witness := ⟨#[5, 2, 0, 4, 1, 6, 3], #[2, 4, 1, 6, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1870 in the degree row witness data. -/
noncomputable def m1870 : CheckedMaskMove where
  level := 5
  source := 928907
  destination := 48824
  witness := ⟨#[5, 2, 1, 3, 0, 6, 4], #[4, 2, 1, 3, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1871 in the degree row witness data. -/
noncomputable def m1871 : CheckedMaskMove where
  level := 5
  source := 928923
  destination := 120444
  witness := ⟨#[0, 6, 4, 2, 5, 3, 1], #[0, 6, 3, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1872 in the degree row witness data. -/
noncomputable def m1872 : CheckedMaskMove where
  level := 5
  source := 928923
  destination := 120444
  witness := ⟨#[0, 6, 5, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1873 in the degree row witness data. -/
noncomputable def m1873 : CheckedMaskMove where
  level := 5
  source := 993963
  destination := 61308
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1874 in the degree row witness data. -/
noncomputable def m1874 : CheckedMaskMove where
  level := 5
  source := 994443
  destination := 120568
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1875 in the degree row witness data. -/
noncomputable def m1875 : CheckedMaskMove where
  level := 5
  source := 994443
  destination := 120568
  witness := ⟨#[0, 6, 5, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1876 in the degree row witness data. -/
noncomputable def m1876 : CheckedMaskMove where
  level := 5
  source := 994443
  destination := 120568
  witness := ⟨#[4, 2, 3, 1, 0, 5, 6], #[4, 3, 1, 2, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1877 in the degree row witness data. -/
noncomputable def m1877 : CheckedMaskMove where
  level := 5
  source := 994443
  destination := 120568
  witness := ⟨#[4, 3, 2, 1, 0, 6, 5], #[4, 3, 2, 1, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1878 in the degree row witness data. -/
noncomputable def m1878 : CheckedMaskMove where
  level := 5
  source := 994459
  destination := 120570
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1879 in the degree row witness data. -/
noncomputable def m1879 : CheckedMaskMove where
  level := 4
  source := 899
  destination := 122
  witness := ⟨#[2, 0, 1, 3, 5, 4], #[1, 2, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1880 in the degree row witness data. -/
noncomputable def m1880 : CheckedMaskMove where
  level := 4
  source := 1355
  destination := 633
  witness := ⟨#[1, 0, 3, 5, 2, 4], #[1, 0, 4, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1881 in the degree row witness data. -/
noncomputable def m1881 : CheckedMaskMove where
  level := 4
  source := 2691
  destination := 122
  witness := ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1882 in the degree row witness data. -/
noncomputable def m1882 : CheckedMaskMove where
  level := 4
  source := 2691
  destination := 122
  witness := ⟨#[2, 1, 0, 5, 3, 4], #[2, 1, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1883 in the degree row witness data. -/
noncomputable def m1883 : CheckedMaskMove where
  level := 4
  source := 2707
  destination := 694
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1884 in the degree row witness data. -/
noncomputable def m1884 : CheckedMaskMove where
  level := 4
  source := 9547
  destination := 5907
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1885 in the degree row witness data. -/
noncomputable def m1885 : CheckedMaskMove where
  level := 4
  source := 10883
  destination := 760
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1886 in the degree row witness data. -/
noncomputable def m1886 : CheckedMaskMove where
  level := 4
  source := 10883
  destination := 760
  witness := ⟨#[4, 0, 1, 3, 5, 2], #[1, 2, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1887 in the degree row witness data. -/
noncomputable def m1887 : CheckedMaskMove where
  level := 4
  source := 10899
  destination := 1780
  witness := ⟨#[3, 0, 1, 4, 5, 2], #[1, 2, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1888 in the degree row witness data. -/
noncomputable def m1888 : CheckedMaskMove where
  level := 4
  source := 10899
  destination := 1780
  witness := ⟨#[3, 0, 2, 4, 5, 1], #[1, 5, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1889 in the degree row witness data. -/
noncomputable def m1889 : CheckedMaskMove where
  level := 4
  source := 17283
  destination := 760
  witness := ⟨#[4, 1, 0, 5, 2, 3], #[2, 1, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1890 in the degree row witness data. -/
noncomputable def m1890 : CheckedMaskMove where
  level := 4
  source := 17283
  destination := 760
  witness := ⟨#[4, 1, 0, 5, 3, 2], #[2, 1, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1891 in the degree row witness data. -/
noncomputable def m1891 : CheckedMaskMove where
  level := 4
  source := 19075
  destination := 700
  witness := ⟨#[3, 2, 0, 5, 1, 4], #[2, 4, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1892 in the degree row witness data. -/
noncomputable def m1892 : CheckedMaskMove where
  level := 4
  source := 19075
  destination := 700
  witness := ⟨#[4, 1, 0, 5, 2, 3], #[2, 1, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1893 in the degree row witness data. -/
noncomputable def m1893 : CheckedMaskMove where
  level := 4
  source := 19091
  destination := 1749
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1894 in the degree row witness data. -/
noncomputable def m1894 : CheckedMaskMove where
  level := 4
  source := 19091
  destination := 1749
  witness := ⟨#[3, 2, 0, 5, 4, 1], #[2, 5, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1895 in the degree row witness data. -/
noncomputable def m1895 : CheckedMaskMove where
  level := 4
  source := 25475
  destination := 1881
  witness := ⟨#[3, 1, 2, 4, 5, 0], #[5, 1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1896 in the degree row witness data. -/
noncomputable def m1896 : CheckedMaskMove where
  level := 4
  source := 25475
  destination := 1881
  witness := ⟨#[4, 0, 2, 3, 5, 1], #[1, 5, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1897 in the degree row witness data. -/
noncomputable def m1897 : CheckedMaskMove where
  level := 4
  source := 27267
  destination := 1881
  witness := ⟨#[3, 2, 1, 5, 4, 0], #[5, 2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1898 in the degree row witness data. -/
noncomputable def m1898 : CheckedMaskMove where
  level := 4
  source := 27267
  destination := 1881
  witness := ⟨#[4, 2, 0, 5, 3, 1], #[2, 5, 1, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1899 in the degree row witness data. -/
noncomputable def m1899 : CheckedMaskMove where
  level := 4
  source := 27283
  destination := 1885
  witness := ⟨#[3, 2, 1, 5, 4, 0], #[5, 2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1900 in the degree row witness data. -/
noncomputable def m1900 : CheckedMaskMove where
  level := 5
  source := 11523
  destination := 498
  witness := ⟨#[2, 0, 1, 3, 5, 4, 6], #[1, 2, 0, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1901 in the degree row witness data. -/
noncomputable def m1901 : CheckedMaskMove where
  level := 5
  source := 11523
  destination := 498
  witness := ⟨#[2, 0, 1, 4, 5, 3, 6], #[1, 2, 0, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1902 in the degree row witness data. -/
noncomputable def m1902 : CheckedMaskMove where
  level := 5
  source := 11523
  destination := 498
  witness := ⟨#[2, 0, 1, 4, 6, 3, 5], #[1, 2, 0, 5, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1903 in the degree row witness data. -/
noncomputable def m1903 : CheckedMaskMove where
  level := 5
  source := 11523
  destination := 498
  witness := ⟨#[2, 1, 0, 5, 3, 6, 4], #[2, 1, 0, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1904 in the degree row witness data. -/
noncomputable def m1904 : CheckedMaskMove where
  level := 5
  source := 11523
  destination := 498
  witness := ⟨#[2, 1, 0, 5, 4, 6, 3], #[2, 1, 0, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1905 in the degree row witness data. -/
noncomputable def m1905 : CheckedMaskMove where
  level := 5
  source := 11523
  destination := 498
  witness := ⟨#[2, 1, 0, 6, 3, 5, 4], #[2, 1, 0, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1906 in the degree row witness data. -/
noncomputable def m1906 : CheckedMaskMove where
  level := 5
  source := 11539
  destination := 2546
  witness := ⟨#[2, 0, 1, 4, 5, 3, 6], #[1, 2, 0, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1907 in the degree row witness data. -/
noncomputable def m1907 : CheckedMaskMove where
  level := 5
  source := 11539
  destination := 2546
  witness := ⟨#[2, 0, 1, 4, 6, 3, 5], #[1, 2, 0, 5, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1908 in the degree row witness data. -/
noncomputable def m1908 : CheckedMaskMove where
  level := 5
  source := 77059
  destination := 2552
  witness := ⟨#[4, 0, 1, 2, 5, 3, 6], #[1, 2, 3, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1909 in the degree row witness data. -/
noncomputable def m1909 : CheckedMaskMove where
  level := 5
  source := 77059
  destination := 2552
  witness := ⟨#[4, 0, 1, 2, 6, 3, 5], #[1, 2, 3, 5, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1910 in the degree row witness data. -/
noncomputable def m1910 : CheckedMaskMove where
  level := 5
  source := 77059
  destination := 2552
  witness := ⟨#[4, 0, 1, 3, 5, 2, 6], #[1, 2, 5, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1911 in the degree row witness data. -/
noncomputable def m1911 : CheckedMaskMove where
  level := 5
  source := 77075
  destination := 6644
  witness := ⟨#[3, 0, 1, 4, 5, 2, 6], #[1, 2, 5, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1912 in the degree row witness data. -/
noncomputable def m1912 : CheckedMaskMove where
  level := 5
  source := 77075
  destination := 6644
  witness := ⟨#[3, 0, 1, 4, 6, 2, 5], #[1, 2, 5, 0, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1913 in the degree row witness data. -/
noncomputable def m1913 : CheckedMaskMove where
  level := 5
  source := 77075
  destination := 6644
  witness := ⟨#[3, 0, 2, 4, 5, 1, 6], #[1, 5, 2, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1914 in the degree row witness data. -/
noncomputable def m1914 : CheckedMaskMove where
  level := 5
  source := 142595
  destination := 2924
  witness := ⟨#[4, 0, 1, 2, 6, 5, 3], #[1, 2, 3, 6, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1915 in the degree row witness data. -/
noncomputable def m1915 : CheckedMaskMove where
  level := 5
  source := 142595
  destination := 2924
  witness := ⟨#[4, 1, 0, 3, 5, 6, 2], #[2, 1, 6, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1916 in the degree row witness data. -/
noncomputable def m1916 : CheckedMaskMove where
  level := 5
  source := 142611
  destination := 39540
  witness := ⟨#[3, 0, 2, 1, 6, 4, 5], #[1, 3, 2, 0, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1917 in the degree row witness data. -/
noncomputable def m1917 : CheckedMaskMove where
  level := 5
  source := 208131
  destination := 6904
  witness := ⟨#[4, 0, 2, 1, 6, 3, 5], #[1, 3, 2, 5, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1918 in the degree row witness data. -/
noncomputable def m1918 : CheckedMaskMove where
  level := 5
  source := 208131
  destination := 6904
  witness := ⟨#[5, 0, 1, 2, 6, 3, 4], #[1, 2, 3, 5, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1919 in the degree row witness data. -/
noncomputable def m1919 : CheckedMaskMove where
  level := 5
  source := 208147
  destination := 39672
  witness := ⟨#[4, 0, 2, 1, 6, 3, 5], #[1, 3, 2, 5, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1920 in the degree row witness data. -/
noncomputable def m1920 : CheckedMaskMove where
  level := 5
  source := 208147
  destination := 39672
  witness := ⟨#[4, 0, 3, 1, 6, 2, 5], #[1, 3, 5, 2, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1921 in the degree row witness data. -/
noncomputable def m1921 : CheckedMaskMove where
  level := 5
  source := 273667
  destination := 2924
  witness := ⟨#[4, 0, 1, 5, 3, 2, 6], #[1, 2, 5, 4, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1922 in the degree row witness data. -/
noncomputable def m1922 : CheckedMaskMove where
  level := 5
  source := 273667
  destination := 2924
  witness := ⟨#[4, 1, 0, 6, 2, 3, 5], #[2, 1, 4, 5, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1923 in the degree row witness data. -/
noncomputable def m1923 : CheckedMaskMove where
  level := 5
  source := 273683
  destination := 6892
  witness := ⟨#[3, 0, 1, 5, 4, 2, 6], #[1, 2, 5, 0, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1924 in the degree row witness data. -/
noncomputable def m1924 : CheckedMaskMove where
  level := 5
  source := 339203
  destination := 6904
  witness := ⟨#[4, 0, 2, 3, 5, 1, 6], #[1, 5, 2, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1925 in the degree row witness data. -/
noncomputable def m1925 : CheckedMaskMove where
  level := 5
  source := 339203
  destination := 6904
  witness := ⟨#[5, 0, 1, 3, 4, 2, 6], #[1, 2, 5, 3, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1926 in the degree row witness data. -/
noncomputable def m1926 : CheckedMaskMove where
  level := 5
  source := 339219
  destination := 7156
  witness := ⟨#[3, 0, 2, 4, 5, 1, 6], #[1, 5, 2, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1927 in the degree row witness data. -/
noncomputable def m1927 : CheckedMaskMove where
  level := 5
  source := 404739
  destination := 42232
  witness := ⟨#[6, 0, 1, 2, 4, 3, 5], #[1, 2, 3, 5, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1928 in the degree row witness data. -/
noncomputable def m1928 : CheckedMaskMove where
  level := 5
  source := 404739
  destination := 42232
  witness := ⟨#[6, 0, 1, 3, 5, 2, 4], #[1, 2, 5, 3, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1929 in the degree row witness data. -/
noncomputable def m1929 : CheckedMaskMove where
  level := 5
  source := 404739
  destination := 42232
  witness := ⟨#[6, 1, 0, 4, 2, 5, 3], #[2, 1, 4, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1930 in the degree row witness data. -/
noncomputable def m1930 : CheckedMaskMove where
  level := 5
  source := 404739
  destination := 42232
  witness := ⟨#[6, 1, 0, 5, 3, 4, 2], #[2, 1, 6, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1931 in the degree row witness data. -/
noncomputable def m1931 : CheckedMaskMove where
  level := 5
  source := 404755
  destination := 44472
  witness := ⟨#[4, 0, 3, 2, 6, 1, 5], #[1, 5, 3, 2, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1932 in the degree row witness data. -/
noncomputable def m1932 : CheckedMaskMove where
  level := 5
  source := 470275
  destination := 44280
  witness := ⟨#[4, 0, 3, 1, 5, 2, 6], #[1, 3, 5, 2, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1933 in the degree row witness data. -/
noncomputable def m1933 : CheckedMaskMove where
  level := 5
  source := 470275
  destination := 44280
  witness := ⟨#[4, 0, 3, 2, 6, 1, 5], #[1, 5, 3, 2, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1934 in the degree row witness data. -/
noncomputable def m1934 : CheckedMaskMove where
  level := 5
  source := 470275
  destination := 44280
  witness := ⟨#[5, 0, 2, 3, 6, 1, 4], #[1, 5, 2, 3, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1935 in the degree row witness data. -/
noncomputable def m1935 : CheckedMaskMove where
  level := 5
  source := 470275
  destination := 44280
  witness := ⟨#[6, 0, 1, 2, 4, 3, 5], #[1, 2, 3, 5, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1936 in the degree row witness data. -/
noncomputable def m1936 : CheckedMaskMove where
  level := 5
  source := 470275
  destination := 44280
  witness := ⟨#[6, 0, 1, 3, 5, 2, 4], #[1, 2, 5, 3, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1937 in the degree row witness data. -/
noncomputable def m1937 : CheckedMaskMove where
  level := 5
  source := 470291
  destination := 44536
  witness := ⟨#[4, 0, 3, 2, 6, 1, 5], #[1, 5, 3, 2, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1938 in the degree row witness data. -/
noncomputable def m1938 : CheckedMaskMove where
  level := 5
  source := 535811
  destination := 2552
  witness := ⟨#[4, 1, 0, 5, 2, 6, 3], #[2, 1, 4, 6, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1939 in the degree row witness data. -/
noncomputable def m1939 : CheckedMaskMove where
  level := 5
  source := 535811
  destination := 2552
  witness := ⟨#[4, 1, 0, 5, 3, 6, 2], #[2, 1, 6, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1940 in the degree row witness data. -/
noncomputable def m1940 : CheckedMaskMove where
  level := 5
  source := 535811
  destination := 2552
  witness := ⟨#[4, 1, 0, 6, 2, 5, 3], #[2, 1, 4, 6, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1941 in the degree row witness data. -/
noncomputable def m1941 : CheckedMaskMove where
  level := 5
  source := 535827
  destination := 39537
  witness := ⟨#[1, 2, 0, 6, 3, 5, 4], #[2, 0, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1942 in the degree row witness data. -/
noncomputable def m1942 : CheckedMaskMove where
  level := 5
  source := 535827
  destination := 39537
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1943 in the degree row witness data. -/
noncomputable def m1943 : CheckedMaskMove where
  level := 5
  source := 601347
  destination := 42418
  witness := ⟨#[6, 0, 1, 3, 2, 4, 5], #[1, 2, 4, 3, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1944 in the degree row witness data. -/
noncomputable def m1944 : CheckedMaskMove where
  level := 5
  source := 601347
  destination := 42418
  witness := ⟨#[6, 0, 1, 3, 5, 4, 2], #[1, 2, 6, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1945 in the degree row witness data. -/
noncomputable def m1945 : CheckedMaskMove where
  level := 5
  source := 601347
  destination := 42418
  witness := ⟨#[6, 0, 1, 4, 2, 3, 5], #[1, 2, 4, 5, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1946 in the degree row witness data. -/
noncomputable def m1946 : CheckedMaskMove where
  level := 5
  source := 601347
  destination := 42418
  witness := ⟨#[6, 1, 0, 2, 3, 5, 4], #[2, 1, 3, 4, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1947 in the degree row witness data. -/
noncomputable def m1947 : CheckedMaskMove where
  level := 5
  source := 601347
  destination := 42418
  witness := ⟨#[6, 1, 0, 5, 3, 2, 4], #[2, 1, 5, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1948 in the degree row witness data. -/
noncomputable def m1948 : CheckedMaskMove where
  level := 5
  source := 601363
  destination := 48689
  witness := ⟨#[5, 2, 0, 6, 3, 1, 4], #[2, 5, 1, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1949 in the degree row witness data. -/
noncomputable def m1949 : CheckedMaskMove where
  level := 5
  source := 601363
  destination := 48689
  witness := ⟨#[5, 2, 0, 6, 4, 1, 3], #[2, 5, 1, 6, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1950 in the degree row witness data. -/
noncomputable def m1950 : CheckedMaskMove where
  level := 5
  source := 601363
  destination := 48689
  witness := ⟨#[5, 2, 1, 6, 3, 0, 4], #[5, 2, 1, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1951 in the degree row witness data. -/
noncomputable def m1951 : CheckedMaskMove where
  level := 5
  source := 666883
  destination := 6904
  witness := ⟨#[4, 2, 0, 5, 3, 6, 1], #[2, 6, 1, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1952 in the degree row witness data. -/
noncomputable def m1952 : CheckedMaskMove where
  level := 5
  source := 666883
  destination := 6904
  witness := ⟨#[5, 1, 0, 4, 3, 6, 2], #[2, 1, 6, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1953 in the degree row witness data. -/
noncomputable def m1953 : CheckedMaskMove where
  level := 5
  source := 666899
  destination := 44466
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1954 in the degree row witness data. -/
noncomputable def m1954 : CheckedMaskMove where
  level := 5
  source := 666899
  destination := 44466
  witness := ⟨#[3, 2, 1, 6, 5, 4, 0], #[6, 2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1955 in the degree row witness data. -/
noncomputable def m1955 : CheckedMaskMove where
  level := 5
  source := 732419
  destination := 44466
  witness := ⟨#[6, 0, 1, 3, 5, 4, 2], #[1, 2, 6, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1956 in the degree row witness data. -/
noncomputable def m1956 : CheckedMaskMove where
  level := 5
  source := 732419
  destination := 44466
  witness := ⟨#[6, 1, 0, 2, 4, 5, 3], #[2, 1, 3, 6, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1957 in the degree row witness data. -/
noncomputable def m1957 : CheckedMaskMove where
  level := 5
  source := 732435
  destination := 113969
  witness := ⟨#[4, 1, 2, 5, 6, 3, 0], #[6, 1, 2, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1958 in the degree row witness data. -/
noncomputable def m1958 : CheckedMaskMove where
  level := 5
  source := 732435
  destination := 113969
  witness := ⟨#[5, 0, 2, 4, 6, 3, 1], #[1, 6, 2, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1959 in the degree row witness data. -/
noncomputable def m1959 : CheckedMaskMove where
  level := 5
  source := 732435
  destination := 113969
  witness := ⟨#[5, 0, 3, 4, 6, 2, 1], #[1, 6, 5, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1960 in the degree row witness data. -/
noncomputable def m1960 : CheckedMaskMove where
  level := 5
  source := 797955
  destination := 6904
  witness := ⟨#[4, 2, 0, 6, 1, 5, 3], #[2, 4, 1, 6, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1961 in the degree row witness data. -/
noncomputable def m1961 : CheckedMaskMove where
  level := 5
  source := 797955
  destination := 6904
  witness := ⟨#[5, 1, 0, 6, 2, 4, 3], #[2, 1, 4, 6, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1962 in the degree row witness data. -/
noncomputable def m1962 : CheckedMaskMove where
  level := 5
  source := 797971
  destination := 43884
  witness := ⟨#[3, 2, 0, 6, 1, 4, 5], #[2, 4, 1, 0, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1963 in the degree row witness data. -/
noncomputable def m1963 : CheckedMaskMove where
  level := 5
  source := 797971
  destination := 43884
  witness := ⟨#[4, 1, 0, 6, 2, 3, 5], #[2, 1, 4, 5, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1964 in the degree row witness data. -/
noncomputable def m1964 : CheckedMaskMove where
  level := 5
  source := 863491
  destination := 44466
  witness := ⟨#[6, 0, 1, 4, 2, 3, 5], #[1, 2, 4, 5, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1965 in the degree row witness data. -/
noncomputable def m1965 : CheckedMaskMove where
  level := 5
  source := 863491
  destination := 44466
  witness := ⟨#[6, 1, 0, 5, 3, 2, 4], #[2, 1, 5, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1966 in the degree row witness data. -/
noncomputable def m1966 : CheckedMaskMove where
  level := 5
  source := 863507
  destination := 48693
  witness := ⟨#[5, 2, 1, 6, 3, 0, 4], #[5, 2, 1, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1967 in the degree row witness data. -/
noncomputable def m1967 : CheckedMaskMove where
  level := 5
  source := 929027
  destination := 44280
  witness := ⟨#[4, 3, 0, 6, 2, 5, 1], #[2, 6, 4, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1968 in the degree row witness data. -/
noncomputable def m1968 : CheckedMaskMove where
  level := 5
  source := 929027
  destination := 44280
  witness := ⟨#[5, 2, 0, 6, 3, 4, 1], #[2, 6, 1, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1969 in the degree row witness data. -/
noncomputable def m1969 : CheckedMaskMove where
  level := 5
  source := 929027
  destination := 44280
  witness := ⟨#[6, 1, 0, 4, 2, 5, 3], #[2, 1, 4, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1970 in the degree row witness data. -/
noncomputable def m1970 : CheckedMaskMove where
  level := 5
  source := 929027
  destination := 44280
  witness := ⟨#[6, 1, 0, 5, 3, 4, 2], #[2, 1, 6, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1971 in the degree row witness data. -/
noncomputable def m1971 : CheckedMaskMove where
  level := 5
  source := 929043
  destination := 111988
  witness := ⟨#[2, 5, 1, 6, 3, 4, 0], #[6, 2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1972 in the degree row witness data. -/
noncomputable def m1972 : CheckedMaskMove where
  level := 5
  source := 929043
  destination := 111988
  witness := ⟨#[3, 4, 0, 6, 2, 5, 1], #[2, 6, 4, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1973 in the degree row witness data. -/
noncomputable def m1973 : CheckedMaskMove where
  level := 5
  source := 929043
  destination := 111988
  witness := ⟨#[4, 3, 1, 6, 5, 2, 0], #[6, 2, 5, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1974 in the degree row witness data. -/
noncomputable def m1974 : CheckedMaskMove where
  level := 5
  source := 929043
  destination := 111988
  witness := ⟨#[5, 2, 0, 6, 4, 3, 1], #[2, 6, 1, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1975 in the degree row witness data. -/
noncomputable def m1975 : CheckedMaskMove where
  level := 5
  source := 994563
  destination := 111988
  witness := ⟨#[6, 0, 1, 2, 3, 4, 5], #[1, 2, 3, 4, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1976 in the degree row witness data. -/
noncomputable def m1976 : CheckedMaskMove where
  level := 5
  source := 994563
  destination := 111988
  witness := ⟨#[6, 0, 1, 4, 5, 2, 3], #[1, 2, 5, 6, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1977 in the degree row witness data. -/
noncomputable def m1977 : CheckedMaskMove where
  level := 5
  source := 994563
  destination := 111988
  witness := ⟨#[6, 1, 0, 3, 2, 5, 4], #[2, 1, 4, 3, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1978 in the degree row witness data. -/
noncomputable def m1978 : CheckedMaskMove where
  level := 5
  source := 994563
  destination := 111988
  witness := ⟨#[6, 1, 0, 5, 4, 3, 2], #[2, 1, 6, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1979 in the degree row witness data. -/
noncomputable def m1979 : CheckedMaskMove where
  level := 5
  source := 994579
  destination := 120444
  witness := ⟨#[4, 2, 3, 5, 6, 0, 1], #[5, 6, 1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1980 in the degree row witness data. -/
noncomputable def m1980 : CheckedMaskMove where
  level := 5
  source := 994579
  destination := 120444
  witness := ⟨#[5, 1, 3, 4, 6, 0, 2], #[5, 1, 6, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1981 in the degree row witness data. -/
noncomputable def m1981 : CheckedMaskMove where
  level := 4
  source := 2711
  destination := 923
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1982 in the degree row witness data. -/
noncomputable def m1982 : CheckedMaskMove where
  level := 4
  source := 2711
  destination := 923
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1983 in the degree row witness data. -/
noncomputable def m1983 : CheckedMaskMove where
  level := 4
  source := 10903
  destination := 5873
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1984 in the degree row witness data. -/
noncomputable def m1984 : CheckedMaskMove where
  level := 4
  source := 10903
  destination := 5873
  witness := ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1985 in the degree row witness data. -/
noncomputable def m1985 : CheckedMaskMove where
  level := 4
  source := 10903
  destination := 5873
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1986 in the degree row witness data. -/
noncomputable def m1986 : CheckedMaskMove where
  level := 4
  source := 10903
  destination := 5873
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1987 in the degree row witness data. -/
noncomputable def m1987 : CheckedMaskMove where
  level := 4
  source := 19095
  destination := 1885
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1988 in the degree row witness data. -/
noncomputable def m1988 : CheckedMaskMove where
  level := 4
  source := 27287
  destination := 5950
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1989 in the degree row witness data. -/
noncomputable def m1989 : CheckedMaskMove where
  level := 4
  source := 27287
  destination := 5950
  witness := ⟨#[0, 5, 4, 3, 1, 2], #[0, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1990 in the degree row witness data. -/
noncomputable def m1990 : CheckedMaskMove where
  level := 4
  source := 27287
  destination := 5950
  witness := ⟨#[2, 1, 3, 4, 5, 0], #[5, 1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1991 in the degree row witness data. -/
noncomputable def m1991 : CheckedMaskMove where
  level := 5
  source := 11543
  destination := 6641
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1992 in the degree row witness data. -/
noncomputable def m1992 : CheckedMaskMove where
  level := 5
  source := 11543
  destination := 6641
  witness := ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1993 in the degree row witness data. -/
noncomputable def m1993 : CheckedMaskMove where
  level := 5
  source := 11543
  destination := 6641
  witness := ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1994 in the degree row witness data. -/
noncomputable def m1994 : CheckedMaskMove where
  level := 5
  source := 77079
  destination := 39409
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1995 in the degree row witness data. -/
noncomputable def m1995 : CheckedMaskMove where
  level := 5
  source := 77079
  destination := 39409
  witness := ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1996 in the degree row witness data. -/
noncomputable def m1996 : CheckedMaskMove where
  level := 5
  source := 77079
  destination := 39409
  witness := ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1997 in the degree row witness data. -/
noncomputable def m1997 : CheckedMaskMove where
  level := 5
  source := 77079
  destination := 39409
  witness := ⟨#[1, 0, 3, 2, 6, 4, 5], #[1, 0, 3, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1998 in the degree row witness data. -/
noncomputable def m1998 : CheckedMaskMove where
  level := 5
  source := 77079
  destination := 39409
  witness := ⟨#[1, 0, 3, 4, 5, 2, 6], #[1, 0, 5, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1999 in the degree row witness data. -/
noncomputable def m1999 : CheckedMaskMove where
  level := 5
  source := 77079
  destination := 39409
  witness := ⟨#[1, 0, 4, 3, 5, 2, 6], #[1, 0, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end

/- ENReplay.RowMoves000325.P005 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 2000 in the degree row witness data. -/
noncomputable def m2000 : CheckedMaskMove where
  level := 5
  source := 142615
  destination := 39666
  witness := ⟨#[2, 0, 3, 1, 6, 4, 5], #[1, 3, 0, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2001 in the degree row witness data. -/
noncomputable def m2001 : CheckedMaskMove where
  level := 5
  source := 208151
  destination := 39922
  witness := ⟨#[2, 0, 3, 1, 6, 4, 5], #[1, 3, 0, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2002 in the degree row witness data. -/
noncomputable def m2002 : CheckedMaskMove where
  level := 5
  source := 208151
  destination := 39922
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2003 in the degree row witness data. -/
noncomputable def m2003 : CheckedMaskMove where
  level := 5
  source := 273687
  destination := 39666
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2004 in the degree row witness data. -/
noncomputable def m2004 : CheckedMaskMove where
  level := 5
  source := 339223
  destination := 39922
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2005 in the degree row witness data. -/
noncomputable def m2005 : CheckedMaskMove where
  level := 5
  source := 339223
  destination := 39922
  witness := ⟨#[2, 0, 4, 3, 5, 1, 6], #[1, 5, 0, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2006 in the degree row witness data. -/
noncomputable def m2006 : CheckedMaskMove where
  level := 5
  source := 404759
  destination := 48564
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2007 in the degree row witness data. -/
noncomputable def m2007 : CheckedMaskMove where
  level := 5
  source := 470295
  destination := 48628
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2008 in the degree row witness data. -/
noncomputable def m2008 : CheckedMaskMove where
  level := 5
  source := 535831
  destination := 40499
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2009 in the degree row witness data. -/
noncomputable def m2009 : CheckedMaskMove where
  level := 5
  source := 535831
  destination := 40499
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2010 in the degree row witness data. -/
noncomputable def m2010 : CheckedMaskMove where
  level := 5
  source := 535831
  destination := 40499
  witness := ⟨#[0, 2, 1, 6, 3, 5, 4], #[0, 2, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2011 in the degree row witness data. -/
noncomputable def m2011 : CheckedMaskMove where
  level := 5
  source := 601367
  destination := 375843
  witness := ⟨#[2, 0, 3, 4, 1, 5, 6], #[1, 4, 0, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2012 in the degree row witness data. -/
noncomputable def m2012 : CheckedMaskMove where
  level := 5
  source := 601367
  destination := 375843
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2013 in the degree row witness data. -/
noncomputable def m2013 : CheckedMaskMove where
  level := 5
  source := 601367
  destination := 375843
  witness := ⟨#[2, 0, 3, 5, 1, 4, 6], #[1, 4, 0, 2, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2014 in the degree row witness data. -/
noncomputable def m2014 : CheckedMaskMove where
  level := 5
  source := 601367
  destination := 375843
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2015 in the degree row witness data. -/
noncomputable def m2015 : CheckedMaskMove where
  level := 5
  source := 601367
  destination := 375843
  witness := ⟨#[2, 0, 4, 5, 1, 3, 6], #[1, 4, 0, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2016 in the degree row witness data. -/
noncomputable def m2016 : CheckedMaskMove where
  level := 5
  source := 601367
  destination := 375843
  witness := ⟨#[2, 0, 5, 4, 1, 3, 6], #[1, 4, 0, 5, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2017 in the degree row witness data. -/
noncomputable def m2017 : CheckedMaskMove where
  level := 5
  source := 666903
  destination := 48693
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2018 in the degree row witness data. -/
noncomputable def m2018 : CheckedMaskMove where
  level := 5
  source := 732439
  destination := 375909
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2019 in the degree row witness data. -/
noncomputable def m2019 : CheckedMaskMove where
  level := 5
  source := 732439
  destination := 375909
  witness := ⟨#[2, 1, 5, 3, 6, 4, 0], #[6, 1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2020 in the degree row witness data. -/
noncomputable def m2020 : CheckedMaskMove where
  level := 5
  source := 732439
  destination := 375909
  witness := ⟨#[3, 0, 4, 2, 6, 5, 1], #[1, 6, 3, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2021 in the degree row witness data. -/
noncomputable def m2021 : CheckedMaskMove where
  level := 5
  source := 732439
  destination := 375909
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2022 in the degree row witness data. -/
noncomputable def m2022 : CheckedMaskMove where
  level := 5
  source := 797975
  destination := 48693
  witness := ⟨#[0, 3, 1, 6, 2, 5, 4], #[0, 2, 4, 1, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2023 in the degree row witness data. -/
noncomputable def m2023 : CheckedMaskMove where
  level := 5
  source := 863511
  destination := 375909
  witness := ⟨#[2, 1, 4, 5, 0, 3, 6], #[4, 1, 0, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2024 in the degree row witness data. -/
noncomputable def m2024 : CheckedMaskMove where
  level := 5
  source := 863511
  destination := 375909
  witness := ⟨#[2, 1, 5, 4, 0, 3, 6], #[4, 1, 0, 5, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2025 in the degree row witness data. -/
noncomputable def m2025 : CheckedMaskMove where
  level := 5
  source := 863511
  destination := 375909
  witness := ⟨#[3, 0, 4, 5, 1, 2, 6], #[1, 4, 5, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2026 in the degree row witness data. -/
noncomputable def m2026 : CheckedMaskMove where
  level := 5
  source := 863511
  destination := 375909
  witness := ⟨#[3, 0, 5, 4, 1, 2, 6], #[1, 4, 5, 0, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2027 in the degree row witness data. -/
noncomputable def m2027 : CheckedMaskMove where
  level := 5
  source := 929047
  destination := 120444
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2028 in the degree row witness data. -/
noncomputable def m2028 : CheckedMaskMove where
  level := 5
  source := 929047
  destination := 120444
  witness := ⟨#[0, 6, 3, 5, 2, 4, 1], #[0, 6, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2029 in the degree row witness data. -/
noncomputable def m2029 : CheckedMaskMove where
  level := 5
  source := 994583
  destination := 380275
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2030 in the degree row witness data. -/
noncomputable def m2030 : CheckedMaskMove where
  level := 5
  source := 994583
  destination := 380275
  witness := ⟨#[1, 4, 6, 0, 3, 2, 5], #[3, 0, 5, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2031 in the degree row witness data. -/
noncomputable def m2031 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2032 in the degree row witness data. -/
noncomputable def m2032 : CheckedMaskMove where
  level := 4
  source := 1303
  destination := 663
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2033 in the degree row witness data. -/
noncomputable def m2033 : CheckedMaskMove where
  level := 4
  source := 1303
  destination := 663
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2034 in the degree row witness data. -/
noncomputable def m2034 : CheckedMaskMove where
  level := 4
  source := 1415
  destination := 693
  witness := ⟨#[0, 1, 3, 5, 2, 4], #[0, 1, 4, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2035 in the degree row witness data. -/
noncomputable def m2035 : CheckedMaskMove where
  level := 4
  source := 1415
  destination := 693
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2036 in the degree row witness data. -/
noncomputable def m2036 : CheckedMaskMove where
  level := 4
  source := 1431
  destination := 701
  witness := ⟨#[0, 1, 3, 5, 2, 4], #[0, 1, 4, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2037 in the degree row witness data. -/
noncomputable def m2037 : CheckedMaskMove where
  level := 4
  source := 5399
  destination := 926
  witness := ⟨#[0, 2, 4, 5, 1, 3], #[0, 4, 1, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2038 in the degree row witness data. -/
noncomputable def m2038 : CheckedMaskMove where
  level := 4
  source := 5399
  destination := 926
  witness := ⟨#[0, 2, 5, 4, 1, 3], #[0, 4, 1, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2039 in the degree row witness data. -/
noncomputable def m2039 : CheckedMaskMove where
  level := 4
  source := 5399
  destination := 926
  witness := ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2040 in the degree row witness data. -/
noncomputable def m2040 : CheckedMaskMove where
  level := 4
  source := 5399
  destination := 926
  witness := ⟨#[0, 3, 5, 4, 1, 2], #[0, 4, 5, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2041 in the degree row witness data. -/
noncomputable def m2041 : CheckedMaskMove where
  level := 4
  source := 5511
  destination := 954
  witness := ⟨#[0, 2, 4, 5, 1, 3], #[0, 4, 1, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2042 in the degree row witness data. -/
noncomputable def m2042 : CheckedMaskMove where
  level := 4
  source := 5511
  destination := 954
  witness := ⟨#[0, 2, 5, 4, 1, 3], #[0, 4, 1, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2043 in the degree row witness data. -/
noncomputable def m2043 : CheckedMaskMove where
  level := 4
  source := 5511
  destination := 954
  witness := ⟨#[1, 2, 4, 5, 0, 3], #[4, 0, 1, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2044 in the degree row witness data. -/
noncomputable def m2044 : CheckedMaskMove where
  level := 4
  source := 5511
  destination := 954
  witness := ⟨#[1, 2, 5, 4, 0, 3], #[4, 0, 1, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2045 in the degree row witness data. -/
noncomputable def m2045 : CheckedMaskMove where
  level := 4
  source := 5527
  destination := 958
  witness := ⟨#[0, 2, 4, 5, 1, 3], #[0, 4, 1, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2046 in the degree row witness data. -/
noncomputable def m2046 : CheckedMaskMove where
  level := 4
  source := 5527
  destination := 958
  witness := ⟨#[0, 2, 5, 4, 1, 3], #[0, 4, 1, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2047 in the degree row witness data. -/
noncomputable def m2047 : CheckedMaskMove where
  level := 4
  source := 9495
  destination := 923
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2048 in the degree row witness data. -/
noncomputable def m2048 : CheckedMaskMove where
  level := 4
  source := 9495
  destination := 923
  witness := ⟨#[0, 5, 2, 4, 3, 1], #[0, 5, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2049 in the degree row witness data. -/
noncomputable def m2049 : CheckedMaskMove where
  level := 4
  source := 9607
  destination := 1884
  witness := ⟨#[0, 3, 4, 5, 2, 1], #[0, 5, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2050 in the degree row witness data. -/
noncomputable def m2050 : CheckedMaskMove where
  level := 4
  source := 9607
  destination := 1884
  witness := ⟨#[0, 3, 5, 4, 1, 2], #[0, 4, 5, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2051 in the degree row witness data. -/
noncomputable def m2051 : CheckedMaskMove where
  level := 4
  source := 9607
  destination := 1884
  witness := ⟨#[3, 0, 1, 2, 5, 4], #[1, 2, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2052 in the degree row witness data. -/
noncomputable def m2052 : CheckedMaskMove where
  level := 4
  source := 9607
  destination := 1884
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2053 in the degree row witness data. -/
noncomputable def m2053 : CheckedMaskMove where
  level := 4
  source := 9623
  destination := 1885
  witness := ⟨#[0, 3, 4, 5, 2, 1], #[0, 5, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2054 in the degree row witness data. -/
noncomputable def m2054 : CheckedMaskMove where
  level := 4
  source := 13591
  destination := 1885
  witness := ⟨#[0, 5, 4, 3, 2, 1], #[0, 5, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2055 in the degree row witness data. -/
noncomputable def m2055 : CheckedMaskMove where
  level := 4
  source := 13703
  destination := 2012
  witness := ⟨#[0, 3, 5, 4, 1, 2], #[0, 4, 5, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2056 in the degree row witness data. -/
noncomputable def m2056 : CheckedMaskMove where
  level := 4
  source := 13703
  destination := 2012
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2057 in the degree row witness data. -/
noncomputable def m2057 : CheckedMaskMove where
  level := 4
  source := 13703
  destination := 2012
  witness := ⟨#[1, 3, 5, 4, 0, 2], #[4, 0, 5, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2058 in the degree row witness data. -/
noncomputable def m2058 : CheckedMaskMove where
  level := 4
  source := 13703
  destination := 2012
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2059 in the degree row witness data. -/
noncomputable def m2059 : CheckedMaskMove where
  level := 4
  source := 13703
  destination := 2012
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2060 in the degree row witness data. -/
noncomputable def m2060 : CheckedMaskMove where
  level := 4
  source := 13719
  destination := 2014
  witness := ⟨#[0, 3, 5, 4, 1, 2], #[0, 4, 5, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2061 in the degree row witness data. -/
noncomputable def m2061 : CheckedMaskMove where
  level := 4
  source := 13719
  destination := 2014
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2062 in the degree row witness data. -/
noncomputable def m2062 : CheckedMaskMove where
  level := 3
  source := 871
  destination := 254
  witness := ⟨#[1, 3, 4, 2, 0], #[4, 0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2063 in the degree row witness data. -/
noncomputable def m2063 : CheckedMaskMove where
  level := 4
  source := 1363
  destination := 694
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2064 in the degree row witness data. -/
noncomputable def m2064 : CheckedMaskMove where
  level := 4
  source := 1367
  destination := 923
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2065 in the degree row witness data. -/
noncomputable def m2065 : CheckedMaskMove where
  level := 4
  source := 1367
  destination := 923
  witness := ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2066 in the degree row witness data. -/
noncomputable def m2066 : CheckedMaskMove where
  level := 4
  source := 1475
  destination := 126
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2067 in the degree row witness data. -/
noncomputable def m2067 : CheckedMaskMove where
  level := 4
  source := 1475
  destination := 126
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2068 in the degree row witness data. -/
noncomputable def m2068 : CheckedMaskMove where
  level := 4
  source := 1475
  destination := 126
  witness := ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2069 in the degree row witness data. -/
noncomputable def m2069 : CheckedMaskMove where
  level := 4
  source := 1479
  destination := 701
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2070 in the degree row witness data. -/
noncomputable def m2070 : CheckedMaskMove where
  level := 4
  source := 1491
  destination := 701
  witness := ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2071 in the degree row witness data. -/
noncomputable def m2071 : CheckedMaskMove where
  level := 4
  source := 1495
  destination := 957
  witness := ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2072 in the degree row witness data. -/
noncomputable def m2072 : CheckedMaskMove where
  level := 4
  source := 1495
  destination := 957
  witness := ⟨#[0, 1, 3, 5, 2, 4], #[0, 1, 4, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2073 in the degree row witness data. -/
noncomputable def m2073 : CheckedMaskMove where
  level := 4
  source := 1495
  destination := 957
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2074 in the degree row witness data. -/
noncomputable def m2074 : CheckedMaskMove where
  level := 4
  source := 1495
  destination := 957
  witness := ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2075 in the degree row witness data. -/
noncomputable def m2075 : CheckedMaskMove where
  level := 4
  source := 5459
  destination := 1881
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2076 in the degree row witness data. -/
noncomputable def m2076 : CheckedMaskMove where
  level := 4
  source := 5459
  destination := 1881
  witness := ⟨#[1, 0, 3, 4, 2, 5], #[1, 0, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2077 in the degree row witness data. -/
noncomputable def m2077 : CheckedMaskMove where
  level := 4
  source := 5463
  destination := 1885
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2078 in the degree row witness data. -/
noncomputable def m2078 : CheckedMaskMove where
  level := 4
  source := 5571
  destination := 701
  witness := ⟨#[3, 0, 2, 4, 1, 5], #[1, 4, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2079 in the degree row witness data. -/
noncomputable def m2079 : CheckedMaskMove where
  level := 4
  source := 5575
  destination := 1751
  witness := ⟨#[1, 0, 4, 3, 2, 5], #[1, 0, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2080 in the degree row witness data. -/
noncomputable def m2080 : CheckedMaskMove where
  level := 4
  source := 5575
  destination := 1751
  witness := ⟨#[2, 0, 4, 3, 1, 5], #[1, 4, 0, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2081 in the degree row witness data. -/
noncomputable def m2081 : CheckedMaskMove where
  level := 4
  source := 5587
  destination := 1883
  witness := ⟨#[1, 0, 3, 4, 2, 5], #[1, 0, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2082 in the degree row witness data. -/
noncomputable def m2082 : CheckedMaskMove where
  level := 4
  source := 5587
  destination := 1883
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2083 in the degree row witness data. -/
noncomputable def m2083 : CheckedMaskMove where
  level := 4
  source := 5591
  destination := 1917
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2084 in the degree row witness data. -/
noncomputable def m2084 : CheckedMaskMove where
  level := 4
  source := 9555
  destination := 1780
  witness := ⟨#[3, 1, 0, 4, 5, 2], #[2, 1, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2085 in the degree row witness data. -/
noncomputable def m2085 : CheckedMaskMove where
  level := 4
  source := 9555
  destination := 1780
  witness := ⟨#[3, 2, 0, 4, 5, 1], #[2, 5, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2086 in the degree row witness data. -/
noncomputable def m2086 : CheckedMaskMove where
  level := 4
  source := 9559
  destination := 5873
  witness := ⟨#[1, 2, 0, 3, 5, 4], #[2, 0, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2087 in the degree row witness data. -/
noncomputable def m2087 : CheckedMaskMove where
  level := 4
  source := 9559
  destination := 5873
  witness := ⟨#[1, 2, 0, 4, 5, 3], #[2, 0, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2088 in the degree row witness data. -/
noncomputable def m2088 : CheckedMaskMove where
  level := 4
  source := 9559
  destination := 5873
  witness := ⟨#[1, 3, 0, 2, 5, 4], #[2, 0, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2089 in the degree row witness data. -/
noncomputable def m2089 : CheckedMaskMove where
  level := 4
  source := 9559
  destination := 5873
  witness := ⟨#[1, 3, 0, 4, 5, 2], #[2, 0, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2090 in the degree row witness data. -/
noncomputable def m2090 : CheckedMaskMove where
  level := 4
  source := 9559
  destination := 5873
  witness := ⟨#[1, 4, 0, 3, 5, 2], #[2, 0, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2091 in the degree row witness data. -/
noncomputable def m2091 : CheckedMaskMove where
  level := 4
  source := 9667
  destination := 926
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2092 in the degree row witness data. -/
noncomputable def m2092 : CheckedMaskMove where
  level := 4
  source := 9667
  destination := 926
  witness := ⟨#[4, 0, 1, 3, 5, 2], #[1, 2, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2093 in the degree row witness data. -/
noncomputable def m2093 : CheckedMaskMove where
  level := 4
  source := 9667
  destination := 926
  witness := ⟨#[5, 0, 1, 2, 4, 3], #[1, 2, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2094 in the degree row witness data. -/
noncomputable def m2094 : CheckedMaskMove where
  level := 4
  source := 9671
  destination := 1885
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2095 in the degree row witness data. -/
noncomputable def m2095 : CheckedMaskMove where
  level := 4
  source := 9683
  destination := 1885
  witness := ⟨#[3, 0, 2, 5, 4, 1], #[1, 5, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2096 in the degree row witness data. -/
noncomputable def m2096 : CheckedMaskMove where
  level := 4
  source := 9687
  destination := 5950
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2097 in the degree row witness data. -/
noncomputable def m2097 : CheckedMaskMove where
  level := 4
  source := 9687
  destination := 5950
  witness := ⟨#[0, 2, 5, 4, 1, 3], #[0, 4, 1, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2098 in the degree row witness data. -/
noncomputable def m2098 : CheckedMaskMove where
  level := 4
  source := 9687
  destination := 5950
  witness := ⟨#[2, 0, 1, 3, 5, 4], #[1, 2, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2099 in the degree row witness data. -/
noncomputable def m2099 : CheckedMaskMove where
  level := 4
  source := 9687
  destination := 5950
  witness := ⟨#[2, 0, 1, 4, 5, 3], #[1, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2100 in the degree row witness data. -/
noncomputable def m2100 : CheckedMaskMove where
  level := 4
  source := 13651
  destination := 5948
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2101 in the degree row witness data. -/
noncomputable def m2101 : CheckedMaskMove where
  level := 4
  source := 13651
  destination := 5948
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2102 in the degree row witness data. -/
noncomputable def m2102 : CheckedMaskMove where
  level := 4
  source := 13651
  destination := 5948
  witness := ⟨#[2, 3, 1, 0, 5, 4], #[3, 2, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2103 in the degree row witness data. -/
noncomputable def m2103 : CheckedMaskMove where
  level := 4
  source := 13655
  destination := 5950
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2104 in the degree row witness data. -/
noncomputable def m2104 : CheckedMaskMove where
  level := 4
  source := 13655
  destination := 5950
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2105 in the degree row witness data. -/
noncomputable def m2105 : CheckedMaskMove where
  level := 4
  source := 13655
  destination := 5950
  witness := ⟨#[2, 3, 1, 0, 5, 4], #[3, 2, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2106 in the degree row witness data. -/
noncomputable def m2106 : CheckedMaskMove where
  level := 4
  source := 13763
  destination := 1885
  witness := ⟨#[4, 0, 2, 1, 3, 5], #[1, 3, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2107 in the degree row witness data. -/
noncomputable def m2107 : CheckedMaskMove where
  level := 4
  source := 13767
  destination := 2013
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2108 in the degree row witness data. -/
noncomputable def m2108 : CheckedMaskMove where
  level := 4
  source := 13767
  destination := 2013
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2109 in the degree row witness data. -/
noncomputable def m2109 : CheckedMaskMove where
  level := 4
  source := 13767
  destination := 2013
  witness := ⟨#[4, 0, 2, 1, 3, 5], #[1, 3, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2110 in the degree row witness data. -/
noncomputable def m2110 : CheckedMaskMove where
  level := 4
  source := 13779
  destination := 6010
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2111 in the degree row witness data. -/
noncomputable def m2111 : CheckedMaskMove where
  level := 4
  source := 13779
  destination := 6010
  witness := ⟨#[1, 2, 5, 4, 0, 3], #[4, 0, 1, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2112 in the degree row witness data. -/
noncomputable def m2112 : CheckedMaskMove where
  level := 4
  source := 13783
  destination := 6014
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2113 in the degree row witness data. -/
noncomputable def m2113 : CheckedMaskMove where
  level := 4
  source := 13783
  destination := 6014
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2114 in the degree row witness data. -/
noncomputable def m2114 : CheckedMaskMove where
  level := 4
  source := 1811
  destination := 633
  witness := ⟨#[1, 2, 0, 4, 5, 3], #[2, 0, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2115 in the degree row witness data. -/
noncomputable def m2115 : CheckedMaskMove where
  level := 4
  source := 1811
  destination := 633
  witness := ⟨#[1, 2, 0, 5, 4, 3], #[2, 0, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2116 in the degree row witness data. -/
noncomputable def m2116 : CheckedMaskMove where
  level := 4
  source := 1811
  destination := 633
  witness := ⟨#[1, 3, 0, 4, 5, 2], #[2, 0, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2117 in the degree row witness data. -/
noncomputable def m2117 : CheckedMaskMove where
  level := 4
  source := 1815
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 5, 3], #[2, 0, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2118 in the degree row witness data. -/
noncomputable def m2118 : CheckedMaskMove where
  level := 4
  source := 1815
  destination := 761
  witness := ⟨#[1, 3, 0, 4, 5, 2], #[2, 0, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2119 in the degree row witness data. -/
noncomputable def m2119 : CheckedMaskMove where
  level := 4
  source := 1923
  destination := 246
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2120 in the degree row witness data. -/
noncomputable def m2120 : CheckedMaskMove where
  level := 4
  source := 1923
  destination := 246
  witness := ⟨#[2, 1, 0, 5, 3, 4], #[2, 1, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2121 in the degree row witness data. -/
noncomputable def m2121 : CheckedMaskMove where
  level := 4
  source := 1923
  destination := 246
  witness := ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2122 in the degree row witness data. -/
noncomputable def m2122 : CheckedMaskMove where
  level := 4
  source := 1923
  destination := 246
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2123 in the degree row witness data. -/
noncomputable def m2123 : CheckedMaskMove where
  level := 4
  source := 1927
  destination := 762
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2124 in the degree row witness data. -/
noncomputable def m2124 : CheckedMaskMove where
  level := 4
  source := 1939
  destination := 762
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2125 in the degree row witness data. -/
noncomputable def m2125 : CheckedMaskMove where
  level := 4
  source := 1943
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2126 in the degree row witness data. -/
noncomputable def m2126 : CheckedMaskMove where
  level := 4
  source := 1943
  destination := 1883
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2127 in the degree row witness data. -/
noncomputable def m2127 : CheckedMaskMove where
  level := 4
  source := 5907
  destination := 5907
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2128 in the degree row witness data. -/
noncomputable def m2128 : CheckedMaskMove where
  level := 4
  source := 5907
  destination := 5907
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2129 in the degree row witness data. -/
noncomputable def m2129 : CheckedMaskMove where
  level := 4
  source := 5907
  destination := 5907
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2130 in the degree row witness data. -/
noncomputable def m2130 : CheckedMaskMove where
  level := 4
  source := 5907
  destination := 5907
  witness := ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2131 in the degree row witness data. -/
noncomputable def m2131 : CheckedMaskMove where
  level := 4
  source := 5907
  destination := 5907
  witness := ⟨#[2, 3, 0, 5, 1, 4], #[2, 4, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2132 in the degree row witness data. -/
noncomputable def m2132 : CheckedMaskMove where
  level := 4
  source := 5911
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2133 in the degree row witness data. -/
noncomputable def m2133 : CheckedMaskMove where
  level := 4
  source := 5911
  destination := 5911
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2134 in the degree row witness data. -/
noncomputable def m2134 : CheckedMaskMove where
  level := 4
  source := 5911
  destination := 5911
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2135 in the degree row witness data. -/
noncomputable def m2135 : CheckedMaskMove where
  level := 4
  source := 5911
  destination := 5911
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2136 in the degree row witness data. -/
noncomputable def m2136 : CheckedMaskMove where
  level := 4
  source := 6019
  destination := 762
  witness := ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2137 in the degree row witness data. -/
noncomputable def m2137 : CheckedMaskMove where
  level := 4
  source := 6023
  destination := 1788
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2138 in the degree row witness data. -/
noncomputable def m2138 : CheckedMaskMove where
  level := 4
  source := 6023
  destination := 1788
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2139 in the degree row witness data. -/
noncomputable def m2139 : CheckedMaskMove where
  level := 4
  source := 6023
  destination := 1788
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2140 in the degree row witness data. -/
noncomputable def m2140 : CheckedMaskMove where
  level := 4
  source := 6023
  destination := 1788
  witness := ⟨#[4, 0, 2, 1, 3, 5], #[1, 3, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2141 in the degree row witness data. -/
noncomputable def m2141 : CheckedMaskMove where
  level := 4
  source := 6035
  destination := 5941
  witness := ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2142 in the degree row witness data. -/
noncomputable def m2142 : CheckedMaskMove where
  level := 4
  source := 6035
  destination := 5941
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2143 in the degree row witness data. -/
noncomputable def m2143 : CheckedMaskMove where
  level := 4
  source := 6035
  destination := 5941
  witness := ⟨#[2, 3, 1, 5, 0, 4], #[4, 2, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2144 in the degree row witness data. -/
noncomputable def m2144 : CheckedMaskMove where
  level := 4
  source := 6035
  destination := 5941
  witness := ⟨#[3, 2, 0, 5, 1, 4], #[2, 4, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2145 in the degree row witness data. -/
noncomputable def m2145 : CheckedMaskMove where
  level := 4
  source := 6039
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2146 in the degree row witness data. -/
noncomputable def m2146 : CheckedMaskMove where
  level := 4
  source := 6039
  destination := 5949
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2147 in the degree row witness data. -/
noncomputable def m2147 : CheckedMaskMove where
  level := 4
  source := 10003
  destination := 762
  witness := ⟨#[2, 3, 0, 4, 5, 1], #[2, 5, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2148 in the degree row witness data. -/
noncomputable def m2148 : CheckedMaskMove where
  level := 4
  source := 10007
  destination := 1781
  witness := ⟨#[1, 4, 0, 3, 5, 2], #[2, 0, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2149 in the degree row witness data. -/
noncomputable def m2149 : CheckedMaskMove where
  level := 4
  source := 10115
  destination := 956
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2150 in the degree row witness data. -/
noncomputable def m2150 : CheckedMaskMove where
  level := 4
  source := 10115
  destination := 956
  witness := ⟨#[4, 1, 0, 3, 5, 2], #[2, 1, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2151 in the degree row witness data. -/
noncomputable def m2151 : CheckedMaskMove where
  level := 4
  source := 10115
  destination := 956
  witness := ⟨#[5, 1, 0, 3, 4, 2], #[2, 1, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2152 in the degree row witness data. -/
noncomputable def m2152 : CheckedMaskMove where
  level := 4
  source := 10119
  destination := 1916
  witness := ⟨#[3, 0, 1, 2, 5, 4], #[1, 2, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2153 in the degree row witness data. -/
noncomputable def m2153 : CheckedMaskMove where
  level := 4
  source := 10119
  destination := 1916
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2154 in the degree row witness data. -/
noncomputable def m2154 : CheckedMaskMove where
  level := 4
  source := 10131
  destination := 1916
  witness := ⟨#[3, 1, 0, 4, 5, 2], #[2, 1, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2155 in the degree row witness data. -/
noncomputable def m2155 : CheckedMaskMove where
  level := 4
  source := 10131
  destination := 1916
  witness := ⟨#[3, 2, 0, 5, 4, 1], #[2, 5, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2156 in the degree row witness data. -/
noncomputable def m2156 : CheckedMaskMove where
  level := 4
  source := 10135
  destination := 6010
  witness := ⟨#[2, 0, 1, 3, 5, 4], #[1, 2, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2157 in the degree row witness data. -/
noncomputable def m2157 : CheckedMaskMove where
  level := 4
  source := 10135
  destination := 6010
  witness := ⟨#[2, 1, 0, 4, 5, 3], #[2, 1, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2158 in the degree row witness data. -/
noncomputable def m2158 : CheckedMaskMove where
  level := 4
  source := 14099
  destination := 5941
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2159 in the degree row witness data. -/
noncomputable def m2159 : CheckedMaskMove where
  level := 4
  source := 14099
  destination := 5941
  witness := ⟨#[2, 4, 1, 0, 5, 3], #[3, 2, 0, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2160 in the degree row witness data. -/
noncomputable def m2160 : CheckedMaskMove where
  level := 4
  source := 14099
  destination := 5941
  witness := ⟨#[3, 4, 0, 1, 5, 2], #[2, 3, 5, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2161 in the degree row witness data. -/
noncomputable def m2161 : CheckedMaskMove where
  level := 4
  source := 14103
  destination := 5943
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2162 in the degree row witness data. -/
noncomputable def m2162 : CheckedMaskMove where
  level := 4
  source := 14103
  destination := 5943
  witness := ⟨#[2, 4, 1, 0, 5, 3], #[3, 2, 0, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2163 in the degree row witness data. -/
noncomputable def m2163 : CheckedMaskMove where
  level := 4
  source := 14211
  destination := 1916
  witness := ⟨#[4, 0, 2, 1, 3, 5], #[1, 3, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2164 in the degree row witness data. -/
noncomputable def m2164 : CheckedMaskMove where
  level := 4
  source := 14211
  destination := 1916
  witness := ⟨#[5, 0, 1, 2, 3, 4], #[1, 2, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2165 in the degree row witness data. -/
noncomputable def m2165 : CheckedMaskMove where
  level := 4
  source := 14215
  destination := 2014
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2166 in the degree row witness data. -/
noncomputable def m2166 : CheckedMaskMove where
  level := 4
  source := 14215
  destination := 2014
  witness := ⟨#[4, 1, 2, 0, 3, 5], #[3, 1, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2167 in the degree row witness data. -/
noncomputable def m2167 : CheckedMaskMove where
  level := 4
  source := 14227
  destination := 7100
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2168 in the degree row witness data. -/
noncomputable def m2168 : CheckedMaskMove where
  level := 4
  source := 14227
  destination := 7100
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2169 in the degree row witness data. -/
noncomputable def m2169 : CheckedMaskMove where
  level := 4
  source := 14227
  destination := 7100
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2170 in the degree row witness data. -/
noncomputable def m2170 : CheckedMaskMove where
  level := 4
  source := 14227
  destination := 7100
  witness := ⟨#[3, 0, 2, 1, 5, 4], #[1, 3, 2, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2171 in the degree row witness data. -/
noncomputable def m2171 : CheckedMaskMove where
  level := 4
  source := 14227
  destination := 7100
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2172 in the degree row witness data. -/
noncomputable def m2172 : CheckedMaskMove where
  level := 4
  source := 14227
  destination := 7100
  witness := ⟨#[5, 1, 0, 3, 4, 2], #[2, 1, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2173 in the degree row witness data. -/
noncomputable def m2173 : CheckedMaskMove where
  level := 4
  source := 14231
  destination := 7101
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2174 in the degree row witness data. -/
noncomputable def m2174 : CheckedMaskMove where
  level := 4
  source := 14231
  destination := 7101
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2175 in the degree row witness data. -/
noncomputable def m2175 : CheckedMaskMove where
  level := 3
  source := 483
  destination := 126
  witness := ⟨#[4, 1, 0, 2, 3], #[2, 1, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2176 in the degree row witness data. -/
noncomputable def m2176 : CheckedMaskMove where
  level := 3
  source := 999
  destination := 495
  witness := ⟨#[2, 4, 3, 0, 1], #[3, 4, 0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2177 in the degree row witness data. -/
noncomputable def m2177 : CheckedMaskMove where
  level := 4
  source := 1875
  destination := 762
  witness := ⟨#[2, 1, 0, 4, 5, 3], #[2, 1, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2178 in the degree row witness data. -/
noncomputable def m2178 : CheckedMaskMove where
  level := 4
  source := 1879
  destination := 1781
  witness := ⟨#[1, 2, 0, 3, 5, 4], #[2, 0, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2179 in the degree row witness data. -/
noncomputable def m2179 : CheckedMaskMove where
  level := 4
  source := 1987
  destination := 254
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2180 in the degree row witness data. -/
noncomputable def m2180 : CheckedMaskMove where
  level := 4
  source := 1987
  destination := 254
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2181 in the degree row witness data. -/
noncomputable def m2181 : CheckedMaskMove where
  level := 4
  source := 1987
  destination := 254
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2182 in the degree row witness data. -/
noncomputable def m2182 : CheckedMaskMove where
  level := 4
  source := 1987
  destination := 254
  witness := ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2183 in the degree row witness data. -/
noncomputable def m2183 : CheckedMaskMove where
  level := 4
  source := 1987
  destination := 254
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2184 in the degree row witness data. -/
noncomputable def m2184 : CheckedMaskMove where
  level := 4
  source := 1987
  destination := 254
  witness := ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2185 in the degree row witness data. -/
noncomputable def m2185 : CheckedMaskMove where
  level := 4
  source := 1991
  destination := 766
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2186 in the degree row witness data. -/
noncomputable def m2186 : CheckedMaskMove where
  level := 4
  source := 2003
  destination := 958
  witness := ⟨#[2, 0, 1, 4, 5, 3], #[1, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2187 in the degree row witness data. -/
noncomputable def m2187 : CheckedMaskMove where
  level := 4
  source := 2003
  destination := 958
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2188 in the degree row witness data. -/
noncomputable def m2188 : CheckedMaskMove where
  level := 4
  source := 2007
  destination := 1917
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2189 in the degree row witness data. -/
noncomputable def m2189 : CheckedMaskMove where
  level := 4
  source := 5971
  destination := 5941
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2190 in the degree row witness data. -/
noncomputable def m2190 : CheckedMaskMove where
  level := 4
  source := 5971
  destination := 5941
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2191 in the degree row witness data. -/
noncomputable def m2191 : CheckedMaskMove where
  level := 4
  source := 5971
  destination := 5941
  witness := ⟨#[2, 3, 1, 0, 5, 4], #[3, 2, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2192 in the degree row witness data. -/
noncomputable def m2192 : CheckedMaskMove where
  level := 4
  source := 5971
  destination := 5941
  witness := ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2193 in the degree row witness data. -/
noncomputable def m2193 : CheckedMaskMove where
  level := 4
  source := 5975
  destination := 5943
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2194 in the degree row witness data. -/
noncomputable def m2194 : CheckedMaskMove where
  level := 4
  source := 5975
  destination := 5943
  witness := ⟨#[2, 3, 1, 0, 5, 4], #[3, 2, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2195 in the degree row witness data. -/
noncomputable def m2195 : CheckedMaskMove where
  level := 4
  source := 6083
  destination := 766
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2196 in the degree row witness data. -/
noncomputable def m2196 : CheckedMaskMove where
  level := 4
  source := 6083
  destination := 766
  witness := ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2197 in the degree row witness data. -/
noncomputable def m2197 : CheckedMaskMove where
  level := 4
  source := 6087
  destination := 1789
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2198 in the degree row witness data. -/
noncomputable def m2198 : CheckedMaskMove where
  level := 4
  source := 6087
  destination := 1789
  witness := ⟨#[4, 0, 2, 1, 3, 5], #[1, 3, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2199 in the degree row witness data. -/
noncomputable def m2199 : CheckedMaskMove where
  level := 4
  source := 6099
  destination := 5949
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2200 in the degree row witness data. -/
noncomputable def m2200 : CheckedMaskMove where
  level := 4
  source := 6099
  destination := 5949
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2201 in the degree row witness data. -/
noncomputable def m2201 : CheckedMaskMove where
  level := 4
  source := 6103
  destination := 6011
  witness := ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2202 in the degree row witness data. -/
noncomputable def m2202 : CheckedMaskMove where
  level := 4
  source := 6103
  destination := 6011
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2203 in the degree row witness data. -/
noncomputable def m2203 : CheckedMaskMove where
  level := 4
  source := 10067
  destination := 1788
  witness := ⟨#[3, 1, 0, 4, 5, 2], #[2, 1, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2204 in the degree row witness data. -/
noncomputable def m2204 : CheckedMaskMove where
  level := 4
  source := 10067
  destination := 1788
  witness := ⟨#[3, 2, 0, 4, 5, 1], #[2, 5, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2205 in the degree row witness data. -/
noncomputable def m2205 : CheckedMaskMove where
  level := 4
  source := 10067
  destination := 1788
  witness := ⟨#[4, 1, 0, 3, 5, 2], #[2, 1, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2206 in the degree row witness data. -/
noncomputable def m2206 : CheckedMaskMove where
  level := 4
  source := 10067
  destination := 1788
  witness := ⟨#[4, 2, 0, 3, 5, 1], #[2, 5, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2207 in the degree row witness data. -/
noncomputable def m2207 : CheckedMaskMove where
  level := 4
  source := 10071
  destination := 5875
  witness := ⟨#[1, 3, 0, 2, 5, 4], #[2, 0, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2208 in the degree row witness data. -/
noncomputable def m2208 : CheckedMaskMove where
  level := 4
  source := 10071
  destination := 5875
  witness := ⟨#[1, 4, 0, 2, 5, 3], #[2, 0, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2209 in the degree row witness data. -/
noncomputable def m2209 : CheckedMaskMove where
  level := 4
  source := 10179
  destination := 958
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2210 in the degree row witness data. -/
noncomputable def m2210 : CheckedMaskMove where
  level := 4
  source := 10179
  destination := 958
  witness := ⟨#[5, 0, 1, 2, 4, 3], #[1, 2, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2211 in the degree row witness data. -/
noncomputable def m2211 : CheckedMaskMove where
  level := 4
  source := 10183
  destination := 1917
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2212 in the degree row witness data. -/
noncomputable def m2212 : CheckedMaskMove where
  level := 4
  source := 10195
  destination := 2014
  witness := ⟨#[3, 0, 1, 4, 5, 2], #[1, 2, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2213 in the degree row witness data. -/
noncomputable def m2213 : CheckedMaskMove where
  level := 4
  source := 10195
  destination := 2014
  witness := ⟨#[4, 0, 1, 3, 5, 2], #[1, 2, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2214 in the degree row witness data. -/
noncomputable def m2214 : CheckedMaskMove where
  level := 4
  source := 10199
  destination := 6014
  witness := ⟨#[2, 0, 1, 3, 5, 4], #[1, 2, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2215 in the degree row witness data. -/
noncomputable def m2215 : CheckedMaskMove where
  level := 4
  source := 14163
  destination := 5949
  witness := ⟨#[2, 3, 1, 0, 5, 4], #[3, 2, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2216 in the degree row witness data. -/
noncomputable def m2216 : CheckedMaskMove where
  level := 4
  source := 14163
  destination := 5949
  witness := ⟨#[2, 4, 1, 0, 5, 3], #[3, 2, 0, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2217 in the degree row witness data. -/
noncomputable def m2217 : CheckedMaskMove where
  level := 4
  source := 14167
  destination := 5951
  witness := ⟨#[2, 3, 1, 0, 5, 4], #[3, 2, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2218 in the degree row witness data. -/
noncomputable def m2218 : CheckedMaskMove where
  level := 4
  source := 14167
  destination := 5951
  witness := ⟨#[2, 4, 1, 0, 5, 3], #[3, 2, 0, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2219 in the degree row witness data. -/
noncomputable def m2219 : CheckedMaskMove where
  level := 4
  source := 14275
  destination := 1917
  witness := ⟨#[4, 0, 2, 1, 3, 5], #[1, 3, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2220 in the degree row witness data. -/
noncomputable def m2220 : CheckedMaskMove where
  level := 4
  source := 14279
  destination := 2015
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2221 in the degree row witness data. -/
noncomputable def m2221 : CheckedMaskMove where
  level := 4
  source := 14279
  destination := 2015
  witness := ⟨#[4, 1, 2, 0, 3, 5], #[3, 1, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2222 in the degree row witness data. -/
noncomputable def m2222 : CheckedMaskMove where
  level := 4
  source := 14291
  destination := 7101
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2223 in the degree row witness data. -/
noncomputable def m2223 : CheckedMaskMove where
  level := 4
  source := 14291
  destination := 7101
  witness := ⟨#[3, 0, 2, 1, 5, 4], #[1, 3, 2, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2224 in the degree row witness data. -/
noncomputable def m2224 : CheckedMaskMove where
  level := 4
  source := 14295
  destination := 7103
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2225 in the degree row witness data. -/
noncomputable def m2225 : CheckedMaskMove where
  level := 4
  source := 14295
  destination := 7103
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2226 in the degree row witness data. -/
noncomputable def m2226 : CheckedMaskMove where
  level := 4
  source := 919
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2227 in the degree row witness data. -/
noncomputable def m2227 : CheckedMaskMove where
  level := 4
  source := 919
  destination := 761
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2228 in the degree row witness data. -/
noncomputable def m2228 : CheckedMaskMove where
  level := 4
  source := 923
  destination := 923
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2229 in the degree row witness data. -/
noncomputable def m2229 : CheckedMaskMove where
  level := 4
  source := 923
  destination := 923
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2230 in the degree row witness data. -/
noncomputable def m2230 : CheckedMaskMove where
  level := 4
  source := 1991
  destination := 766
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2231 in the degree row witness data. -/
noncomputable def m2231 : CheckedMaskMove where
  level := 4
  source := 2951
  destination := 762
  witness := ⟨#[2, 0, 1, 3, 5, 4], #[1, 2, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2232 in the degree row witness data. -/
noncomputable def m2232 : CheckedMaskMove where
  level := 4
  source := 2955
  destination := 762
  witness := ⟨#[2, 1, 0, 5, 3, 4], #[2, 1, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2233 in the degree row witness data. -/
noncomputable def m2233 : CheckedMaskMove where
  level := 4
  source := 9111
  destination := 1781
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2234 in the degree row witness data. -/
noncomputable def m2234 : CheckedMaskMove where
  level := 4
  source := 9115
  destination := 1885
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2235 in the degree row witness data. -/
noncomputable def m2235 : CheckedMaskMove where
  level := 4
  source := 10071
  destination := 5875
  witness := ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2236 in the degree row witness data. -/
noncomputable def m2236 : CheckedMaskMove where
  level := 4
  source := 10071
  destination := 5875
  witness := ⟨#[2, 4, 0, 1, 5, 3], #[2, 3, 0, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2237 in the degree row witness data. -/
noncomputable def m2237 : CheckedMaskMove where
  level := 4
  source := 10199
  destination := 6014
  witness := ⟨#[3, 0, 1, 2, 5, 4], #[1, 2, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2238 in the degree row witness data. -/
noncomputable def m2238 : CheckedMaskMove where
  level := 4
  source := 11143
  destination := 1788
  witness := ⟨#[3, 0, 1, 2, 5, 4], #[1, 2, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2239 in the degree row witness data. -/
noncomputable def m2239 : CheckedMaskMove where
  level := 4
  source := 11143
  destination := 1788
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2240 in the degree row witness data. -/
noncomputable def m2240 : CheckedMaskMove where
  level := 4
  source := 11147
  destination := 5941
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2241 in the degree row witness data. -/
noncomputable def m2241 : CheckedMaskMove where
  level := 4
  source := 11147
  destination := 5941
  witness := ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2242 in the degree row witness data. -/
noncomputable def m2242 : CheckedMaskMove where
  level := 4
  source := 11147
  destination := 5941
  witness := ⟨#[2, 3, 1, 5, 4, 0], #[5, 2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2243 in the degree row witness data. -/
noncomputable def m2243 : CheckedMaskMove where
  level := 4
  source := 11147
  destination := 5941
  witness := ⟨#[3, 2, 0, 5, 4, 1], #[2, 5, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2244 in the degree row witness data. -/
noncomputable def m2244 : CheckedMaskMove where
  level := 4
  source := 17303
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2245 in the degree row witness data. -/
noncomputable def m2245 : CheckedMaskMove where
  level := 4
  source := 17303
  destination := 5911
  witness := ⟨#[0, 2, 5, 1, 4, 3], #[0, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2246 in the degree row witness data. -/
noncomputable def m2246 : CheckedMaskMove where
  level := 4
  source := 17303
  destination := 5911
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2247 in the degree row witness data. -/
noncomputable def m2247 : CheckedMaskMove where
  level := 4
  source := 17307
  destination := 5873
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2248 in the degree row witness data. -/
noncomputable def m2248 : CheckedMaskMove where
  level := 4
  source := 17307
  destination := 5873
  witness := ⟨#[1, 2, 0, 5, 4, 3], #[2, 0, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2249 in the degree row witness data. -/
noncomputable def m2249 : CheckedMaskMove where
  level := 4
  source := 17307
  destination := 5873
  witness := ⟨#[1, 3, 0, 5, 4, 2], #[2, 0, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2250 in the degree row witness data. -/
noncomputable def m2250 : CheckedMaskMove where
  level := 4
  source := 19335
  destination := 5941
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2251 in the degree row witness data. -/
noncomputable def m2251 : CheckedMaskMove where
  level := 4
  source := 19335
  destination := 5941
  witness := ⟨#[1, 2, 0, 5, 4, 3], #[2, 0, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2252 in the degree row witness data. -/
noncomputable def m2252 : CheckedMaskMove where
  level := 4
  source := 19335
  destination := 5941
  witness := ⟨#[3, 0, 2, 4, 5, 1], #[1, 5, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2253 in the degree row witness data. -/
noncomputable def m2253 : CheckedMaskMove where
  level := 4
  source := 19339
  destination := 1788
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2254 in the degree row witness data. -/
noncomputable def m2254 : CheckedMaskMove where
  level := 4
  source := 19339
  destination := 1788
  witness := ⟨#[3, 2, 0, 5, 1, 4], #[2, 4, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2255 in the degree row witness data. -/
noncomputable def m2255 : CheckedMaskMove where
  level := 4
  source := 19339
  destination := 1788
  witness := ⟨#[4, 1, 0, 5, 2, 3], #[2, 1, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2256 in the degree row witness data. -/
noncomputable def m2256 : CheckedMaskMove where
  level := 4
  source := 25495
  destination := 5943
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2257 in the degree row witness data. -/
noncomputable def m2257 : CheckedMaskMove where
  level := 4
  source := 25495
  destination := 5943
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2258 in the degree row witness data. -/
noncomputable def m2258 : CheckedMaskMove where
  level := 4
  source := 25499
  destination := 5950
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2259 in the degree row witness data. -/
noncomputable def m2259 : CheckedMaskMove where
  level := 4
  source := 25499
  destination := 5950
  witness := ⟨#[2, 3, 1, 5, 4, 0], #[5, 2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2260 in the degree row witness data. -/
noncomputable def m2260 : CheckedMaskMove where
  level := 4
  source := 27527
  destination := 5949
  witness := ⟨#[2, 1, 3, 4, 5, 0], #[5, 1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2261 in the degree row witness data. -/
noncomputable def m2261 : CheckedMaskMove where
  level := 4
  source := 27531
  destination := 5949
  witness := ⟨#[2, 3, 1, 5, 4, 0], #[5, 2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2262 in the degree row witness data. -/
noncomputable def m2262 : CheckedMaskMove where
  level := 4
  source := 27531
  destination := 5949
  witness := ⟨#[2, 4, 1, 5, 3, 0], #[5, 2, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2263 in the degree row witness data. -/
noncomputable def m2263 : CheckedMaskMove where
  level := 5
  source := 11559
  destination := 6890
  witness := ⟨#[2, 0, 1, 3, 6, 5, 4], #[1, 2, 0, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2264 in the degree row witness data. -/
noncomputable def m2264 : CheckedMaskMove where
  level := 5
  source := 11559
  destination := 6890
  witness := ⟨#[2, 1, 0, 4, 5, 6, 3], #[2, 1, 0, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2265 in the degree row witness data. -/
noncomputable def m2265 : CheckedMaskMove where
  level := 5
  source := 11563
  destination := 6641
  witness := ⟨#[1, 2, 0, 5, 3, 6, 4], #[2, 0, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2266 in the degree row witness data. -/
noncomputable def m2266 : CheckedMaskMove where
  level := 5
  source := 11563
  destination := 6641
  witness := ⟨#[1, 2, 0, 5, 4, 6, 3], #[2, 0, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2267 in the degree row witness data. -/
noncomputable def m2267 : CheckedMaskMove where
  level := 5
  source := 11563
  destination := 6641
  witness := ⟨#[1, 2, 0, 6, 3, 5, 4], #[2, 0, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2268 in the degree row witness data. -/
noncomputable def m2268 : CheckedMaskMove where
  level := 5
  source := 12039
  destination := 2554
  witness := ⟨#[2, 0, 1, 3, 5, 4, 6], #[1, 2, 0, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2269 in the degree row witness data. -/
noncomputable def m2269 : CheckedMaskMove where
  level := 5
  source := 12039
  destination := 2554
  witness := ⟨#[2, 0, 1, 3, 6, 4, 5], #[1, 2, 0, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2270 in the degree row witness data. -/
noncomputable def m2270 : CheckedMaskMove where
  level := 5
  source := 12043
  destination := 2926
  witness := ⟨#[2, 0, 1, 5, 3, 4, 6], #[1, 2, 0, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2271 in the degree row witness data. -/
noncomputable def m2271 : CheckedMaskMove where
  level := 5
  source := 12071
  destination := 6905
  witness := ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2272 in the degree row witness data. -/
noncomputable def m2272 : CheckedMaskMove where
  level := 5
  source := 12075
  destination := 7154
  witness := ⟨#[2, 1, 0, 6, 3, 5, 4], #[2, 1, 0, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2273 in the degree row witness data. -/
noncomputable def m2273 : CheckedMaskMove where
  level := 5
  source := 12075
  destination := 7154
  witness := ⟨#[2, 1, 0, 6, 4, 5, 3], #[2, 1, 0, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2274 in the degree row witness data. -/
noncomputable def m2274 : CheckedMaskMove where
  level := 5
  source := 77095
  destination := 39665
  witness := ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2275 in the degree row witness data. -/
noncomputable def m2275 : CheckedMaskMove where
  level := 5
  source := 77099
  destination := 40499
  witness := ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2276 in the degree row witness data. -/
noncomputable def m2276 : CheckedMaskMove where
  level := 5
  source := 77099
  destination := 40499
  witness := ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2277 in the degree row witness data. -/
noncomputable def m2277 : CheckedMaskMove where
  level := 5
  source := 77099
  destination := 40499
  witness := ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2278 in the degree row witness data. -/
noncomputable def m2278 : CheckedMaskMove where
  level := 5
  source := 77575
  destination := 6652
  witness := ⟨#[3, 0, 1, 2, 5, 4, 6], #[1, 2, 3, 0, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2279 in the degree row witness data. -/
noncomputable def m2279 : CheckedMaskMove where
  level := 5
  source := 77575
  destination := 6652
  witness := ⟨#[3, 0, 1, 2, 6, 4, 5], #[1, 2, 3, 0, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2280 in the degree row witness data. -/
noncomputable def m2280 : CheckedMaskMove where
  level := 5
  source := 77575
  destination := 6652
  witness := ⟨#[4, 0, 1, 2, 5, 3, 6], #[1, 2, 3, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2281 in the degree row witness data. -/
noncomputable def m2281 : CheckedMaskMove where
  level := 5
  source := 77579
  destination := 39541
  witness := ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2282 in the degree row witness data. -/
noncomputable def m2282 : CheckedMaskMove where
  level := 5
  source := 77607
  destination := 39673
  witness := ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2283 in the degree row witness data. -/
noncomputable def m2283 : CheckedMaskMove where
  level := 5
  source := 77611
  destination := 40565
  witness := ⟨#[0, 1, 3, 4, 5, 2, 6], #[0, 1, 5, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2284 in the degree row witness data. -/
noncomputable def m2284 : CheckedMaskMove where
  level := 5
  source := 77611
  destination := 40565
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2285 in the degree row witness data. -/
noncomputable def m2285 : CheckedMaskMove where
  level := 5
  source := 77611
  destination := 40565
  witness := ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2286 in the degree row witness data. -/
noncomputable def m2286 : CheckedMaskMove where
  level := 5
  source := 77611
  destination := 40565
  witness := ⟨#[1, 0, 2, 4, 6, 3, 5], #[1, 0, 2, 5, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2287 in the degree row witness data. -/
noncomputable def m2287 : CheckedMaskMove where
  level := 5
  source := 142631
  destination := 39658
  witness := ⟨#[2, 0, 1, 3, 6, 5, 4], #[1, 2, 0, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2288 in the degree row witness data. -/
noncomputable def m2288 : CheckedMaskMove where
  level := 5
  source := 142631
  destination := 39658
  witness := ⟨#[2, 1, 0, 4, 5, 6, 3], #[2, 1, 0, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2289 in the degree row witness data. -/
noncomputable def m2289 : CheckedMaskMove where
  level := 5
  source := 142635
  destination := 39666
  witness := ⟨#[2, 3, 0, 5, 4, 6, 1], #[2, 6, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2290 in the degree row witness data. -/
noncomputable def m2290 : CheckedMaskMove where
  level := 5
  source := 143111
  destination := 6908
  witness := ⟨#[3, 0, 1, 2, 6, 5, 4], #[1, 2, 3, 0, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2291 in the degree row witness data. -/
noncomputable def m2291 : CheckedMaskMove where
  level := 5
  source := 143111
  destination := 6908
  witness := ⟨#[3, 0, 2, 1, 6, 4, 5], #[1, 3, 2, 0, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2292 in the degree row witness data. -/
noncomputable def m2292 : CheckedMaskMove where
  level := 5
  source := 143115
  destination := 42234
  witness := ⟨#[2, 0, 1, 3, 5, 6, 4], #[1, 2, 0, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2293 in the degree row witness data. -/
noncomputable def m2293 : CheckedMaskMove where
  level := 5
  source := 143143
  destination := 39674
  witness := ⟨#[2, 0, 1, 3, 6, 5, 4], #[1, 2, 0, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2294 in the degree row witness data. -/
noncomputable def m2294 : CheckedMaskMove where
  level := 5
  source := 143147
  destination := 44406
  witness := ⟨#[2, 0, 1, 4, 5, 6, 3], #[1, 2, 0, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2295 in the degree row witness data. -/
noncomputable def m2295 : CheckedMaskMove where
  level := 5
  source := 208167
  destination := 44012
  witness := ⟨#[3, 0, 2, 1, 6, 5, 4], #[1, 3, 2, 0, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2296 in the degree row witness data. -/
noncomputable def m2296 : CheckedMaskMove where
  level := 5
  source := 208171
  destination := 48693
  witness := ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2297 in the degree row witness data. -/
noncomputable def m2297 : CheckedMaskMove where
  level := 5
  source := 208647
  destination := 7164
  witness := ⟨#[3, 0, 2, 1, 6, 4, 5], #[1, 3, 2, 0, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2298 in the degree row witness data. -/
noncomputable def m2298 : CheckedMaskMove where
  level := 5
  source := 208647
  destination := 7164
  witness := ⟨#[4, 0, 2, 1, 6, 3, 5], #[1, 3, 2, 5, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2299 in the degree row witness data. -/
noncomputable def m2299 : CheckedMaskMove where
  level := 5
  source := 208651
  destination := 44474
  witness := ⟨#[2, 0, 3, 1, 5, 4, 6], #[1, 3, 0, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2300 in the degree row witness data. -/
noncomputable def m2300 : CheckedMaskMove where
  level := 5
  source := 208679
  destination := 44026
  witness := ⟨#[2, 0, 3, 1, 6, 4, 5], #[1, 3, 0, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2301 in the degree row witness data. -/
noncomputable def m2301 : CheckedMaskMove where
  level := 5
  source := 208683
  destination := 48825
  witness := ⟨#[0, 1, 4, 2, 6, 3, 5], #[0, 1, 3, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2302 in the degree row witness data. -/
noncomputable def m2302 : CheckedMaskMove where
  level := 5
  source := 208683
  destination := 48825
  witness := ⟨#[1, 0, 3, 2, 6, 4, 5], #[1, 0, 3, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2303 in the degree row witness data. -/
noncomputable def m2303 : CheckedMaskMove where
  level := 5
  source := 273703
  destination := 44339
  witness := ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2304 in the degree row witness data. -/
noncomputable def m2304 : CheckedMaskMove where
  level := 5
  source := 273703
  destination := 44339
  witness := ⟨#[0, 2, 1, 6, 3, 4, 5], #[0, 2, 1, 4, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2305 in the degree row witness data. -/
noncomputable def m2305 : CheckedMaskMove where
  level := 5
  source := 273707
  destination := 39666
  witness := ⟨#[2, 3, 0, 6, 1, 5, 4], #[2, 4, 0, 1, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2306 in the degree row witness data. -/
noncomputable def m2306 : CheckedMaskMove where
  level := 5
  source := 274183
  destination := 39541
  witness := ⟨#[3, 0, 2, 4, 5, 1, 6], #[1, 5, 2, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2307 in the degree row witness data. -/
noncomputable def m2307 : CheckedMaskMove where
  level := 5
  source := 274187
  destination := 7086
  witness := ⟨#[3, 0, 1, 5, 2, 4, 6], #[1, 2, 4, 0, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2308 in the degree row witness data. -/
noncomputable def m2308 : CheckedMaskMove where
  level := 5
  source := 274187
  destination := 7086
  witness := ⟨#[4, 0, 1, 5, 2, 3, 6], #[1, 2, 4, 5, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2309 in the degree row witness data. -/
noncomputable def m2309 : CheckedMaskMove where
  level := 5
  source := 274215
  destination := 44467
  witness := ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2310 in the degree row witness data. -/
noncomputable def m2310 : CheckedMaskMove where
  level := 5
  source := 274215
  destination := 44467
  witness := ⟨#[1, 0, 3, 4, 5, 2, 6], #[1, 0, 5, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2311 in the degree row witness data. -/
noncomputable def m2311 : CheckedMaskMove where
  level := 5
  source := 274219
  destination := 44010
  witness := ⟨#[2, 1, 0, 6, 3, 4, 5], #[2, 1, 0, 4, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2312 in the degree row witness data. -/
noncomputable def m2312 : CheckedMaskMove where
  level := 5
  source := 339239
  destination := 48561
  witness := ⟨#[1, 0, 3, 4, 5, 2, 6], #[1, 0, 5, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2313 in the degree row witness data. -/
noncomputable def m2313 : CheckedMaskMove where
  level := 5
  source := 339243
  destination := 48693
  witness := ⟨#[0, 1, 3, 4, 5, 2, 6], #[0, 1, 5, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2314 in the degree row witness data. -/
noncomputable def m2314 : CheckedMaskMove where
  level := 5
  source := 339719
  destination := 39673
  witness := ⟨#[4, 0, 2, 3, 5, 1, 6], #[1, 5, 2, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2315 in the degree row witness data. -/
noncomputable def m2315 : CheckedMaskMove where
  level := 5
  source := 339723
  destination := 43885
  witness := ⟨#[3, 0, 2, 5, 4, 1, 6], #[1, 5, 2, 0, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2316 in the degree row witness data. -/
noncomputable def m2316 : CheckedMaskMove where
  level := 5
  source := 339751
  destination := 48563
  witness := ⟨#[1, 0, 3, 4, 5, 2, 6], #[1, 0, 5, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2317 in the degree row witness data. -/
noncomputable def m2317 : CheckedMaskMove where
  level := 5
  source := 339751
  destination := 48563
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2318 in the degree row witness data. -/
noncomputable def m2318 : CheckedMaskMove where
  level := 5
  source := 339755
  destination := 48757
  witness := ⟨#[0, 1, 3, 4, 5, 2, 6], #[0, 1, 5, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2319 in the degree row witness data. -/
noncomputable def m2319 : CheckedMaskMove where
  level := 5
  source := 404775
  destination := 113970
  witness := ⟨#[2, 0, 4, 3, 6, 1, 5], #[1, 5, 0, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2320 in the degree row witness data. -/
noncomputable def m2320 : CheckedMaskMove where
  level := 5
  source := 404775
  destination := 113970
  witness := ⟨#[2, 4, 0, 5, 1, 6, 3], #[2, 4, 0, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2321 in the degree row witness data. -/
noncomputable def m2321 : CheckedMaskMove where
  level := 5
  source := 404779
  destination := 48564
  witness := ⟨#[3, 4, 0, 5, 1, 6, 2], #[2, 4, 6, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2322 in the degree row witness data. -/
noncomputable def m2322 : CheckedMaskMove where
  level := 5
  source := 404779
  destination := 48564
  witness := ⟨#[3, 4, 0, 6, 2, 5, 1], #[2, 6, 4, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2323 in the degree row witness data. -/
noncomputable def m2323 : CheckedMaskMove where
  level := 5
  source := 405255
  destination := 44474
  witness := ⟨#[4, 0, 3, 1, 5, 2, 6], #[1, 3, 5, 2, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2324 in the degree row witness data. -/
noncomputable def m2324 : CheckedMaskMove where
  level := 5
  source := 405259
  destination := 59066
  witness := ⟨#[5, 0, 1, 3, 2, 6, 4], #[1, 2, 4, 3, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2325 in the degree row witness data. -/
noncomputable def m2325 : CheckedMaskMove where
  level := 5
  source := 405259
  destination := 59066
  witness := ⟨#[6, 0, 1, 3, 2, 5, 4], #[1, 2, 4, 3, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2326 in the degree row witness data. -/
noncomputable def m2326 : CheckedMaskMove where
  level := 5
  source := 405287
  destination := 113971
  witness := ⟨#[2, 0, 4, 3, 6, 1, 5], #[1, 5, 0, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2327 in the degree row witness data. -/
noncomputable def m2327 : CheckedMaskMove where
  level := 5
  source := 405291
  destination := 114040
  witness := ⟨#[4, 2, 0, 6, 3, 5, 1], #[2, 6, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2328 in the degree row witness data. -/
noncomputable def m2328 : CheckedMaskMove where
  level := 5
  source := 470311
  destination := 114036
  witness := ⟨#[2, 1, 5, 3, 6, 0, 4], #[5, 1, 0, 3, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2329 in the degree row witness data. -/
noncomputable def m2329 : CheckedMaskMove where
  level := 5
  source := 470311
  destination := 114036
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2330 in the degree row witness data. -/
noncomputable def m2330 : CheckedMaskMove where
  level := 5
  source := 470315
  destination := 120444
  witness := ⟨#[0, 3, 6, 2, 5, 1, 4], #[0, 5, 3, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2331 in the degree row witness data. -/
noncomputable def m2331 : CheckedMaskMove where
  level := 5
  source := 470791
  destination := 44538
  witness := ⟨#[4, 0, 3, 1, 5, 2, 6], #[1, 3, 5, 2, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2332 in the degree row witness data. -/
noncomputable def m2332 : CheckedMaskMove where
  level := 5
  source := 470795
  destination := 111990
  witness := ⟨#[3, 0, 4, 1, 5, 2, 6], #[1, 3, 5, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2333 in the degree row witness data. -/
noncomputable def m2333 : CheckedMaskMove where
  level := 5
  source := 470823
  destination := 114037
  witness := ⟨#[2, 1, 5, 3, 6, 0, 4], #[5, 1, 0, 3, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2334 in the degree row witness data. -/
noncomputable def m2334 : CheckedMaskMove where
  level := 5
  source := 470823
  destination := 114037
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2335 in the degree row witness data. -/
noncomputable def m2335 : CheckedMaskMove where
  level := 5
  source := 470827
  destination := 120570
  witness := ⟨#[0, 2, 5, 3, 6, 1, 4], #[0, 5, 1, 3, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2336 in the degree row witness data. -/
noncomputable def m2336 : CheckedMaskMove where
  level := 5
  source := 535847
  destination := 39665
  witness := ⟨#[1, 2, 0, 5, 4, 6, 3], #[2, 0, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2337 in the degree row witness data. -/
noncomputable def m2337 : CheckedMaskMove where
  level := 5
  source := 535847
  destination := 39665
  witness := ⟨#[1, 3, 0, 5, 4, 6, 2], #[2, 0, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2338 in the degree row witness data. -/
noncomputable def m2338 : CheckedMaskMove where
  level := 5
  source := 535851
  destination := 39409
  witness := ⟨#[1, 2, 0, 5, 3, 6, 4], #[2, 0, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2339 in the degree row witness data. -/
noncomputable def m2339 : CheckedMaskMove where
  level := 5
  source := 535851
  destination := 39409
  witness := ⟨#[1, 2, 0, 5, 4, 6, 3], #[2, 0, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2340 in the degree row witness data. -/
noncomputable def m2340 : CheckedMaskMove where
  level := 5
  source := 535851
  destination := 39409
  witness := ⟨#[1, 2, 0, 6, 3, 5, 4], #[2, 0, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2341 in the degree row witness data. -/
noncomputable def m2341 : CheckedMaskMove where
  level := 5
  source := 535851
  destination := 39409
  witness := ⟨#[1, 3, 0, 5, 4, 6, 2], #[2, 0, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2342 in the degree row witness data. -/
noncomputable def m2342 : CheckedMaskMove where
  level := 5
  source := 536327
  destination := 42422
  witness := ⟨#[3, 0, 1, 4, 2, 6, 5], #[1, 2, 4, 0, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2343 in the degree row witness data. -/
noncomputable def m2343 : CheckedMaskMove where
  level := 5
  source := 536327
  destination := 42422
  witness := ⟨#[3, 0, 1, 4, 5, 6, 2], #[1, 2, 6, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2344 in the degree row witness data. -/
noncomputable def m2344 : CheckedMaskMove where
  level := 5
  source := 536331
  destination := 7156
  witness := ⟨#[3, 1, 0, 6, 2, 5, 4], #[2, 1, 4, 0, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2345 in the degree row witness data. -/
noncomputable def m2345 : CheckedMaskMove where
  level := 5
  source := 536359
  destination := 44470
  witness := ⟨#[3, 0, 1, 4, 5, 6, 2], #[1, 2, 6, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2346 in the degree row witness data. -/
noncomputable def m2346 : CheckedMaskMove where
  level := 5
  source := 536363
  destination := 39922
  witness := ⟨#[2, 1, 0, 6, 3, 5, 4], #[2, 1, 0, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2347 in the degree row witness data. -/
noncomputable def m2347 : CheckedMaskMove where
  level := 5
  source := 536363
  destination := 39922
  witness := ⟨#[2, 1, 0, 6, 4, 5, 3], #[2, 1, 0, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2348 in the degree row witness data. -/
noncomputable def m2348 : CheckedMaskMove where
  level := 5
  source := 601383
  destination := 113961
  witness := ⟨#[4, 2, 0, 1, 5, 6, 3], #[2, 3, 1, 6, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2349 in the degree row witness data. -/
noncomputable def m2349 : CheckedMaskMove where
  level := 5
  source := 601383
  destination := 113961
  witness := ⟨#[4, 3, 0, 1, 5, 6, 2], #[2, 3, 6, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2350 in the degree row witness data. -/
noncomputable def m2350 : CheckedMaskMove where
  level := 5
  source := 601387
  destination := 375843
  witness := ⟨#[2, 3, 0, 1, 4, 6, 5], #[2, 3, 0, 1, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2351 in the degree row witness data. -/
noncomputable def m2351 : CheckedMaskMove where
  level := 5
  source := 601387
  destination := 375843
  witness := ⟨#[2, 3, 0, 1, 5, 6, 4], #[2, 3, 0, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2352 in the degree row witness data. -/
noncomputable def m2352 : CheckedMaskMove where
  level := 5
  source := 601387
  destination := 375843
  witness := ⟨#[2, 3, 0, 6, 4, 1, 5], #[2, 5, 0, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2353 in the degree row witness data. -/
noncomputable def m2353 : CheckedMaskMove where
  level := 5
  source := 601387
  destination := 375843
  witness := ⟨#[2, 4, 0, 1, 5, 6, 3], #[2, 3, 0, 6, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2354 in the degree row witness data. -/
noncomputable def m2354 : CheckedMaskMove where
  level := 5
  source := 601863
  destination := 59004
  witness := ⟨#[5, 0, 1, 2, 3, 6, 4], #[1, 2, 3, 4, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2355 in the degree row witness data. -/
noncomputable def m2355 : CheckedMaskMove where
  level := 5
  source := 601863
  destination := 59004
  witness := ⟨#[5, 0, 1, 2, 4, 6, 3], #[1, 2, 3, 6, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2356 in the degree row witness data. -/
noncomputable def m2356 : CheckedMaskMove where
  level := 5
  source := 601863
  destination := 59004
  witness := ⟨#[6, 0, 1, 2, 3, 5, 4], #[1, 2, 3, 4, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2357 in the degree row witness data. -/
noncomputable def m2357 : CheckedMaskMove where
  level := 5
  source := 601867
  destination := 48693
  witness := ⟨#[5, 0, 2, 4, 1, 3, 6], #[1, 4, 2, 5, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2358 in the degree row witness data. -/
noncomputable def m2358 : CheckedMaskMove where
  level := 5
  source := 601895
  destination := 113977
  witness := ⟨#[4, 0, 2, 3, 6, 5, 1], #[1, 6, 2, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2359 in the degree row witness data. -/
noncomputable def m2359 : CheckedMaskMove where
  level := 5
  source := 601899
  destination := 375909
  witness := ⟨#[2, 3, 1, 6, 4, 0, 5], #[5, 2, 0, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2360 in the degree row witness data. -/
noncomputable def m2360 : CheckedMaskMove where
  level := 5
  source := 601899
  destination := 375909
  witness := ⟨#[2, 3, 1, 6, 5, 0, 4], #[5, 2, 0, 1, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2361 in the degree row witness data. -/
noncomputable def m2361 : CheckedMaskMove where
  level := 5
  source := 601899
  destination := 375909
  witness := ⟨#[3, 2, 0, 6, 4, 1, 5], #[2, 5, 1, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2362 in the degree row witness data. -/
noncomputable def m2362 : CheckedMaskMove where
  level := 5
  source := 601899
  destination := 375909
  witness := ⟨#[3, 2, 0, 6, 5, 1, 4], #[2, 5, 1, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2363 in the degree row witness data. -/
noncomputable def m2363 : CheckedMaskMove where
  level := 5
  source := 666919
  destination := 44012
  witness := ⟨#[3, 2, 0, 4, 5, 6, 1], #[2, 6, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2364 in the degree row witness data. -/
noncomputable def m2364 : CheckedMaskMove where
  level := 5
  source := 666923
  destination := 39922
  witness := ⟨#[2, 3, 0, 5, 4, 6, 1], #[2, 6, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2365 in the degree row witness data. -/
noncomputable def m2365 : CheckedMaskMove where
  level := 5
  source := 667399
  destination := 44474
  witness := ⟨#[4, 0, 1, 3, 5, 6, 2], #[1, 2, 6, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2366 in the degree row witness data. -/
noncomputable def m2366 : CheckedMaskMove where
  level := 5
  source := 667403
  destination := 44536
  witness := ⟨#[4, 1, 0, 5, 3, 6, 2], #[2, 1, 6, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2367 in the degree row witness data. -/
noncomputable def m2367 : CheckedMaskMove where
  level := 5
  source := 667431
  destination := 48565
  witness := ⟨#[3, 0, 2, 4, 6, 5, 1], #[1, 6, 2, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2368 in the degree row witness data. -/
noncomputable def m2368 : CheckedMaskMove where
  level := 5
  source := 667435
  destination := 48628
  witness := ⟨#[3, 1, 0, 5, 4, 6, 2], #[2, 1, 6, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2369 in the degree row witness data. -/
noncomputable def m2369 : CheckedMaskMove where
  level := 5
  source := 667435
  destination := 48628
  witness := ⟨#[3, 2, 0, 6, 4, 5, 1], #[2, 6, 1, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2370 in the degree row witness data. -/
noncomputable def m2370 : CheckedMaskMove where
  level := 5
  source := 732455
  destination := 113963
  witness := ⟨#[4, 1, 3, 2, 6, 5, 0], #[6, 1, 3, 2, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2371 in the degree row witness data. -/
noncomputable def m2371 : CheckedMaskMove where
  level := 5
  source := 732455
  destination := 113963
  witness := ⟨#[4, 3, 1, 0, 5, 6, 2], #[3, 2, 6, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2372 in the degree row witness data. -/
noncomputable def m2372 : CheckedMaskMove where
  level := 5
  source := 732459
  destination := 375909
  witness := ⟨#[2, 4, 1, 0, 5, 6, 3], #[3, 2, 0, 6, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2373 in the degree row witness data. -/
noncomputable def m2373 : CheckedMaskMove where
  level := 5
  source := 732459
  destination := 375909
  witness := ⟨#[3, 4, 0, 1, 5, 6, 2], #[2, 3, 6, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2374 in the degree row witness data. -/
noncomputable def m2374 : CheckedMaskMove where
  level := 5
  source := 732935
  destination := 59132
  witness := ⟨#[5, 0, 2, 1, 4, 6, 3], #[1, 3, 2, 6, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2375 in the degree row witness data. -/
noncomputable def m2375 : CheckedMaskMove where
  level := 5
  source := 732935
  destination := 59132
  witness := ⟨#[6, 0, 2, 1, 4, 5, 3], #[1, 3, 2, 6, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2376 in the degree row witness data. -/
noncomputable def m2376 : CheckedMaskMove where
  level := 5
  source := 732939
  destination := 120444
  witness := ⟨#[4, 0, 2, 1, 3, 6, 5], #[1, 3, 2, 4, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2377 in the degree row witness data. -/
noncomputable def m2377 : CheckedMaskMove where
  level := 5
  source := 732939
  destination := 120444
  witness := ⟨#[5, 0, 1, 2, 3, 6, 4], #[1, 2, 3, 4, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2378 in the degree row witness data. -/
noncomputable def m2378 : CheckedMaskMove where
  level := 5
  source := 732967
  destination := 114041
  witness := ⟨#[4, 0, 3, 2, 6, 5, 1], #[1, 6, 3, 2, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2379 in the degree row witness data. -/
noncomputable def m2379 : CheckedMaskMove where
  level := 5
  source := 732971
  destination := 380275
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2380 in the degree row witness data. -/
noncomputable def m2380 : CheckedMaskMove where
  level := 5
  source := 732971
  destination := 380275
  witness := ⟨#[0, 2, 5, 4, 6, 3, 1], #[0, 6, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2381 in the degree row witness data. -/
noncomputable def m2381 : CheckedMaskMove where
  level := 5
  source := 732971
  destination := 380275
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2382 in the degree row witness data. -/
noncomputable def m2382 : CheckedMaskMove where
  level := 5
  source := 732971
  destination := 380275
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2383 in the degree row witness data. -/
noncomputable def m2383 : CheckedMaskMove where
  level := 5
  source := 797991
  destination := 48561
  witness := ⟨#[1, 3, 0, 6, 2, 5, 4], #[2, 0, 4, 1, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2384 in the degree row witness data. -/
noncomputable def m2384 : CheckedMaskMove where
  level := 5
  source := 797991
  destination := 48561
  witness := ⟨#[1, 4, 0, 6, 2, 5, 3], #[2, 0, 4, 6, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2385 in the degree row witness data. -/
noncomputable def m2385 : CheckedMaskMove where
  level := 5
  source := 797995
  destination := 39922
  witness := ⟨#[2, 3, 0, 6, 1, 5, 4], #[2, 4, 0, 1, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2386 in the degree row witness data. -/
noncomputable def m2386 : CheckedMaskMove where
  level := 5
  source := 797995
  destination := 39922
  witness := ⟨#[2, 4, 0, 6, 1, 5, 3], #[2, 4, 0, 6, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2387 in the degree row witness data. -/
noncomputable def m2387 : CheckedMaskMove where
  level := 5
  source := 798471
  destination := 48693
  witness := ⟨#[3, 0, 2, 4, 1, 5, 6], #[1, 4, 2, 0, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2388 in the degree row witness data. -/
noncomputable def m2388 : CheckedMaskMove where
  level := 5
  source := 798475
  destination := 15340
  witness := ⟨#[3, 1, 0, 6, 2, 4, 5], #[2, 1, 4, 0, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2389 in the degree row witness data. -/
noncomputable def m2389 : CheckedMaskMove where
  level := 5
  source := 798475
  destination := 15340
  witness := ⟨#[4, 1, 0, 6, 2, 3, 5], #[2, 1, 4, 5, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2390 in the degree row witness data. -/
noncomputable def m2390 : CheckedMaskMove where
  level := 5
  source := 798503
  destination := 113971
  witness := ⟨#[0, 2, 1, 6, 3, 4, 5], #[0, 2, 1, 4, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2391 in the degree row witness data. -/
noncomputable def m2391 : CheckedMaskMove where
  level := 5
  source := 798507
  destination := 48116
  witness := ⟨#[3, 1, 0, 6, 2, 5, 4], #[2, 1, 4, 0, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2392 in the degree row witness data. -/
noncomputable def m2392 : CheckedMaskMove where
  level := 5
  source := 863527
  destination := 378106
  witness := ⟨#[0, 2, 4, 5, 1, 3, 6], #[0, 4, 1, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2393 in the degree row witness data. -/
noncomputable def m2393 : CheckedMaskMove where
  level := 5
  source := 863527
  destination := 378106
  witness := ⟨#[0, 4, 2, 6, 3, 1, 5], #[0, 5, 2, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2394 in the degree row witness data. -/
noncomputable def m2394 : CheckedMaskMove where
  level := 5
  source := 863527
  destination := 378106
  witness := ⟨#[0, 6, 4, 5, 1, 3, 2], #[0, 4, 6, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2395 in the degree row witness data. -/
noncomputable def m2395 : CheckedMaskMove where
  level := 5
  source := 863531
  destination := 375909
  witness := ⟨#[2, 4, 1, 6, 3, 0, 5], #[5, 2, 0, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2396 in the degree row witness data. -/
noncomputable def m2396 : CheckedMaskMove where
  level := 5
  source := 863531
  destination := 375909
  witness := ⟨#[3, 4, 0, 6, 2, 1, 5], #[2, 5, 4, 0, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2397 in the degree row witness data. -/
noncomputable def m2397 : CheckedMaskMove where
  level := 5
  source := 863531
  destination := 375909
  witness := ⟨#[3, 5, 0, 6, 2, 1, 4], #[2, 5, 4, 0, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2398 in the degree row witness data. -/
noncomputable def m2398 : CheckedMaskMove where
  level := 5
  source := 864007
  destination := 113977
  witness := ⟨#[5, 0, 2, 3, 1, 4, 6], #[1, 4, 2, 3, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2399 in the degree row witness data. -/
noncomputable def m2399 : CheckedMaskMove where
  level := 5
  source := 864011
  destination := 48821
  witness := ⟨#[5, 0, 2, 4, 1, 3, 6], #[1, 4, 2, 5, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end
