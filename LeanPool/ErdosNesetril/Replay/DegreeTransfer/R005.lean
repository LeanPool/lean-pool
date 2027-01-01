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
namespace EN.Certificate.DegreeTransfer.R005

/-- The checked relabeling at position 1600 in the degree transfer data. -/
noncomputable def r1600 : CheckedMaskMove where
  level := 5
  source := 1198555
  destination := 48565
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1601 in the degree transfer data. -/
noncomputable def r1601 : CheckedMaskMove where
  level := 5
  source := 1591771
  destination := 48822
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1602 in the degree transfer data. -/
noncomputable def r1602 : CheckedMaskMove where
  level := 5
  source := 1722843
  destination := 48892
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1603 in the degree transfer data. -/
noncomputable def r1603 : CheckedMaskMove where
  level := 5
  source := 133595
  destination := 6894
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1604 in the degree transfer data. -/
noncomputable def r1604 : CheckedMaskMove where
  level := 5
  source := 657883
  destination := 43894
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1605 in the degree transfer data. -/
noncomputable def r1605 : CheckedMaskMove where
  level := 5
  source := 1182171
  destination := 44473
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1606 in the degree transfer data. -/
noncomputable def r1606 : CheckedMaskMove where
  level := 5
  source := 1706459
  destination := 48826
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1607 in the degree transfer data. -/
noncomputable def r1607 : CheckedMaskMove where
  level := 5
  source := 526811
  destination := 39527
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1608 in the degree transfer data. -/
noncomputable def r1608 : CheckedMaskMove where
  level := 5
  source := 1575387
  destination := 48694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1609 in the degree transfer data. -/
noncomputable def r1609 : CheckedMaskMove where
  level := 5
  source := 1051099
  destination := 42221
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1610 in the degree transfer data. -/
noncomputable def r1610 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1611 in the degree transfer data. -/
noncomputable def r1611 : CheckedMaskMove where
  level := 5
  source := 527835
  destination := 41959
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1612 in the degree transfer data. -/
noncomputable def r1612 : CheckedMaskMove where
  level := 5
  source := 1052155
  destination := 42487
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1613 in the degree transfer data. -/
noncomputable def r1613 : CheckedMaskMove where
  level := 5
  source := 1068539
  destination := 44535
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1614 in the degree transfer data. -/
noncomputable def r1614 : CheckedMaskMove where
  level := 5
  source := 18939
  destination := 6907
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1615 in the degree transfer data. -/
noncomputable def r1615 : CheckedMaskMove where
  level := 5
  source := 543227
  destination := 43887
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1616 in the degree transfer data. -/
noncomputable def r1616 : CheckedMaskMove where
  level := 5
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1617 in the degree transfer data. -/
noncomputable def r1617 : CheckedMaskMove where
  level := 5
  source := 1199611
  destination := 48631
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1618 in the degree transfer data. -/
noncomputable def r1618 : CheckedMaskMove where
  level := 5
  source := 18907
  destination := 6891
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1619 in the degree transfer data. -/
noncomputable def r1619 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.DegreeTransfer.R005
