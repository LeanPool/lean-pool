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

/- ENReplay.RowMoves000325.P012 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 4800 in the degree row witness data. -/
noncomputable def m4800 : CheckedMaskMove where
  level := 5
  source := 1550359
  destination := 7927
  witness := ⟨#[2, 4, 3, 1, 6, 0, 5], #[5, 3, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4801 in the degree row witness data. -/
noncomputable def m4801 : CheckedMaskMove where
  level := 5
  source := 1550375
  destination := 15341
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4802 in the degree row witness data. -/
noncomputable def m4802 : CheckedMaskMove where
  level := 5
  source := 1615895
  destination := 43821
  witness := ⟨#[0, 6, 4, 1, 5, 3, 2], #[0, 3, 6, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4803 in the degree row witness data. -/
noncomputable def m4803 : CheckedMaskMove where
  level := 5
  source := 1615895
  destination := 43821
  witness := ⟨#[0, 6, 4, 3, 2, 1, 5], #[0, 5, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4804 in the degree row witness data. -/
noncomputable def m4804 : CheckedMaskMove where
  level := 5
  source := 1615911
  destination := 43815
  witness := ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4805 in the degree row witness data. -/
noncomputable def m4805 : CheckedMaskMove where
  level := 5
  source := 1615911
  destination := 43815
  witness := ⟨#[0, 6, 3, 2, 5, 4, 1], #[0, 6, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4806 in the degree row witness data. -/
noncomputable def m4806 : CheckedMaskMove where
  level := 5
  source := 1681431
  destination := 43891
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4807 in the degree row witness data. -/
noncomputable def m4807 : CheckedMaskMove where
  level := 5
  source := 1681431
  destination := 43891
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4808 in the degree row witness data. -/
noncomputable def m4808 : CheckedMaskMove where
  level := 5
  source := 1681447
  destination := 43893
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4809 in the degree row witness data. -/
noncomputable def m4809 : CheckedMaskMove where
  level := 5
  source := 1746967
  destination := 43885
  witness := ⟨#[0, 6, 4, 1, 5, 3, 2], #[0, 3, 6, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4810 in the degree row witness data. -/
noncomputable def m4810 : CheckedMaskMove where
  level := 5
  source := 1746983
  destination := 43879
  witness := ⟨#[0, 6, 3, 2, 5, 4, 1], #[0, 6, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4811 in the degree row witness data. -/
noncomputable def m4811 : CheckedMaskMove where
  level := 5
  source := 1812503
  destination := 44013
  witness := ⟨#[0, 6, 4, 1, 5, 3, 2], #[0, 3, 6, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4812 in the degree row witness data. -/
noncomputable def m4812 : CheckedMaskMove where
  level := 5
  source := 1812519
  destination := 44011
  witness := ⟨#[0, 6, 4, 1, 5, 3, 2], #[0, 3, 6, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4813 in the degree row witness data. -/
noncomputable def m4813 : CheckedMaskMove where
  level := 5
  source := 1878039
  destination := 43885
  witness := ⟨#[0, 6, 4, 3, 2, 1, 5], #[0, 5, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4814 in the degree row witness data. -/
noncomputable def m4814 : CheckedMaskMove where
  level := 5
  source := 1878055
  destination := 43900
  witness := ⟨#[0, 6, 3, 4, 1, 2, 5], #[0, 4, 5, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4815 in the degree row witness data. -/
noncomputable def m4815 : CheckedMaskMove where
  level := 5
  source := 1878055
  destination := 43900
  witness := ⟨#[0, 6, 4, 3, 2, 1, 5], #[0, 5, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4816 in the degree row witness data. -/
noncomputable def m4816 : CheckedMaskMove where
  level := 5
  source := 1943575
  destination := 44013
  witness := ⟨#[0, 6, 4, 3, 2, 1, 5], #[0, 5, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4817 in the degree row witness data. -/
noncomputable def m4817 : CheckedMaskMove where
  level := 5
  source := 1943591
  destination := 44026
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4818 in the degree row witness data. -/
noncomputable def m4818 : CheckedMaskMove where
  level := 5
  source := 2009111
  destination := 48051
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4819 in the degree row witness data. -/
noncomputable def m4819 : CheckedMaskMove where
  level := 5
  source := 2009111
  destination := 48051
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4820 in the degree row witness data. -/
noncomputable def m4820 : CheckedMaskMove where
  level := 5
  source := 2009111
  destination := 48051
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4821 in the degree row witness data. -/
noncomputable def m4821 : CheckedMaskMove where
  level := 5
  source := 2009111
  destination := 48051
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4822 in the degree row witness data. -/
noncomputable def m4822 : CheckedMaskMove where
  level := 5
  source := 2009127
  destination := 48053
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4823 in the degree row witness data. -/
noncomputable def m4823 : CheckedMaskMove where
  level := 5
  source := 2074647
  destination := 48115
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4824 in the degree row witness data. -/
noncomputable def m4824 : CheckedMaskMove where
  level := 5
  source := 2074647
  destination := 48115
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4825 in the degree row witness data. -/
noncomputable def m4825 : CheckedMaskMove where
  level := 5
  source := 2074647
  destination := 48115
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4826 in the degree row witness data. -/
noncomputable def m4826 : CheckedMaskMove where
  level := 5
  source := 2074647
  destination := 48115
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4827 in the degree row witness data. -/
noncomputable def m4827 : CheckedMaskMove where
  level := 5
  source := 2074663
  destination := 48117
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4828 in the degree row witness data. -/
noncomputable def m4828 : CheckedMaskMove where
  level := 3
  source := 675
  destination := 62
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4829 in the degree row witness data. -/
noncomputable def m4829 : CheckedMaskMove where
  level := 3
  source := 675
  destination := 62
  witness := ⟨#[1, 3, 2, 0, 4], #[3, 0, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4830 in the degree row witness data. -/
noncomputable def m4830 : CheckedMaskMove where
  level := 3
  source := 683
  destination := 126
  witness := ⟨#[1, 3, 4, 0, 2], #[3, 0, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4831 in the degree row witness data. -/
noncomputable def m4831 : CheckedMaskMove where
  level := 3
  source := 683
  destination := 126
  witness := ⟨#[1, 4, 3, 0, 2], #[3, 0, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4832 in the degree row witness data. -/
noncomputable def m4832 : CheckedMaskMove where
  level := 3
  source := 707
  destination := 220
  witness := ⟨#[1, 2, 4, 0, 3], #[3, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4833 in the degree row witness data. -/
noncomputable def m4833 : CheckedMaskMove where
  level := 3
  source := 707
  destination := 220
  witness := ⟨#[1, 4, 2, 3, 0], #[4, 0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4834 in the degree row witness data. -/
noncomputable def m4834 : CheckedMaskMove where
  level := 4
  source := 17431
  destination := 126
  witness := ⟨#[0, 4, 3, 5, 1, 2], #[0, 4, 5, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4835 in the degree row witness data. -/
noncomputable def m4835 : CheckedMaskMove where
  level := 4
  source := 17431
  destination := 126
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4836 in the degree row witness data. -/
noncomputable def m4836 : CheckedMaskMove where
  level := 4
  source := 17431
  destination := 126
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4837 in the degree row witness data. -/
noncomputable def m4837 : CheckedMaskMove where
  level := 4
  source := 17543
  destination := 246
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4838 in the degree row witness data. -/
noncomputable def m4838 : CheckedMaskMove where
  level := 4
  source := 17543
  destination := 246
  witness := ⟨#[0, 3, 2, 5, 1, 4], #[0, 4, 2, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4839 in the degree row witness data. -/
noncomputable def m4839 : CheckedMaskMove where
  level := 4
  source := 17543
  destination := 246
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4840 in the degree row witness data. -/
noncomputable def m4840 : CheckedMaskMove where
  level := 4
  source := 17543
  destination := 246
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4841 in the degree row witness data. -/
noncomputable def m4841 : CheckedMaskMove where
  level := 4
  source := 17559
  destination := 254
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4842 in the degree row witness data. -/
noncomputable def m4842 : CheckedMaskMove where
  level := 4
  source := 17559
  destination := 254
  witness := ⟨#[0, 2, 4, 5, 1, 3], #[0, 4, 1, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4843 in the degree row witness data. -/
noncomputable def m4843 : CheckedMaskMove where
  level := 4
  source := 17559
  destination := 254
  witness := ⟨#[0, 3, 2, 5, 1, 4], #[0, 4, 2, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4844 in the degree row witness data. -/
noncomputable def m4844 : CheckedMaskMove where
  level := 4
  source := 17559
  destination := 254
  witness := ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4845 in the degree row witness data. -/
noncomputable def m4845 : CheckedMaskMove where
  level := 4
  source := 17559
  destination := 254
  witness := ⟨#[0, 4, 2, 5, 1, 3], #[0, 4, 2, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4846 in the degree row witness data. -/
noncomputable def m4846 : CheckedMaskMove where
  level := 4
  source := 17559
  destination := 254
  witness := ⟨#[0, 4, 3, 5, 1, 2], #[0, 4, 5, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4847 in the degree row witness data. -/
noncomputable def m4847 : CheckedMaskMove where
  level := 4
  source := 17671
  destination := 700
  witness := ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4848 in the degree row witness data. -/
noncomputable def m4848 : CheckedMaskMove where
  level := 4
  source := 17671
  destination := 700
  witness := ⟨#[0, 4, 3, 5, 2, 1], #[0, 5, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4849 in the degree row witness data. -/
noncomputable def m4849 : CheckedMaskMove where
  level := 4
  source := 21527
  destination := 254
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4850 in the degree row witness data. -/
noncomputable def m4850 : CheckedMaskMove where
  level := 4
  source := 21527
  destination := 254
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4851 in the degree row witness data. -/
noncomputable def m4851 : CheckedMaskMove where
  level := 4
  source := 21527
  destination := 254
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4852 in the degree row witness data. -/
noncomputable def m4852 : CheckedMaskMove where
  level := 4
  source := 21527
  destination := 254
  witness := ⟨#[0, 5, 4, 3, 1, 2], #[0, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4853 in the degree row witness data. -/
noncomputable def m4853 : CheckedMaskMove where
  level := 4
  source := 21639
  destination := 254
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4854 in the degree row witness data. -/
noncomputable def m4854 : CheckedMaskMove where
  level := 4
  source := 21639
  destination := 254
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4855 in the degree row witness data. -/
noncomputable def m4855 : CheckedMaskMove where
  level := 4
  source := 21639
  destination := 254
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4856 in the degree row witness data. -/
noncomputable def m4856 : CheckedMaskMove where
  level := 4
  source := 21639
  destination := 254
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4857 in the degree row witness data. -/
noncomputable def m4857 : CheckedMaskMove where
  level := 4
  source := 21639
  destination := 254
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4858 in the degree row witness data. -/
noncomputable def m4858 : CheckedMaskMove where
  level := 4
  source := 21639
  destination := 254
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4859 in the degree row witness data. -/
noncomputable def m4859 : CheckedMaskMove where
  level := 4
  source := 21655
  destination := 510
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4860 in the degree row witness data. -/
noncomputable def m4860 : CheckedMaskMove where
  level := 4
  source := 21655
  destination := 510
  witness := ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4861 in the degree row witness data. -/
noncomputable def m4861 : CheckedMaskMove where
  level := 4
  source := 21655
  destination := 510
  witness := ⟨#[0, 2, 4, 5, 1, 3], #[0, 4, 1, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4862 in the degree row witness data. -/
noncomputable def m4862 : CheckedMaskMove where
  level := 4
  source := 21655
  destination := 510
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4863 in the degree row witness data. -/
noncomputable def m4863 : CheckedMaskMove where
  level := 4
  source := 21655
  destination := 510
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4864 in the degree row witness data. -/
noncomputable def m4864 : CheckedMaskMove where
  level := 4
  source := 21655
  destination := 510
  witness := ⟨#[0, 4, 2, 5, 1, 3], #[0, 4, 2, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4865 in the degree row witness data. -/
noncomputable def m4865 : CheckedMaskMove where
  level := 4
  source := 21655
  destination := 510
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4866 in the degree row witness data. -/
noncomputable def m4866 : CheckedMaskMove where
  level := 4
  source := 21655
  destination := 510
  witness := ⟨#[0, 4, 3, 5, 1, 2], #[0, 4, 5, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4867 in the degree row witness data. -/
noncomputable def m4867 : CheckedMaskMove where
  level := 4
  source := 21655
  destination := 510
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4868 in the degree row witness data. -/
noncomputable def m4868 : CheckedMaskMove where
  level := 4
  source := 21767
  destination := 956
  witness := ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4869 in the degree row witness data. -/
noncomputable def m4869 : CheckedMaskMove where
  level := 4
  source := 21767
  destination := 956
  witness := ⟨#[0, 3, 5, 4, 1, 2], #[0, 4, 5, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4870 in the degree row witness data. -/
noncomputable def m4870 : CheckedMaskMove where
  level := 4
  source := 21767
  destination := 956
  witness := ⟨#[1, 2, 4, 5, 0, 3], #[4, 0, 1, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4871 in the degree row witness data. -/
noncomputable def m4871 : CheckedMaskMove where
  level := 4
  source := 21767
  destination := 956
  witness := ⟨#[1, 2, 5, 4, 0, 3], #[4, 0, 1, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4872 in the degree row witness data. -/
noncomputable def m4872 : CheckedMaskMove where
  level := 4
  source := 25735
  destination := 956
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4873 in the degree row witness data. -/
noncomputable def m4873 : CheckedMaskMove where
  level := 4
  source := 25735
  destination := 956
  witness := ⟨#[0, 5, 4, 3, 1, 2], #[0, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4874 in the degree row witness data. -/
noncomputable def m4874 : CheckedMaskMove where
  level := 4
  source := 25735
  destination := 956
  witness := ⟨#[1, 4, 5, 2, 0, 3], #[4, 0, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4875 in the degree row witness data. -/
noncomputable def m4875 : CheckedMaskMove where
  level := 4
  source := 25735
  destination := 956
  witness := ⟨#[1, 5, 4, 2, 0, 3], #[4, 0, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4876 in the degree row witness data. -/
noncomputable def m4876 : CheckedMaskMove where
  level := 4
  source := 25751
  destination := 958
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4877 in the degree row witness data. -/
noncomputable def m4877 : CheckedMaskMove where
  level := 4
  source := 25751
  destination := 958
  witness := ⟨#[0, 5, 4, 3, 1, 2], #[0, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4878 in the degree row witness data. -/
noncomputable def m4878 : CheckedMaskMove where
  level := 4
  source := 25863
  destination := 956
  witness := ⟨#[0, 4, 3, 5, 2, 1], #[0, 5, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4879 in the degree row witness data. -/
noncomputable def m4879 : CheckedMaskMove where
  level := 4
  source := 25863
  destination := 956
  witness := ⟨#[0, 5, 3, 4, 2, 1], #[0, 5, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4880 in the degree row witness data. -/
noncomputable def m4880 : CheckedMaskMove where
  level := 4
  source := 25863
  destination := 956
  witness := ⟨#[1, 4, 2, 5, 3, 0], #[5, 0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4881 in the degree row witness data. -/
noncomputable def m4881 : CheckedMaskMove where
  level := 4
  source := 25863
  destination := 956
  witness := ⟨#[1, 5, 2, 4, 3, 0], #[5, 0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4882 in the degree row witness data. -/
noncomputable def m4882 : CheckedMaskMove where
  level := 4
  source := 29719
  destination := 766
  witness := ⟨#[0, 5, 4, 3, 1, 2], #[0, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4883 in the degree row witness data. -/
noncomputable def m4883 : CheckedMaskMove where
  level := 4
  source := 29831
  destination := 958
  witness := ⟨#[1, 4, 5, 2, 0, 3], #[4, 0, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4884 in the degree row witness data. -/
noncomputable def m4884 : CheckedMaskMove where
  level := 4
  source := 29831
  destination := 958
  witness := ⟨#[1, 5, 4, 2, 0, 3], #[4, 0, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4885 in the degree row witness data. -/
noncomputable def m4885 : CheckedMaskMove where
  level := 4
  source := 29847
  destination := 1022
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4886 in the degree row witness data. -/
noncomputable def m4886 : CheckedMaskMove where
  level := 4
  source := 29847
  destination := 1022
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4887 in the degree row witness data. -/
noncomputable def m4887 : CheckedMaskMove where
  level := 4
  source := 29847
  destination := 1022
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4888 in the degree row witness data. -/
noncomputable def m4888 : CheckedMaskMove where
  level := 4
  source := 29847
  destination := 1022
  witness := ⟨#[0, 5, 4, 3, 1, 2], #[0, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4889 in the degree row witness data. -/
noncomputable def m4889 : CheckedMaskMove where
  level := 4
  source := 29847
  destination := 1022
  witness := ⟨#[1, 4, 5, 3, 0, 2], #[4, 0, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4890 in the degree row witness data. -/
noncomputable def m4890 : CheckedMaskMove where
  level := 4
  source := 29847
  destination := 1022
  witness := ⟨#[1, 5, 4, 3, 0, 2], #[4, 0, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4891 in the degree row witness data. -/
noncomputable def m4891 : CheckedMaskMove where
  level := 4
  source := 29959
  destination := 1916
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4892 in the degree row witness data. -/
noncomputable def m4892 : CheckedMaskMove where
  level := 4
  source := 29959
  destination := 1916
  witness := ⟨#[0, 5, 4, 3, 2, 1], #[0, 5, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4893 in the degree row witness data. -/
noncomputable def m4893 : CheckedMaskMove where
  level := 4
  source := 17491
  destination := 922
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4894 in the degree row witness data. -/
noncomputable def m4894 : CheckedMaskMove where
  level := 4
  source := 17495
  destination := 926
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4895 in the degree row witness data. -/
noncomputable def m4895 : CheckedMaskMove where
  level := 4
  source := 17495
  destination := 926
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4896 in the degree row witness data. -/
noncomputable def m4896 : CheckedMaskMove where
  level := 4
  source := 17495
  destination := 926
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4897 in the degree row witness data. -/
noncomputable def m4897 : CheckedMaskMove where
  level := 4
  source := 17603
  destination := 693
  witness := ⟨#[2, 1, 3, 4, 0, 5], #[4, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4898 in the degree row witness data. -/
noncomputable def m4898 : CheckedMaskMove where
  level := 4
  source := 17603
  destination := 693
  witness := ⟨#[3, 0, 2, 5, 1, 4], #[1, 4, 2, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4899 in the degree row witness data. -/
noncomputable def m4899 : CheckedMaskMove where
  level := 4
  source := 17607
  destination := 762
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4900 in the degree row witness data. -/
noncomputable def m4900 : CheckedMaskMove where
  level := 4
  source := 17619
  destination := 954
  witness := ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4901 in the degree row witness data. -/
noncomputable def m4901 : CheckedMaskMove where
  level := 4
  source := 17619
  destination := 954
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4902 in the degree row witness data. -/
noncomputable def m4902 : CheckedMaskMove where
  level := 4
  source := 17619
  destination := 954
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4903 in the degree row witness data. -/
noncomputable def m4903 : CheckedMaskMove where
  level := 4
  source := 17619
  destination := 954
  witness := ⟨#[1, 2, 5, 3, 0, 4], #[4, 0, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4904 in the degree row witness data. -/
noncomputable def m4904 : CheckedMaskMove where
  level := 4
  source := 17623
  destination := 958
  witness := ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4905 in the degree row witness data. -/
noncomputable def m4905 : CheckedMaskMove where
  level := 4
  source := 17623
  destination := 958
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4906 in the degree row witness data. -/
noncomputable def m4906 : CheckedMaskMove where
  level := 4
  source := 17731
  destination := 700
  witness := ⟨#[3, 0, 2, 5, 1, 4], #[1, 4, 2, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4907 in the degree row witness data. -/
noncomputable def m4907 : CheckedMaskMove where
  level := 4
  source := 17731
  destination := 700
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4908 in the degree row witness data. -/
noncomputable def m4908 : CheckedMaskMove where
  level := 4
  source := 17735
  destination := 1881
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4909 in the degree row witness data. -/
noncomputable def m4909 : CheckedMaskMove where
  level := 4
  source := 17735
  destination := 1881
  witness := ⟨#[1, 0, 3, 5, 2, 4], #[1, 0, 4, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4910 in the degree row witness data. -/
noncomputable def m4910 : CheckedMaskMove where
  level := 4
  source := 21587
  destination := 956
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4911 in the degree row witness data. -/
noncomputable def m4911 : CheckedMaskMove where
  level := 4
  source := 21587
  destination := 956
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4912 in the degree row witness data. -/
noncomputable def m4912 : CheckedMaskMove where
  level := 4
  source := 21587
  destination := 956
  witness := ⟨#[1, 2, 5, 3, 0, 4], #[4, 0, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4913 in the degree row witness data. -/
noncomputable def m4913 : CheckedMaskMove where
  level := 4
  source := 21591
  destination := 958
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4914 in the degree row witness data. -/
noncomputable def m4914 : CheckedMaskMove where
  level := 4
  source := 21699
  destination := 701
  witness := ⟨#[2, 1, 3, 4, 0, 5], #[4, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4915 in the degree row witness data. -/
noncomputable def m4915 : CheckedMaskMove where
  level := 4
  source := 21703
  destination := 766
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4916 in the degree row witness data. -/
noncomputable def m4916 : CheckedMaskMove where
  level := 4
  source := 21703
  destination := 766
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4917 in the degree row witness data. -/
noncomputable def m4917 : CheckedMaskMove where
  level := 4
  source := 21715
  destination := 958
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4918 in the degree row witness data. -/
noncomputable def m4918 : CheckedMaskMove where
  level := 4
  source := 21715
  destination := 958
  witness := ⟨#[1, 2, 5, 3, 0, 4], #[4, 0, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4919 in the degree row witness data. -/
noncomputable def m4919 : CheckedMaskMove where
  level := 4
  source := 21719
  destination := 1022
  witness := ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4920 in the degree row witness data. -/
noncomputable def m4920 : CheckedMaskMove where
  level := 4
  source := 21719
  destination := 1022
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4921 in the degree row witness data. -/
noncomputable def m4921 : CheckedMaskMove where
  level := 4
  source := 21719
  destination := 1022
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4922 in the degree row witness data. -/
noncomputable def m4922 : CheckedMaskMove where
  level := 4
  source := 21719
  destination := 1022
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4923 in the degree row witness data. -/
noncomputable def m4923 : CheckedMaskMove where
  level := 4
  source := 21719
  destination := 1022
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4924 in the degree row witness data. -/
noncomputable def m4924 : CheckedMaskMove where
  level := 4
  source := 21719
  destination := 1022
  witness := ⟨#[1, 2, 5, 3, 0, 4], #[4, 0, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4925 in the degree row witness data. -/
noncomputable def m4925 : CheckedMaskMove where
  level := 4
  source := 21827
  destination := 956
  witness := ⟨#[2, 1, 3, 4, 0, 5], #[4, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4926 in the degree row witness data. -/
noncomputable def m4926 : CheckedMaskMove where
  level := 4
  source := 21827
  destination := 956
  witness := ⟨#[2, 1, 3, 5, 0, 4], #[4, 1, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4927 in the degree row witness data. -/
noncomputable def m4927 : CheckedMaskMove where
  level := 4
  source := 21827
  destination := 956
  witness := ⟨#[3, 0, 2, 4, 1, 5], #[1, 4, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4928 in the degree row witness data. -/
noncomputable def m4928 : CheckedMaskMove where
  level := 4
  source := 21827
  destination := 956
  witness := ⟨#[3, 0, 2, 5, 1, 4], #[1, 4, 2, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4929 in the degree row witness data. -/
noncomputable def m4929 : CheckedMaskMove where
  level := 4
  source := 21831
  destination := 1916
  witness := ⟨#[1, 2, 5, 3, 0, 4], #[4, 0, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4930 in the degree row witness data. -/
noncomputable def m4930 : CheckedMaskMove where
  level := 4
  source := 21831
  destination := 1916
  witness := ⟨#[2, 1, 4, 3, 0, 5], #[4, 1, 0, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4931 in the degree row witness data. -/
noncomputable def m4931 : CheckedMaskMove where
  level := 4
  source := 25683
  destination := 1884
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4932 in the degree row witness data. -/
noncomputable def m4932 : CheckedMaskMove where
  level := 4
  source := 25683
  destination := 1884
  witness := ⟨#[3, 1, 2, 5, 4, 0], #[5, 1, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4933 in the degree row witness data. -/
noncomputable def m4933 : CheckedMaskMove where
  level := 4
  source := 25795
  destination := 1884
  witness := ⟨#[1, 3, 5, 2, 0, 4], #[4, 0, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4934 in the degree row witness data. -/
noncomputable def m4934 : CheckedMaskMove where
  level := 4
  source := 25795
  destination := 1884
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4935 in the degree row witness data. -/
noncomputable def m4935 : CheckedMaskMove where
  level := 4
  source := 25795
  destination := 1884
  witness := ⟨#[4, 0, 2, 5, 3, 1], #[1, 5, 2, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4936 in the degree row witness data. -/
noncomputable def m4936 : CheckedMaskMove where
  level := 4
  source := 25795
  destination := 1884
  witness := ⟨#[5, 0, 1, 4, 3, 2], #[1, 2, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4937 in the degree row witness data. -/
noncomputable def m4937 : CheckedMaskMove where
  level := 4
  source := 25799
  destination := 1916
  witness := ⟨#[1, 3, 5, 2, 0, 4], #[4, 0, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4938 in the degree row witness data. -/
noncomputable def m4938 : CheckedMaskMove where
  level := 4
  source := 25799
  destination := 1916
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4939 in the degree row witness data. -/
noncomputable def m4939 : CheckedMaskMove where
  level := 4
  source := 25811
  destination := 2012
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4940 in the degree row witness data. -/
noncomputable def m4940 : CheckedMaskMove where
  level := 4
  source := 25811
  destination := 2012
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4941 in the degree row witness data. -/
noncomputable def m4941 : CheckedMaskMove where
  level := 4
  source := 25811
  destination := 2012
  witness := ⟨#[1, 3, 5, 2, 0, 4], #[4, 0, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4942 in the degree row witness data. -/
noncomputable def m4942 : CheckedMaskMove where
  level := 4
  source := 25811
  destination := 2012
  witness := ⟨#[1, 4, 5, 2, 0, 3], #[4, 0, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4943 in the degree row witness data. -/
noncomputable def m4943 : CheckedMaskMove where
  level := 4
  source := 25811
  destination := 2012
  witness := ⟨#[3, 0, 2, 5, 4, 1], #[1, 5, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4944 in the degree row witness data. -/
noncomputable def m4944 : CheckedMaskMove where
  level := 4
  source := 25811
  destination := 2012
  witness := ⟨#[3, 1, 2, 5, 4, 0], #[5, 1, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4945 in the degree row witness data. -/
noncomputable def m4945 : CheckedMaskMove where
  level := 4
  source := 25811
  destination := 2012
  witness := ⟨#[4, 0, 2, 5, 3, 1], #[1, 5, 2, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4946 in the degree row witness data. -/
noncomputable def m4946 : CheckedMaskMove where
  level := 4
  source := 25811
  destination := 2012
  witness := ⟨#[4, 1, 2, 5, 3, 0], #[5, 1, 2, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4947 in the degree row witness data. -/
noncomputable def m4947 : CheckedMaskMove where
  level := 4
  source := 25815
  destination := 2014
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4948 in the degree row witness data. -/
noncomputable def m4948 : CheckedMaskMove where
  level := 4
  source := 25815
  destination := 2014
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4949 in the degree row witness data. -/
noncomputable def m4949 : CheckedMaskMove where
  level := 4
  source := 25923
  destination := 1881
  witness := ⟨#[3, 1, 2, 5, 4, 0], #[5, 1, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4950 in the degree row witness data. -/
noncomputable def m4950 : CheckedMaskMove where
  level := 4
  source := 25923
  destination := 1881
  witness := ⟨#[4, 0, 2, 5, 3, 1], #[1, 5, 2, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4951 in the degree row witness data. -/
noncomputable def m4951 : CheckedMaskMove where
  level := 4
  source := 25927
  destination := 5948
  witness := ⟨#[0, 3, 5, 4, 1, 2], #[0, 4, 5, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4952 in the degree row witness data. -/
noncomputable def m4952 : CheckedMaskMove where
  level := 4
  source := 25927
  destination := 5948
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4953 in the degree row witness data. -/
noncomputable def m4953 : CheckedMaskMove where
  level := 4
  source := 25927
  destination := 5948
  witness := ⟨#[2, 3, 1, 4, 5, 0], #[5, 2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4954 in the degree row witness data. -/
noncomputable def m4954 : CheckedMaskMove where
  level := 4
  source := 29891
  destination := 1885
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4955 in the degree row witness data. -/
noncomputable def m4955 : CheckedMaskMove where
  level := 4
  source := 29895
  destination := 1917
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4956 in the degree row witness data. -/
noncomputable def m4956 : CheckedMaskMove where
  level := 4
  source := 29907
  destination := 2014
  witness := ⟨#[1, 3, 5, 2, 0, 4], #[4, 0, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4957 in the degree row witness data. -/
noncomputable def m4957 : CheckedMaskMove where
  level := 4
  source := 29907
  destination := 2014
  witness := ⟨#[1, 4, 5, 2, 0, 3], #[4, 0, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4958 in the degree row witness data. -/
noncomputable def m4958 : CheckedMaskMove where
  level := 4
  source := 29911
  destination := 2046
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4959 in the degree row witness data. -/
noncomputable def m4959 : CheckedMaskMove where
  level := 4
  source := 29911
  destination := 2046
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4960 in the degree row witness data. -/
noncomputable def m4960 : CheckedMaskMove where
  level := 4
  source := 29911
  destination := 2046
  witness := ⟨#[1, 3, 5, 2, 0, 4], #[4, 0, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4961 in the degree row witness data. -/
noncomputable def m4961 : CheckedMaskMove where
  level := 4
  source := 29911
  destination := 2046
  witness := ⟨#[1, 4, 5, 2, 0, 3], #[4, 0, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4962 in the degree row witness data. -/
noncomputable def m4962 : CheckedMaskMove where
  level := 4
  source := 30019
  destination := 5948
  witness := ⟨#[1, 2, 5, 3, 0, 4], #[4, 0, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4963 in the degree row witness data. -/
noncomputable def m4963 : CheckedMaskMove where
  level := 4
  source := 30019
  destination := 5948
  witness := ⟨#[1, 2, 5, 4, 0, 3], #[4, 0, 1, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4964 in the degree row witness data. -/
noncomputable def m4964 : CheckedMaskMove where
  level := 4
  source := 30019
  destination := 5948
  witness := ⟨#[5, 0, 1, 3, 2, 4], #[1, 2, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4965 in the degree row witness data. -/
noncomputable def m4965 : CheckedMaskMove where
  level := 4
  source := 30019
  destination := 5948
  witness := ⟨#[5, 0, 1, 4, 2, 3], #[1, 2, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4966 in the degree row witness data. -/
noncomputable def m4966 : CheckedMaskMove where
  level := 4
  source := 30023
  destination := 6010
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4967 in the degree row witness data. -/
noncomputable def m4967 : CheckedMaskMove where
  level := 4
  source := 30023
  destination := 6010
  witness := ⟨#[1, 3, 5, 2, 0, 4], #[4, 0, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4968 in the degree row witness data. -/
noncomputable def m4968 : CheckedMaskMove where
  level := 4
  source := 18051
  destination := 693
  witness := ⟨#[2, 3, 1, 4, 0, 5], #[4, 2, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4969 in the degree row witness data. -/
noncomputable def m4969 : CheckedMaskMove where
  level := 4
  source := 18051
  destination := 693
  witness := ⟨#[3, 2, 0, 5, 1, 4], #[2, 4, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4970 in the degree row witness data. -/
noncomputable def m4970 : CheckedMaskMove where
  level := 4
  source := 18055
  destination := 762
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4971 in the degree row witness data. -/
noncomputable def m4971 : CheckedMaskMove where
  level := 4
  source := 18067
  destination := 954
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4972 in the degree row witness data. -/
noncomputable def m4972 : CheckedMaskMove where
  level := 4
  source := 18067
  destination := 954
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4973 in the degree row witness data. -/
noncomputable def m4973 : CheckedMaskMove where
  level := 4
  source := 18067
  destination := 954
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4974 in the degree row witness data. -/
noncomputable def m4974 : CheckedMaskMove where
  level := 4
  source := 18067
  destination := 954
  witness := ⟨#[1, 5, 2, 3, 0, 4], #[4, 0, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4975 in the degree row witness data. -/
noncomputable def m4975 : CheckedMaskMove where
  level := 4
  source := 18071
  destination := 958
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4976 in the degree row witness data. -/
noncomputable def m4976 : CheckedMaskMove where
  level := 4
  source := 18071
  destination := 958
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4977 in the degree row witness data. -/
noncomputable def m4977 : CheckedMaskMove where
  level := 4
  source := 18179
  destination := 700
  witness := ⟨#[3, 2, 0, 5, 4, 1], #[2, 5, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4978 in the degree row witness data. -/
noncomputable def m4978 : CheckedMaskMove where
  level := 4
  source := 18179
  destination := 700
  witness := ⟨#[4, 1, 0, 5, 3, 2], #[2, 1, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4979 in the degree row witness data. -/
noncomputable def m4979 : CheckedMaskMove where
  level := 4
  source := 18183
  destination := 1881
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4980 in the degree row witness data. -/
noncomputable def m4980 : CheckedMaskMove where
  level := 4
  source := 18183
  destination := 1881
  witness := ⟨#[1, 3, 0, 5, 4, 2], #[2, 0, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4981 in the degree row witness data. -/
noncomputable def m4981 : CheckedMaskMove where
  level := 4
  source := 22147
  destination := 701
  witness := ⟨#[2, 3, 1, 4, 0, 5], #[4, 2, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4982 in the degree row witness data. -/
noncomputable def m4982 : CheckedMaskMove where
  level := 4
  source := 22151
  destination := 766
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4983 in the degree row witness data. -/
noncomputable def m4983 : CheckedMaskMove where
  level := 4
  source := 22151
  destination := 766
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4984 in the degree row witness data. -/
noncomputable def m4984 : CheckedMaskMove where
  level := 4
  source := 22163
  destination := 958
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4985 in the degree row witness data. -/
noncomputable def m4985 : CheckedMaskMove where
  level := 4
  source := 22163
  destination := 958
  witness := ⟨#[1, 5, 2, 3, 0, 4], #[4, 0, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4986 in the degree row witness data. -/
noncomputable def m4986 : CheckedMaskMove where
  level := 4
  source := 22167
  destination := 1022
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4987 in the degree row witness data. -/
noncomputable def m4987 : CheckedMaskMove where
  level := 4
  source := 22167
  destination := 1022
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4988 in the degree row witness data. -/
noncomputable def m4988 : CheckedMaskMove where
  level := 4
  source := 22167
  destination := 1022
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4989 in the degree row witness data. -/
noncomputable def m4989 : CheckedMaskMove where
  level := 4
  source := 22167
  destination := 1022
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4990 in the degree row witness data. -/
noncomputable def m4990 : CheckedMaskMove where
  level := 4
  source := 22167
  destination := 1022
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4991 in the degree row witness data. -/
noncomputable def m4991 : CheckedMaskMove where
  level := 4
  source := 22275
  destination := 1881
  witness := ⟨#[3, 2, 1, 5, 0, 4], #[4, 2, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4992 in the degree row witness data. -/
noncomputable def m4992 : CheckedMaskMove where
  level := 4
  source := 22275
  destination := 1881
  witness := ⟨#[4, 2, 0, 5, 1, 3], #[2, 4, 1, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4993 in the degree row witness data. -/
noncomputable def m4993 : CheckedMaskMove where
  level := 4
  source := 22279
  destination := 5948
  witness := ⟨#[0, 5, 3, 4, 2, 1], #[0, 5, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4994 in the degree row witness data. -/
noncomputable def m4994 : CheckedMaskMove where
  level := 4
  source := 22279
  destination := 5948
  witness := ⟨#[0, 5, 4, 3, 2, 1], #[0, 5, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4995 in the degree row witness data. -/
noncomputable def m4995 : CheckedMaskMove where
  level := 4
  source := 22279
  destination := 5948
  witness := ⟨#[2, 1, 3, 4, 0, 5], #[4, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4996 in the degree row witness data. -/
noncomputable def m4996 : CheckedMaskMove where
  level := 4
  source := 26131
  destination := 954
  witness := ⟨#[2, 3, 1, 4, 5, 0], #[5, 2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4997 in the degree row witness data. -/
noncomputable def m4997 : CheckedMaskMove where
  level := 4
  source := 26131
  destination := 954
  witness := ⟨#[2, 3, 1, 5, 4, 0], #[5, 2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4998 in the degree row witness data. -/
noncomputable def m4998 : CheckedMaskMove where
  level := 4
  source := 26135
  destination := 1751
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4999 in the degree row witness data. -/
noncomputable def m4999 : CheckedMaskMove where
  level := 4
  source := 26243
  destination := 1884
  witness := ⟨#[1, 5, 3, 2, 0, 4], #[4, 0, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5000 in the degree row witness data. -/
noncomputable def m5000 : CheckedMaskMove where
  level := 4
  source := 26243
  destination := 1884
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5001 in the degree row witness data. -/
noncomputable def m5001 : CheckedMaskMove where
  level := 4
  source := 26243
  destination := 1884
  witness := ⟨#[4, 2, 0, 5, 3, 1], #[2, 5, 1, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5002 in the degree row witness data. -/
noncomputable def m5002 : CheckedMaskMove where
  level := 4
  source := 26243
  destination := 1884
  witness := ⟨#[5, 1, 0, 4, 3, 2], #[2, 1, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5003 in the degree row witness data. -/
noncomputable def m5003 : CheckedMaskMove where
  level := 4
  source := 26247
  destination := 1916
  witness := ⟨#[1, 5, 3, 2, 0, 4], #[4, 0, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5004 in the degree row witness data. -/
noncomputable def m5004 : CheckedMaskMove where
  level := 4
  source := 26247
  destination := 1916
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5005 in the degree row witness data. -/
noncomputable def m5005 : CheckedMaskMove where
  level := 4
  source := 26259
  destination := 2012
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5006 in the degree row witness data. -/
noncomputable def m5006 : CheckedMaskMove where
  level := 4
  source := 26259
  destination := 2012
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5007 in the degree row witness data. -/
noncomputable def m5007 : CheckedMaskMove where
  level := 4
  source := 26259
  destination := 2012
  witness := ⟨#[1, 5, 3, 2, 0, 4], #[4, 0, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5008 in the degree row witness data. -/
noncomputable def m5008 : CheckedMaskMove where
  level := 4
  source := 26259
  destination := 2012
  witness := ⟨#[1, 5, 4, 2, 0, 3], #[4, 0, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5009 in the degree row witness data. -/
noncomputable def m5009 : CheckedMaskMove where
  level := 4
  source := 26259
  destination := 2012
  witness := ⟨#[3, 2, 0, 5, 4, 1], #[2, 5, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5010 in the degree row witness data. -/
noncomputable def m5010 : CheckedMaskMove where
  level := 4
  source := 26259
  destination := 2012
  witness := ⟨#[3, 2, 1, 5, 4, 0], #[5, 2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5011 in the degree row witness data. -/
noncomputable def m5011 : CheckedMaskMove where
  level := 4
  source := 26259
  destination := 2012
  witness := ⟨#[4, 2, 0, 5, 3, 1], #[2, 5, 1, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5012 in the degree row witness data. -/
noncomputable def m5012 : CheckedMaskMove where
  level := 4
  source := 26259
  destination := 2012
  witness := ⟨#[4, 2, 1, 5, 3, 0], #[5, 2, 1, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5013 in the degree row witness data. -/
noncomputable def m5013 : CheckedMaskMove where
  level := 4
  source := 26263
  destination := 2014
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5014 in the degree row witness data. -/
noncomputable def m5014 : CheckedMaskMove where
  level := 4
  source := 26263
  destination := 2014
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5015 in the degree row witness data. -/
noncomputable def m5015 : CheckedMaskMove where
  level := 4
  source := 26371
  destination := 956
  witness := ⟨#[2, 3, 1, 4, 5, 0], #[5, 2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5016 in the degree row witness data. -/
noncomputable def m5016 : CheckedMaskMove where
  level := 4
  source := 26371
  destination := 956
  witness := ⟨#[2, 3, 1, 5, 4, 0], #[5, 2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5017 in the degree row witness data. -/
noncomputable def m5017 : CheckedMaskMove where
  level := 4
  source := 26371
  destination := 956
  witness := ⟨#[3, 2, 0, 4, 5, 1], #[2, 5, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5018 in the degree row witness data. -/
noncomputable def m5018 : CheckedMaskMove where
  level := 4
  source := 26371
  destination := 956
  witness := ⟨#[3, 2, 0, 5, 4, 1], #[2, 5, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5019 in the degree row witness data. -/
noncomputable def m5019 : CheckedMaskMove where
  level := 4
  source := 26375
  destination := 1916
  witness := ⟨#[1, 5, 2, 3, 4, 0], #[5, 0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5020 in the degree row witness data. -/
noncomputable def m5020 : CheckedMaskMove where
  level := 4
  source := 26375
  destination := 1916
  witness := ⟨#[2, 4, 1, 3, 5, 0], #[5, 2, 0, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5021 in the degree row witness data. -/
noncomputable def m5021 : CheckedMaskMove where
  level := 4
  source := 30227
  destination := 1788
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5022 in the degree row witness data. -/
noncomputable def m5022 : CheckedMaskMove where
  level := 4
  source := 30227
  destination := 1788
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5023 in the degree row witness data. -/
noncomputable def m5023 : CheckedMaskMove where
  level := 4
  source := 30231
  destination := 1789
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5024 in the degree row witness data. -/
noncomputable def m5024 : CheckedMaskMove where
  level := 4
  source := 30339
  destination := 1885
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5025 in the degree row witness data. -/
noncomputable def m5025 : CheckedMaskMove where
  level := 4
  source := 30343
  destination := 1917
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5026 in the degree row witness data. -/
noncomputable def m5026 : CheckedMaskMove where
  level := 4
  source := 30355
  destination := 2014
  witness := ⟨#[1, 5, 3, 2, 0, 4], #[4, 0, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5027 in the degree row witness data. -/
noncomputable def m5027 : CheckedMaskMove where
  level := 4
  source := 30355
  destination := 2014
  witness := ⟨#[1, 5, 4, 2, 0, 3], #[4, 0, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5028 in the degree row witness data. -/
noncomputable def m5028 : CheckedMaskMove where
  level := 4
  source := 30359
  destination := 2046
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5029 in the degree row witness data. -/
noncomputable def m5029 : CheckedMaskMove where
  level := 4
  source := 30359
  destination := 2046
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5030 in the degree row witness data. -/
noncomputable def m5030 : CheckedMaskMove where
  level := 4
  source := 30359
  destination := 2046
  witness := ⟨#[1, 5, 3, 2, 0, 4], #[4, 0, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5031 in the degree row witness data. -/
noncomputable def m5031 : CheckedMaskMove where
  level := 4
  source := 30359
  destination := 2046
  witness := ⟨#[1, 5, 4, 2, 0, 3], #[4, 0, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5032 in the degree row witness data. -/
noncomputable def m5032 : CheckedMaskMove where
  level := 4
  source := 30467
  destination := 5948
  witness := ⟨#[1, 5, 2, 3, 4, 0], #[5, 0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5033 in the degree row witness data. -/
noncomputable def m5033 : CheckedMaskMove where
  level := 4
  source := 30467
  destination := 5948
  witness := ⟨#[1, 5, 2, 4, 3, 0], #[5, 0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5034 in the degree row witness data. -/
noncomputable def m5034 : CheckedMaskMove where
  level := 4
  source := 30467
  destination := 5948
  witness := ⟨#[5, 1, 0, 3, 4, 2], #[2, 1, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5035 in the degree row witness data. -/
noncomputable def m5035 : CheckedMaskMove where
  level := 4
  source := 30467
  destination := 5948
  witness := ⟨#[5, 1, 0, 4, 3, 2], #[2, 1, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5036 in the degree row witness data. -/
noncomputable def m5036 : CheckedMaskMove where
  level := 4
  source := 30471
  destination := 6010
  witness := ⟨#[0, 5, 4, 2, 3, 1], #[0, 5, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5037 in the degree row witness data. -/
noncomputable def m5037 : CheckedMaskMove where
  level := 4
  source := 30471
  destination := 6010
  witness := ⟨#[1, 5, 3, 2, 4, 0], #[5, 0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5038 in the degree row witness data. -/
noncomputable def m5038 : CheckedMaskMove where
  level := 4
  source := 18115
  destination := 954
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5039 in the degree row witness data. -/
noncomputable def m5039 : CheckedMaskMove where
  level := 4
  source := 18115
  destination := 954
  witness := ⟨#[4, 1, 0, 5, 2, 3], #[2, 1, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5040 in the degree row witness data. -/
noncomputable def m5040 : CheckedMaskMove where
  level := 4
  source := 18115
  destination := 954
  witness := ⟨#[5, 0, 1, 4, 2, 3], #[1, 2, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5041 in the degree row witness data. -/
noncomputable def m5041 : CheckedMaskMove where
  level := 4
  source := 18115
  destination := 954
  witness := ⟨#[5, 1, 0, 4, 2, 3], #[2, 1, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5042 in the degree row witness data. -/
noncomputable def m5042 : CheckedMaskMove where
  level := 4
  source := 18119
  destination := 1788
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5043 in the degree row witness data. -/
noncomputable def m5043 : CheckedMaskMove where
  level := 4
  source := 18119
  destination := 1788
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5044 in the degree row witness data. -/
noncomputable def m5044 : CheckedMaskMove where
  level := 4
  source := 18131
  destination := 2012
  witness := ⟨#[4, 0, 1, 5, 3, 2], #[1, 2, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5045 in the degree row witness data. -/
noncomputable def m5045 : CheckedMaskMove where
  level := 4
  source := 18131
  destination := 2012
  witness := ⟨#[4, 1, 0, 5, 3, 2], #[2, 1, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5046 in the degree row witness data. -/
noncomputable def m5046 : CheckedMaskMove where
  level := 4
  source := 18135
  destination := 2014
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5047 in the degree row witness data. -/
noncomputable def m5047 : CheckedMaskMove where
  level := 4
  source := 18135
  destination := 2014
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5048 in the degree row witness data. -/
noncomputable def m5048 : CheckedMaskMove where
  level := 4
  source := 18243
  destination := 956
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5049 in the degree row witness data. -/
noncomputable def m5049 : CheckedMaskMove where
  level := 4
  source := 18243
  destination := 956
  witness := ⟨#[4, 1, 0, 5, 3, 2], #[2, 1, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5050 in the degree row witness data. -/
noncomputable def m5050 : CheckedMaskMove where
  level := 4
  source := 18243
  destination := 956
  witness := ⟨#[5, 0, 1, 4, 2, 3], #[1, 2, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5051 in the degree row witness data. -/
noncomputable def m5051 : CheckedMaskMove where
  level := 4
  source := 18243
  destination := 956
  witness := ⟨#[5, 1, 0, 4, 3, 2], #[2, 1, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5052 in the degree row witness data. -/
noncomputable def m5052 : CheckedMaskMove where
  level := 4
  source := 18247
  destination := 5948
  witness := ⟨#[3, 0, 2, 4, 1, 5], #[1, 4, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5053 in the degree row witness data. -/
noncomputable def m5053 : CheckedMaskMove where
  level := 4
  source := 18247
  destination := 5948
  witness := ⟨#[3, 2, 0, 4, 5, 1], #[2, 5, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5054 in the degree row witness data. -/
noncomputable def m5054 : CheckedMaskMove where
  level := 4
  source := 22099
  destination := 1916
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5055 in the degree row witness data. -/
noncomputable def m5055 : CheckedMaskMove where
  level := 4
  source := 22167
  destination := 1022
  witness := ⟨#[1, 5, 2, 3, 0, 4], #[4, 0, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5056 in the degree row witness data. -/
noncomputable def m5056 : CheckedMaskMove where
  level := 4
  source := 22211
  destination := 1751
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5057 in the degree row witness data. -/
noncomputable def m5057 : CheckedMaskMove where
  level := 4
  source := 22211
  destination := 1751
  witness := ⟨#[4, 2, 1, 3, 0, 5], #[4, 2, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5058 in the degree row witness data. -/
noncomputable def m5058 : CheckedMaskMove where
  level := 4
  source := 22215
  destination := 1789
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5059 in the degree row witness data. -/
noncomputable def m5059 : CheckedMaskMove where
  level := 4
  source := 22215
  destination := 1789
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5060 in the degree row witness data. -/
noncomputable def m5060 : CheckedMaskMove where
  level := 4
  source := 22227
  destination := 2014
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5061 in the degree row witness data. -/
noncomputable def m5061 : CheckedMaskMove where
  level := 4
  source := 22227
  destination := 2014
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5062 in the degree row witness data. -/
noncomputable def m5062 : CheckedMaskMove where
  level := 4
  source := 22231
  destination := 2046
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5063 in the degree row witness data. -/
noncomputable def m5063 : CheckedMaskMove where
  level := 4
  source := 22231
  destination := 2046
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5064 in the degree row witness data. -/
noncomputable def m5064 : CheckedMaskMove where
  level := 4
  source := 22339
  destination := 1916
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5065 in the degree row witness data. -/
noncomputable def m5065 : CheckedMaskMove where
  level := 4
  source := 22339
  destination := 1916
  witness := ⟨#[5, 0, 1, 3, 2, 4], #[1, 2, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5066 in the degree row witness data. -/
noncomputable def m5066 : CheckedMaskMove where
  level := 4
  source := 22343
  destination := 6010
  witness := ⟨#[3, 1, 4, 2, 0, 5], #[4, 1, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5067 in the degree row witness data. -/
noncomputable def m5067 : CheckedMaskMove where
  level := 4
  source := 22343
  destination := 6010
  witness := ⟨#[4, 0, 3, 2, 1, 5], #[1, 4, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5068 in the degree row witness data. -/
noncomputable def m5068 : CheckedMaskMove where
  level := 4
  source := 26195
  destination := 2012
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5069 in the degree row witness data. -/
noncomputable def m5069 : CheckedMaskMove where
  level := 4
  source := 26195
  destination := 2012
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5070 in the degree row witness data. -/
noncomputable def m5070 : CheckedMaskMove where
  level := 4
  source := 26195
  destination := 2012
  witness := ⟨#[4, 2, 0, 3, 5, 1], #[2, 5, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5071 in the degree row witness data. -/
noncomputable def m5071 : CheckedMaskMove where
  level := 4
  source := 26199
  destination := 2013
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5072 in the degree row witness data. -/
noncomputable def m5072 : CheckedMaskMove where
  level := 4
  source := 26307
  destination := 2012
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5073 in the degree row witness data. -/
noncomputable def m5073 : CheckedMaskMove where
  level := 4
  source := 26307
  destination := 2012
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5074 in the degree row witness data. -/
noncomputable def m5074 : CheckedMaskMove where
  level := 4
  source := 26307
  destination := 2012
  witness := ⟨#[5, 0, 1, 3, 4, 2], #[1, 2, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5075 in the degree row witness data. -/
noncomputable def m5075 : CheckedMaskMove where
  level := 4
  source := 26307
  destination := 2012
  witness := ⟨#[5, 0, 1, 4, 3, 2], #[1, 2, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5076 in the degree row witness data. -/
noncomputable def m5076 : CheckedMaskMove where
  level := 4
  source := 26307
  destination := 2012
  witness := ⟨#[5, 1, 0, 3, 4, 2], #[2, 1, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5077 in the degree row witness data. -/
noncomputable def m5077 : CheckedMaskMove where
  level := 4
  source := 26307
  destination := 2012
  witness := ⟨#[5, 1, 0, 4, 3, 2], #[2, 1, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5078 in the degree row witness data. -/
noncomputable def m5078 : CheckedMaskMove where
  level := 4
  source := 26311
  destination := 2014
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5079 in the degree row witness data. -/
noncomputable def m5079 : CheckedMaskMove where
  level := 4
  source := 26311
  destination := 2014
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5080 in the degree row witness data. -/
noncomputable def m5080 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5081 in the degree row witness data. -/
noncomputable def m5081 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5082 in the degree row witness data. -/
noncomputable def m5082 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5083 in the degree row witness data. -/
noncomputable def m5083 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5084 in the degree row witness data. -/
noncomputable def m5084 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5085 in the degree row witness data. -/
noncomputable def m5085 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5086 in the degree row witness data. -/
noncomputable def m5086 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5087 in the degree row witness data. -/
noncomputable def m5087 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5088 in the degree row witness data. -/
noncomputable def m5088 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[2, 4, 5, 1, 0, 3], #[4, 3, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5089 in the degree row witness data. -/
noncomputable def m5089 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[2, 5, 4, 1, 0, 3], #[4, 3, 0, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5090 in the degree row witness data. -/
noncomputable def m5090 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[3, 0, 2, 5, 4, 1], #[1, 5, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5091 in the degree row witness data. -/
noncomputable def m5091 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[3, 2, 0, 5, 4, 1], #[2, 5, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5092 in the degree row witness data. -/
noncomputable def m5092 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[5, 0, 2, 3, 4, 1], #[1, 5, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5093 in the degree row witness data. -/
noncomputable def m5093 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[5, 1, 0, 3, 4, 2], #[2, 1, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5094 in the degree row witness data. -/
noncomputable def m5094 : CheckedMaskMove where
  level := 4
  source := 26327
  destination := 4061
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5095 in the degree row witness data. -/
noncomputable def m5095 : CheckedMaskMove where
  level := 4
  source := 26327
  destination := 4061
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5096 in the degree row witness data. -/
noncomputable def m5096 : CheckedMaskMove where
  level := 4
  source := 26327
  destination := 4061
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5097 in the degree row witness data. -/
noncomputable def m5097 : CheckedMaskMove where
  level := 4
  source := 26327
  destination := 4061
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5098 in the degree row witness data. -/
noncomputable def m5098 : CheckedMaskMove where
  level := 4
  source := 26327
  destination := 4061
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5099 in the degree row witness data. -/
noncomputable def m5099 : CheckedMaskMove where
  level := 4
  source := 26327
  destination := 4061
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5100 in the degree row witness data. -/
noncomputable def m5100 : CheckedMaskMove where
  level := 4
  source := 26435
  destination := 1916
  witness := ⟨#[4, 2, 0, 3, 5, 1], #[2, 5, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5101 in the degree row witness data. -/
noncomputable def m5101 : CheckedMaskMove where
  level := 4
  source := 26435
  destination := 1916
  witness := ⟨#[5, 1, 0, 3, 4, 2], #[2, 1, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5102 in the degree row witness data. -/
noncomputable def m5102 : CheckedMaskMove where
  level := 4
  source := 26439
  destination := 6010
  witness := ⟨#[3, 4, 1, 2, 5, 0], #[5, 2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5103 in the degree row witness data. -/
noncomputable def m5103 : CheckedMaskMove where
  level := 4
  source := 26439
  destination := 6010
  witness := ⟨#[4, 3, 0, 2, 5, 1], #[2, 5, 3, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5104 in the degree row witness data. -/
noncomputable def m5104 : CheckedMaskMove where
  level := 4
  source := 30291
  destination := 2014
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5105 in the degree row witness data. -/
noncomputable def m5105 : CheckedMaskMove where
  level := 4
  source := 30295
  destination := 2015
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5106 in the degree row witness data. -/
noncomputable def m5106 : CheckedMaskMove where
  level := 4
  source := 30403
  destination := 2013
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5107 in the degree row witness data. -/
noncomputable def m5107 : CheckedMaskMove where
  level := 4
  source := 30403
  destination := 2013
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5108 in the degree row witness data. -/
noncomputable def m5108 : CheckedMaskMove where
  level := 4
  source := 30403
  destination := 2013
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5109 in the degree row witness data. -/
noncomputable def m5109 : CheckedMaskMove where
  level := 4
  source := 30403
  destination := 2013
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5110 in the degree row witness data. -/
noncomputable def m5110 : CheckedMaskMove where
  level := 4
  source := 30407
  destination := 2015
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5111 in the degree row witness data. -/
noncomputable def m5111 : CheckedMaskMove where
  level := 4
  source := 30407
  destination := 2015
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5112 in the degree row witness data. -/
noncomputable def m5112 : CheckedMaskMove where
  level := 4
  source := 30419
  destination := 4061
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5113 in the degree row witness data. -/
noncomputable def m5113 : CheckedMaskMove where
  level := 4
  source := 30419
  destination := 4061
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5114 in the degree row witness data. -/
noncomputable def m5114 : CheckedMaskMove where
  level := 4
  source := 30419
  destination := 4061
  witness := ⟨#[2, 3, 5, 0, 1, 4], #[3, 4, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5115 in the degree row witness data. -/
noncomputable def m5115 : CheckedMaskMove where
  level := 4
  source := 30419
  destination := 4061
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5116 in the degree row witness data. -/
noncomputable def m5116 : CheckedMaskMove where
  level := 4
  source := 30419
  destination := 4061
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5117 in the degree row witness data. -/
noncomputable def m5117 : CheckedMaskMove where
  level := 4
  source := 30419
  destination := 4061
  witness := ⟨#[2, 4, 5, 1, 0, 3], #[4, 3, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5118 in the degree row witness data. -/
noncomputable def m5118 : CheckedMaskMove where
  level := 4
  source := 30419
  destination := 4061
  witness := ⟨#[2, 5, 3, 0, 1, 4], #[3, 4, 0, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5119 in the degree row witness data. -/
noncomputable def m5119 : CheckedMaskMove where
  level := 4
  source := 30419
  destination := 4061
  witness := ⟨#[2, 5, 4, 0, 1, 3], #[3, 4, 0, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5120 in the degree row witness data. -/
noncomputable def m5120 : CheckedMaskMove where
  level := 4
  source := 30419
  destination := 4061
  witness := ⟨#[2, 5, 4, 1, 0, 3], #[4, 3, 0, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5121 in the degree row witness data. -/
noncomputable def m5121 : CheckedMaskMove where
  level := 4
  source := 30423
  destination := 4063
  witness := ⟨#[1, 3, 4, 0, 2, 5], #[3, 0, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5122 in the degree row witness data. -/
noncomputable def m5122 : CheckedMaskMove where
  level := 4
  source := 30423
  destination := 4063
  witness := ⟨#[1, 3, 5, 0, 2, 4], #[3, 0, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5123 in the degree row witness data. -/
noncomputable def m5123 : CheckedMaskMove where
  level := 4
  source := 30423
  destination := 4063
  witness := ⟨#[1, 4, 3, 0, 2, 5], #[3, 0, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5124 in the degree row witness data. -/
noncomputable def m5124 : CheckedMaskMove where
  level := 4
  source := 30423
  destination := 4063
  witness := ⟨#[1, 4, 5, 0, 2, 3], #[3, 0, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5125 in the degree row witness data. -/
noncomputable def m5125 : CheckedMaskMove where
  level := 4
  source := 30423
  destination := 4063
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5126 in the degree row witness data. -/
noncomputable def m5126 : CheckedMaskMove where
  level := 4
  source := 30423
  destination := 4063
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5127 in the degree row witness data. -/
noncomputable def m5127 : CheckedMaskMove where
  level := 4
  source := 30531
  destination := 6010
  witness := ⟨#[5, 0, 1, 2, 3, 4], #[1, 2, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5128 in the degree row witness data. -/
noncomputable def m5128 : CheckedMaskMove where
  level := 4
  source := 30531
  destination := 6010
  witness := ⟨#[5, 1, 0, 2, 4, 3], #[2, 1, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5129 in the degree row witness data. -/
noncomputable def m5129 : CheckedMaskMove where
  level := 4
  source := 30535
  destination := 7071
  witness := ⟨#[1, 4, 5, 0, 2, 3], #[3, 0, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5130 in the degree row witness data. -/
noncomputable def m5130 : CheckedMaskMove where
  level := 4
  source := 30535
  destination := 7071
  witness := ⟨#[1, 5, 4, 0, 3, 2], #[3, 0, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5131 in the degree row witness data. -/
noncomputable def m5131 : CheckedMaskMove where
  level := 4
  source := 30535
  destination := 7071
  witness := ⟨#[2, 3, 5, 0, 1, 4], #[3, 4, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5132 in the degree row witness data. -/
noncomputable def m5132 : CheckedMaskMove where
  level := 4
  source := 30535
  destination := 7071
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5133 in the degree row witness data. -/
noncomputable def m5133 : CheckedMaskMove where
  level := 4
  source := 30535
  destination := 7071
  witness := ⟨#[4, 1, 3, 0, 2, 5], #[3, 1, 4, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5134 in the degree row witness data. -/
noncomputable def m5134 : CheckedMaskMove where
  level := 4
  source := 30535
  destination := 7071
  witness := ⟨#[4, 3, 1, 0, 5, 2], #[3, 2, 5, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5135 in the degree row witness data. -/
noncomputable def m5135 : CheckedMaskMove where
  level := 4
  source := 30535
  destination := 7071
  witness := ⟨#[5, 2, 1, 0, 4, 3], #[3, 2, 1, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5136 in the degree row witness data. -/
noncomputable def m5136 : CheckedMaskMove where
  level := 4
  source := 6923
  destination := 1884
  witness := ⟨#[0, 4, 3, 1, 5, 2], #[0, 3, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5137 in the degree row witness data. -/
noncomputable def m5137 : CheckedMaskMove where
  level := 4
  source := 6923
  destination := 1884
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5138 in the degree row witness data. -/
noncomputable def m5138 : CheckedMaskMove where
  level := 4
  source := 6923
  destination := 1884
  witness := ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5139 in the degree row witness data. -/
noncomputable def m5139 : CheckedMaskMove where
  level := 4
  source := 6923
  destination := 1884
  witness := ⟨#[3, 2, 0, 5, 1, 4], #[2, 4, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5140 in the degree row witness data. -/
noncomputable def m5140 : CheckedMaskMove where
  level := 4
  source := 6979
  destination := 954
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5141 in the degree row witness data. -/
noncomputable def m5141 : CheckedMaskMove where
  level := 4
  source := 15115
  destination := 1916
  witness := ⟨#[0, 4, 3, 1, 5, 2], #[0, 3, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5142 in the degree row witness data. -/
noncomputable def m5142 : CheckedMaskMove where
  level := 4
  source := 15115
  destination := 1916
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5143 in the degree row witness data. -/
noncomputable def m5143 : CheckedMaskMove where
  level := 4
  source := 15171
  destination := 1751
  witness := ⟨#[4, 1, 2, 0, 5, 3], #[3, 1, 2, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5144 in the degree row witness data. -/
noncomputable def m5144 : CheckedMaskMove where
  level := 4
  source := 15171
  destination := 1751
  witness := ⟨#[4, 2, 1, 0, 5, 3], #[3, 2, 1, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5145 in the degree row witness data. -/
noncomputable def m5145 : CheckedMaskMove where
  level := 4
  source := 18119
  destination := 1788
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5146 in the degree row witness data. -/
noncomputable def m5146 : CheckedMaskMove where
  level := 4
  source := 18119
  destination := 1788
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5147 in the degree row witness data. -/
noncomputable def m5147 : CheckedMaskMove where
  level := 4
  source := 18247
  destination := 5948
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5148 in the degree row witness data. -/
noncomputable def m5148 : CheckedMaskMove where
  level := 4
  source := 18247
  destination := 5948
  witness := ⟨#[4, 2, 0, 3, 5, 1], #[2, 5, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5149 in the degree row witness data. -/
noncomputable def m5149 : CheckedMaskMove where
  level := 4
  source := 22231
  destination := 2046
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5150 in the degree row witness data. -/
noncomputable def m5150 : CheckedMaskMove where
  level := 4
  source := 22231
  destination := 2046
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5151 in the degree row witness data. -/
noncomputable def m5151 : CheckedMaskMove where
  level := 4
  source := 23307
  destination := 2012
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5152 in the degree row witness data. -/
noncomputable def m5152 : CheckedMaskMove where
  level := 4
  source := 23307
  destination := 2012
  witness := ⟨#[0, 5, 4, 2, 3, 1], #[0, 5, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5153 in the degree row witness data. -/
noncomputable def m5153 : CheckedMaskMove where
  level := 4
  source := 23307
  destination := 2012
  witness := ⟨#[3, 2, 0, 5, 1, 4], #[2, 4, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5154 in the degree row witness data. -/
noncomputable def m5154 : CheckedMaskMove where
  level := 4
  source := 23307
  destination := 2012
  witness := ⟨#[3, 2, 1, 5, 0, 4], #[4, 2, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5155 in the degree row witness data. -/
noncomputable def m5155 : CheckedMaskMove where
  level := 4
  source := 23307
  destination := 2012
  witness := ⟨#[4, 2, 0, 5, 1, 3], #[2, 4, 1, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5156 in the degree row witness data. -/
noncomputable def m5156 : CheckedMaskMove where
  level := 4
  source := 23307
  destination := 2012
  witness := ⟨#[4, 2, 1, 5, 0, 3], #[4, 2, 1, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5157 in the degree row witness data. -/
noncomputable def m5157 : CheckedMaskMove where
  level := 4
  source := 23363
  destination := 2012
  witness := ⟨#[5, 0, 1, 3, 2, 4], #[1, 2, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5158 in the degree row witness data. -/
noncomputable def m5158 : CheckedMaskMove where
  level := 4
  source := 23363
  destination := 2012
  witness := ⟨#[5, 0, 1, 4, 2, 3], #[1, 2, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5159 in the degree row witness data. -/
noncomputable def m5159 : CheckedMaskMove where
  level := 4
  source := 23363
  destination := 2012
  witness := ⟨#[5, 1, 0, 4, 2, 3], #[2, 1, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5160 in the degree row witness data. -/
noncomputable def m5160 : CheckedMaskMove where
  level := 4
  source := 26199
  destination := 2013
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5161 in the degree row witness data. -/
noncomputable def m5161 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5162 in the degree row witness data. -/
noncomputable def m5162 : CheckedMaskMove where
  level := 4
  source := 26327
  destination := 4061
  witness := ⟨#[1, 3, 4, 0, 2, 5], #[3, 0, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5163 in the degree row witness data. -/
noncomputable def m5163 : CheckedMaskMove where
  level := 4
  source := 26327
  destination := 4061
  witness := ⟨#[1, 3, 5, 0, 2, 4], #[3, 0, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5164 in the degree row witness data. -/
noncomputable def m5164 : CheckedMaskMove where
  level := 4
  source := 26327
  destination := 4061
  witness := ⟨#[1, 4, 3, 0, 2, 5], #[3, 0, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5165 in the degree row witness data. -/
noncomputable def m5165 : CheckedMaskMove where
  level := 4
  source := 26327
  destination := 4061
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5166 in the degree row witness data. -/
noncomputable def m5166 : CheckedMaskMove where
  level := 4
  source := 30419
  destination := 4061
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5167 in the degree row witness data. -/
noncomputable def m5167 : CheckedMaskMove where
  level := 4
  source := 30423
  destination := 4063
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5168 in the degree row witness data. -/
noncomputable def m5168 : CheckedMaskMove where
  level := 4
  source := 30423
  destination := 4063
  witness := ⟨#[2, 3, 5, 0, 1, 4], #[3, 4, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5169 in the degree row witness data. -/
noncomputable def m5169 : CheckedMaskMove where
  level := 4
  source := 30423
  destination := 4063
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5170 in the degree row witness data. -/
noncomputable def m5170 : CheckedMaskMove where
  level := 4
  source := 30423
  destination := 4063
  witness := ⟨#[2, 5, 3, 0, 1, 4], #[3, 4, 0, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5171 in the degree row witness data. -/
noncomputable def m5171 : CheckedMaskMove where
  level := 4
  source := 30535
  destination := 7071
  witness := ⟨#[5, 1, 2, 0, 3, 4], #[3, 1, 2, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5172 in the degree row witness data. -/
noncomputable def m5172 : CheckedMaskMove where
  level := 4
  source := 31499
  destination := 2014
  witness := ⟨#[1, 5, 3, 2, 4, 0], #[5, 0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5173 in the degree row witness data. -/
noncomputable def m5173 : CheckedMaskMove where
  level := 4
  source := 31499
  destination := 2014
  witness := ⟨#[1, 5, 4, 2, 3, 0], #[5, 0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5174 in the degree row witness data. -/
noncomputable def m5174 : CheckedMaskMove where
  level := 4
  source := 31555
  destination := 2013
  witness := ⟨#[2, 3, 4, 0, 5, 1], #[3, 5, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5175 in the degree row witness data. -/
noncomputable def m5175 : CheckedMaskMove where
  level := 4
  source := 31555
  destination := 2013
  witness := ⟨#[2, 3, 4, 1, 5, 0], #[5, 3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5176 in the degree row witness data. -/
noncomputable def m5176 : CheckedMaskMove where
  level := 4
  source := 31555
  destination := 2013
  witness := ⟨#[2, 4, 3, 1, 5, 0], #[5, 3, 0, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5177 in the degree row witness data. -/
noncomputable def m5177 : CheckedMaskMove where
  level := 5
  source := 1091627
  destination := 6844
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5178 in the degree row witness data. -/
noncomputable def m5178 : CheckedMaskMove where
  level := 5
  source := 1091627
  destination := 6844
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5179 in the degree row witness data. -/
noncomputable def m5179 : CheckedMaskMove where
  level := 5
  source := 1092107
  destination := 7092
  witness := ⟨#[1, 5, 3, 2, 4, 0, 6], #[5, 0, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5180 in the degree row witness data. -/
noncomputable def m5180 : CheckedMaskMove where
  level := 5
  source := 1092139
  destination := 7868
  witness := ⟨#[0, 5, 3, 2, 4, 1, 6], #[0, 5, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5181 in the degree row witness data. -/
noncomputable def m5181 : CheckedMaskMove where
  level := 5
  source := 1092139
  destination := 7868
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5182 in the degree row witness data. -/
noncomputable def m5182 : CheckedMaskMove where
  level := 5
  source := 1092227
  destination := 7084
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5183 in the degree row witness data. -/
noncomputable def m5183 : CheckedMaskMove where
  level := 5
  source := 1092227
  destination := 7084
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5184 in the degree row witness data. -/
noncomputable def m5184 : CheckedMaskMove where
  level := 5
  source := 1092227
  destination := 7084
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5185 in the degree row witness data. -/
noncomputable def m5185 : CheckedMaskMove where
  level := 5
  source := 1092259
  destination := 15276
  witness := ⟨#[1, 3, 4, 0, 6, 2, 5], #[3, 0, 5, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5186 in the degree row witness data. -/
noncomputable def m5186 : CheckedMaskMove where
  level := 5
  source := 1092619
  destination := 44340
  witness := ⟨#[0, 6, 3, 2, 5, 4, 1], #[0, 6, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5187 in the degree row witness data. -/
noncomputable def m5187 : CheckedMaskMove where
  level := 5
  source := 1092619
  destination := 44340
  witness := ⟨#[3, 4, 0, 5, 2, 6, 1], #[2, 6, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5188 in the degree row witness data. -/
noncomputable def m5188 : CheckedMaskMove where
  level := 5
  source := 1092739
  destination := 42218
  witness := ⟨#[6, 0, 1, 2, 5, 3, 4], #[1, 2, 3, 5, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5189 in the degree row witness data. -/
noncomputable def m5189 : CheckedMaskMove where
  level := 5
  source := 1092739
  destination := 42218
  witness := ⟨#[6, 1, 0, 2, 5, 4, 3], #[2, 1, 3, 6, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5190 in the degree row witness data. -/
noncomputable def m5190 : CheckedMaskMove where
  level := 5
  source := 1157163
  destination := 6908
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5191 in the degree row witness data. -/
noncomputable def m5191 : CheckedMaskMove where
  level := 5
  source := 1157163
  destination := 6908
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5192 in the degree row witness data. -/
noncomputable def m5192 : CheckedMaskMove where
  level := 5
  source := 1157643
  destination := 7094
  witness := ⟨#[1, 5, 3, 2, 4, 0, 6], #[5, 0, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5193 in the degree row witness data. -/
noncomputable def m5193 : CheckedMaskMove where
  level := 5
  source := 1157675
  destination := 7932
  witness := ⟨#[0, 5, 3, 2, 4, 1, 6], #[0, 5, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5194 in the degree row witness data. -/
noncomputable def m5194 : CheckedMaskMove where
  level := 5
  source := 1157675
  destination := 7932
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5195 in the degree row witness data. -/
noncomputable def m5195 : CheckedMaskMove where
  level := 5
  source := 1157763
  destination := 7085
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5196 in the degree row witness data. -/
noncomputable def m5196 : CheckedMaskMove where
  level := 5
  source := 1157763
  destination := 7085
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5197 in the degree row witness data. -/
noncomputable def m5197 : CheckedMaskMove where
  level := 5
  source := 1157763
  destination := 7085
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5198 in the degree row witness data. -/
noncomputable def m5198 : CheckedMaskMove where
  level := 5
  source := 1157795
  destination := 15277
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5199 in the degree row witness data. -/
noncomputable def m5199 : CheckedMaskMove where
  level := 5
  source := 1157795
  destination := 15277
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end

/- ENReplay.RowMoves000325.P013 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 5200 in the degree row witness data. -/
noncomputable def m5200 : CheckedMaskMove where
  level := 5
  source := 1158155
  destination := 44472
  witness := ⟨#[0, 5, 4, 1, 6, 3, 2], #[0, 3, 6, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5201 in the degree row witness data. -/
noncomputable def m5201 : CheckedMaskMove where
  level := 5
  source := 1158275
  destination := 43815
  witness := ⟨#[4, 1, 3, 0, 6, 2, 5], #[3, 1, 5, 2, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5202 in the degree row witness data. -/
noncomputable def m5202 : CheckedMaskMove where
  level := 5
  source := 1158275
  destination := 43815
  witness := ⟨#[5, 1, 2, 0, 6, 3, 4], #[3, 1, 2, 5, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5203 in the degree row witness data. -/
noncomputable def m5203 : CheckedMaskMove where
  level := 5
  source := 1222699
  destination := 7100
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5204 in the degree row witness data. -/
noncomputable def m5204 : CheckedMaskMove where
  level := 5
  source := 1222699
  destination := 7100
  witness := ⟨#[0, 6, 4, 1, 5, 2, 3], #[0, 3, 5, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5205 in the degree row witness data. -/
noncomputable def m5205 : CheckedMaskMove where
  level := 5
  source := 1223179
  destination := 15796
  witness := ⟨#[0, 5, 3, 1, 6, 2, 4], #[0, 3, 5, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5206 in the degree row witness data. -/
noncomputable def m5206 : CheckedMaskMove where
  level := 5
  source := 1223179
  destination := 15796
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5207 in the degree row witness data. -/
noncomputable def m5207 : CheckedMaskMove where
  level := 5
  source := 1223179
  destination := 15796
  witness := ⟨#[1, 4, 3, 0, 6, 2, 5], #[3, 0, 5, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5208 in the degree row witness data. -/
noncomputable def m5208 : CheckedMaskMove where
  level := 5
  source := 1223179
  destination := 15796
  witness := ⟨#[1, 6, 3, 2, 4, 0, 5], #[5, 0, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5209 in the degree row witness data. -/
noncomputable def m5209 : CheckedMaskMove where
  level := 5
  source := 1223179
  destination := 15796
  witness := ⟨#[2, 4, 3, 0, 5, 1, 6], #[3, 5, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5210 in the degree row witness data. -/
noncomputable def m5210 : CheckedMaskMove where
  level := 5
  source := 1223179
  destination := 15796
  witness := ⟨#[2, 5, 3, 1, 4, 0, 6], #[5, 3, 0, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5211 in the degree row witness data. -/
noncomputable def m5211 : CheckedMaskMove where
  level := 5
  source := 1223211
  destination := 15804
  witness := ⟨#[0, 5, 3, 1, 6, 2, 4], #[0, 3, 5, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5212 in the degree row witness data. -/
noncomputable def m5212 : CheckedMaskMove where
  level := 5
  source := 1223211
  destination := 15804
  witness := ⟨#[0, 5, 4, 1, 6, 2, 3], #[0, 3, 5, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5213 in the degree row witness data. -/
noncomputable def m5213 : CheckedMaskMove where
  level := 5
  source := 1223211
  destination := 15804
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5214 in the degree row witness data. -/
noncomputable def m5214 : CheckedMaskMove where
  level := 5
  source := 1223211
  destination := 15804
  witness := ⟨#[0, 6, 4, 2, 5, 1, 3], #[0, 5, 3, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5215 in the degree row witness data. -/
noncomputable def m5215 : CheckedMaskMove where
  level := 5
  source := 1223299
  destination := 7100
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5216 in the degree row witness data. -/
noncomputable def m5216 : CheckedMaskMove where
  level := 5
  source := 1223299
  destination := 7100
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5217 in the degree row witness data. -/
noncomputable def m5217 : CheckedMaskMove where
  level := 5
  source := 1223331
  destination := 15292
  witness := ⟨#[1, 3, 4, 0, 6, 2, 5], #[3, 0, 5, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5218 in the degree row witness data. -/
noncomputable def m5218 : CheckedMaskMove where
  level := 5
  source := 1223331
  destination := 15292
  witness := ⟨#[1, 3, 5, 0, 6, 2, 4], #[3, 0, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5219 in the degree row witness data. -/
noncomputable def m5219 : CheckedMaskMove where
  level := 5
  source := 1223691
  destination := 44404
  witness := ⟨#[0, 6, 3, 2, 5, 4, 1], #[0, 6, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5220 in the degree row witness data. -/
noncomputable def m5220 : CheckedMaskMove where
  level := 5
  source := 1223691
  destination := 44404
  witness := ⟨#[1, 6, 2, 3, 4, 5, 0], #[6, 0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5221 in the degree row witness data. -/
noncomputable def m5221 : CheckedMaskMove where
  level := 5
  source := 1223811
  destination := 43815
  witness := ⟨#[4, 3, 1, 0, 6, 5, 2], #[3, 2, 6, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5222 in the degree row witness data. -/
noncomputable def m5222 : CheckedMaskMove where
  level := 5
  source := 1223811
  destination := 43815
  witness := ⟨#[5, 2, 1, 0, 6, 4, 3], #[3, 2, 1, 6, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5223 in the degree row witness data. -/
noncomputable def m5223 : CheckedMaskMove where
  level := 5
  source := 1288235
  destination := 7164
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5224 in the degree row witness data. -/
noncomputable def m5224 : CheckedMaskMove where
  level := 5
  source := 1288235
  destination := 7164
  witness := ⟨#[0, 6, 4, 1, 5, 2, 3], #[0, 3, 5, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5225 in the degree row witness data. -/
noncomputable def m5225 : CheckedMaskMove where
  level := 5
  source := 1288715
  destination := 15797
  witness := ⟨#[2, 4, 3, 0, 5, 1, 6], #[3, 5, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5226 in the degree row witness data. -/
noncomputable def m5226 : CheckedMaskMove where
  level := 5
  source := 1288715
  destination := 15797
  witness := ⟨#[2, 5, 3, 1, 4, 0, 6], #[5, 3, 0, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5227 in the degree row witness data. -/
noncomputable def m5227 : CheckedMaskMove where
  level := 5
  source := 1288747
  destination := 15868
  witness := ⟨#[0, 5, 3, 1, 6, 2, 4], #[0, 3, 5, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5228 in the degree row witness data. -/
noncomputable def m5228 : CheckedMaskMove where
  level := 5
  source := 1288747
  destination := 15868
  witness := ⟨#[0, 5, 4, 1, 6, 2, 3], #[0, 3, 5, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5229 in the degree row witness data. -/
noncomputable def m5229 : CheckedMaskMove where
  level := 5
  source := 1288747
  destination := 15868
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5230 in the degree row witness data. -/
noncomputable def m5230 : CheckedMaskMove where
  level := 5
  source := 1288747
  destination := 15868
  witness := ⟨#[0, 6, 4, 2, 5, 1, 3], #[0, 5, 3, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5231 in the degree row witness data. -/
noncomputable def m5231 : CheckedMaskMove where
  level := 5
  source := 1288835
  destination := 7101
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5232 in the degree row witness data. -/
noncomputable def m5232 : CheckedMaskMove where
  level := 5
  source := 1288835
  destination := 7101
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5233 in the degree row witness data. -/
noncomputable def m5233 : CheckedMaskMove where
  level := 5
  source := 1288867
  destination := 15293
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5234 in the degree row witness data. -/
noncomputable def m5234 : CheckedMaskMove where
  level := 5
  source := 1288867
  destination := 15293
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5235 in the degree row witness data. -/
noncomputable def m5235 : CheckedMaskMove where
  level := 5
  source := 1288867
  destination := 15293
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5236 in the degree row witness data. -/
noncomputable def m5236 : CheckedMaskMove where
  level := 5
  source := 1288867
  destination := 15293
  witness := ⟨#[2, 4, 5, 0, 6, 1, 3], #[3, 5, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5237 in the degree row witness data. -/
noncomputable def m5237 : CheckedMaskMove where
  level := 5
  source := 1289227
  destination := 44536
  witness := ⟨#[0, 5, 4, 1, 6, 3, 2], #[0, 3, 6, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5238 in the degree row witness data. -/
noncomputable def m5238 : CheckedMaskMove where
  level := 5
  source := 1289347
  destination := 43823
  witness := ⟨#[5, 1, 2, 0, 6, 3, 4], #[3, 1, 2, 5, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5239 in the degree row witness data. -/
noncomputable def m5239 : CheckedMaskMove where
  level := 5
  source := 1289347
  destination := 43823
  witness := ⟨#[5, 2, 1, 0, 6, 4, 3], #[3, 2, 1, 6, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5240 in the degree row witness data. -/
noncomputable def m5240 : CheckedMaskMove where
  level := 5
  source := 1353771
  destination := 7100
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5241 in the degree row witness data. -/
noncomputable def m5241 : CheckedMaskMove where
  level := 5
  source := 1353771
  destination := 7100
  witness := ⟨#[0, 6, 4, 2, 3, 1, 5], #[0, 5, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5242 in the degree row witness data. -/
noncomputable def m5242 : CheckedMaskMove where
  level := 5
  source := 1354251
  destination := 7100
  witness := ⟨#[1, 5, 3, 2, 4, 0, 6], #[5, 0, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5243 in the degree row witness data. -/
noncomputable def m5243 : CheckedMaskMove where
  level := 5
  source := 1354251
  destination := 7100
  witness := ⟨#[1, 5, 4, 2, 3, 0, 6], #[5, 0, 3, 4, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5244 in the degree row witness data. -/
noncomputable def m5244 : CheckedMaskMove where
  level := 5
  source := 1354283
  destination := 8124
  witness := ⟨#[0, 5, 3, 2, 4, 1, 6], #[0, 5, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5245 in the degree row witness data. -/
noncomputable def m5245 : CheckedMaskMove where
  level := 5
  source := 1354283
  destination := 8124
  witness := ⟨#[0, 5, 4, 2, 3, 1, 6], #[0, 5, 3, 4, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5246 in the degree row witness data. -/
noncomputable def m5246 : CheckedMaskMove where
  level := 5
  source := 1354283
  destination := 8124
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5247 in the degree row witness data. -/
noncomputable def m5247 : CheckedMaskMove where
  level := 5
  source := 1354283
  destination := 8124
  witness := ⟨#[0, 6, 4, 2, 3, 1, 5], #[0, 5, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5248 in the degree row witness data. -/
noncomputable def m5248 : CheckedMaskMove where
  level := 5
  source := 1354283
  destination := 8124
  witness := ⟨#[1, 5, 3, 2, 4, 0, 6], #[5, 0, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5249 in the degree row witness data. -/
noncomputable def m5249 : CheckedMaskMove where
  level := 5
  source := 1354283
  destination := 8124
  witness := ⟨#[1, 5, 4, 2, 3, 0, 6], #[5, 0, 3, 4, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5250 in the degree row witness data. -/
noncomputable def m5250 : CheckedMaskMove where
  level := 5
  source := 1354283
  destination := 8124
  witness := ⟨#[1, 6, 3, 2, 4, 0, 5], #[5, 0, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5251 in the degree row witness data. -/
noncomputable def m5251 : CheckedMaskMove where
  level := 5
  source := 1354283
  destination := 8124
  witness := ⟨#[1, 6, 4, 2, 3, 0, 5], #[5, 0, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5252 in the degree row witness data. -/
noncomputable def m5252 : CheckedMaskMove where
  level := 5
  source := 1354371
  destination := 7100
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5253 in the degree row witness data. -/
noncomputable def m5253 : CheckedMaskMove where
  level := 5
  source := 1354371
  destination := 7100
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5254 in the degree row witness data. -/
noncomputable def m5254 : CheckedMaskMove where
  level := 5
  source := 1354403
  destination := 15804
  witness := ⟨#[1, 3, 4, 2, 5, 0, 6], #[5, 0, 3, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5255 in the degree row witness data. -/
noncomputable def m5255 : CheckedMaskMove where
  level := 5
  source := 1354403
  destination := 15804
  witness := ⟨#[1, 4, 3, 2, 5, 0, 6], #[5, 0, 3, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5256 in the degree row witness data. -/
noncomputable def m5256 : CheckedMaskMove where
  level := 5
  source := 1354403
  destination := 15804
  witness := ⟨#[2, 3, 4, 1, 6, 0, 5], #[5, 3, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5257 in the degree row witness data. -/
noncomputable def m5257 : CheckedMaskMove where
  level := 5
  source := 1354763
  destination := 44856
  witness := ⟨#[4, 3, 0, 6, 1, 5, 2], #[2, 4, 6, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5258 in the degree row witness data. -/
noncomputable def m5258 : CheckedMaskMove where
  level := 5
  source := 1354763
  destination := 44856
  witness := ⟨#[4, 3, 1, 6, 0, 5, 2], #[4, 2, 6, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5259 in the degree row witness data. -/
noncomputable def m5259 : CheckedMaskMove where
  level := 5
  source := 1354763
  destination := 44856
  witness := ⟨#[5, 2, 0, 6, 1, 4, 3], #[2, 4, 1, 6, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5260 in the degree row witness data. -/
noncomputable def m5260 : CheckedMaskMove where
  level := 5
  source := 1354763
  destination := 44856
  witness := ⟨#[5, 2, 1, 6, 0, 4, 3], #[4, 2, 1, 6, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5261 in the degree row witness data. -/
noncomputable def m5261 : CheckedMaskMove where
  level := 5
  source := 1354883
  destination := 44404
  witness := ⟨#[4, 1, 3, 2, 5, 0, 6], #[5, 1, 3, 2, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5262 in the degree row witness data. -/
noncomputable def m5262 : CheckedMaskMove where
  level := 5
  source := 1354883
  destination := 44404
  witness := ⟨#[5, 0, 2, 3, 4, 1, 6], #[1, 5, 2, 3, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5263 in the degree row witness data. -/
noncomputable def m5263 : CheckedMaskMove where
  level := 5
  source := 1419307
  destination := 7164
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5264 in the degree row witness data. -/
noncomputable def m5264 : CheckedMaskMove where
  level := 5
  source := 1419307
  destination := 7164
  witness := ⟨#[0, 6, 4, 2, 3, 1, 5], #[0, 5, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5265 in the degree row witness data. -/
noncomputable def m5265 : CheckedMaskMove where
  level := 5
  source := 1419787
  destination := 7102
  witness := ⟨#[1, 5, 3, 2, 4, 0, 6], #[5, 0, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5266 in the degree row witness data. -/
noncomputable def m5266 : CheckedMaskMove where
  level := 5
  source := 1419787
  destination := 7102
  witness := ⟨#[1, 5, 4, 2, 3, 0, 6], #[5, 0, 3, 4, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5267 in the degree row witness data. -/
noncomputable def m5267 : CheckedMaskMove where
  level := 5
  source := 1419819
  destination := 8126
  witness := ⟨#[1, 5, 3, 2, 4, 0, 6], #[5, 0, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5268 in the degree row witness data. -/
noncomputable def m5268 : CheckedMaskMove where
  level := 5
  source := 1419819
  destination := 8126
  witness := ⟨#[1, 5, 4, 2, 3, 0, 6], #[5, 0, 3, 4, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5269 in the degree row witness data. -/
noncomputable def m5269 : CheckedMaskMove where
  level := 5
  source := 1419819
  destination := 8126
  witness := ⟨#[1, 6, 3, 2, 4, 0, 5], #[5, 0, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5270 in the degree row witness data. -/
noncomputable def m5270 : CheckedMaskMove where
  level := 5
  source := 1419819
  destination := 8126
  witness := ⟨#[1, 6, 4, 2, 3, 0, 5], #[5, 0, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5271 in the degree row witness data. -/
noncomputable def m5271 : CheckedMaskMove where
  level := 5
  source := 1419907
  destination := 7101
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5272 in the degree row witness data. -/
noncomputable def m5272 : CheckedMaskMove where
  level := 5
  source := 1419907
  destination := 7101
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5273 in the degree row witness data. -/
noncomputable def m5273 : CheckedMaskMove where
  level := 5
  source := 1419939
  destination := 15805
  witness := ⟨#[2, 3, 4, 1, 6, 0, 5], #[5, 3, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5274 in the degree row witness data. -/
noncomputable def m5274 : CheckedMaskMove where
  level := 5
  source := 1419939
  destination := 15805
  witness := ⟨#[2, 4, 3, 1, 6, 0, 5], #[5, 3, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5275 in the degree row witness data. -/
noncomputable def m5275 : CheckedMaskMove where
  level := 5
  source := 1420299
  destination := 59066
  witness := ⟨#[1, 3, 5, 2, 6, 0, 4], #[5, 0, 3, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5276 in the degree row witness data. -/
noncomputable def m5276 : CheckedMaskMove where
  level := 5
  source := 1420299
  destination := 59066
  witness := ⟨#[1, 3, 6, 2, 5, 0, 4], #[5, 0, 3, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5277 in the degree row witness data. -/
noncomputable def m5277 : CheckedMaskMove where
  level := 5
  source := 1420419
  destination := 44406
  witness := ⟨#[4, 1, 3, 2, 5, 0, 6], #[5, 1, 3, 2, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5278 in the degree row witness data. -/
noncomputable def m5278 : CheckedMaskMove where
  level := 5
  source := 1484843
  destination := 15292
  witness := ⟨#[0, 6, 3, 1, 4, 2, 5], #[0, 3, 5, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5279 in the degree row witness data. -/
noncomputable def m5279 : CheckedMaskMove where
  level := 5
  source := 1484843
  destination := 15292
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5280 in the degree row witness data. -/
noncomputable def m5280 : CheckedMaskMove where
  level := 5
  source := 1484843
  destination := 15292
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5281 in the degree row witness data. -/
noncomputable def m5281 : CheckedMaskMove where
  level := 5
  source := 1484843
  destination := 15292
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5282 in the degree row witness data. -/
noncomputable def m5282 : CheckedMaskMove where
  level := 5
  source := 1484843
  destination := 15292
  witness := ⟨#[0, 6, 4, 2, 3, 1, 5], #[0, 5, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5283 in the degree row witness data. -/
noncomputable def m5283 : CheckedMaskMove where
  level := 5
  source := 1484843
  destination := 15292
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5284 in the degree row witness data. -/
noncomputable def m5284 : CheckedMaskMove where
  level := 5
  source := 1484843
  destination := 15292
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5285 in the degree row witness data. -/
noncomputable def m5285 : CheckedMaskMove where
  level := 5
  source := 1484843
  destination := 15292
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5286 in the degree row witness data. -/
noncomputable def m5286 : CheckedMaskMove where
  level := 5
  source := 1485323
  destination := 15804
  witness := ⟨#[1, 6, 3, 2, 4, 0, 5], #[5, 0, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5287 in the degree row witness data. -/
noncomputable def m5287 : CheckedMaskMove where
  level := 5
  source := 1485323
  destination := 15804
  witness := ⟨#[1, 6, 4, 2, 3, 0, 5], #[5, 0, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5288 in the degree row witness data. -/
noncomputable def m5288 : CheckedMaskMove where
  level := 5
  source := 1485323
  destination := 15804
  witness := ⟨#[2, 5, 3, 1, 4, 0, 6], #[5, 3, 0, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5289 in the degree row witness data. -/
noncomputable def m5289 : CheckedMaskMove where
  level := 5
  source := 1485323
  destination := 15804
  witness := ⟨#[2, 5, 4, 1, 3, 0, 6], #[5, 3, 0, 4, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5290 in the degree row witness data. -/
noncomputable def m5290 : CheckedMaskMove where
  level := 5
  source := 1485355
  destination := 16316
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5291 in the degree row witness data. -/
noncomputable def m5291 : CheckedMaskMove where
  level := 5
  source := 1485355
  destination := 16316
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5292 in the degree row witness data. -/
noncomputable def m5292 : CheckedMaskMove where
  level := 5
  source := 1485355
  destination := 16316
  witness := ⟨#[0, 6, 4, 2, 3, 1, 5], #[0, 5, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5293 in the degree row witness data. -/
noncomputable def m5293 : CheckedMaskMove where
  level := 5
  source := 1485355
  destination := 16316
  witness := ⟨#[0, 6, 4, 2, 5, 1, 3], #[0, 5, 3, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5294 in the degree row witness data. -/
noncomputable def m5294 : CheckedMaskMove where
  level := 5
  source := 1485355
  destination := 16316
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5295 in the degree row witness data. -/
noncomputable def m5295 : CheckedMaskMove where
  level := 5
  source := 1485355
  destination := 16316
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5296 in the degree row witness data. -/
noncomputable def m5296 : CheckedMaskMove where
  level := 5
  source := 1485355
  destination := 16316
  witness := ⟨#[1, 6, 3, 2, 4, 0, 5], #[5, 0, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5297 in the degree row witness data. -/
noncomputable def m5297 : CheckedMaskMove where
  level := 5
  source := 1485355
  destination := 16316
  witness := ⟨#[1, 6, 4, 2, 3, 0, 5], #[5, 0, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5298 in the degree row witness data. -/
noncomputable def m5298 : CheckedMaskMove where
  level := 5
  source := 1485355
  destination := 16316
  witness := ⟨#[1, 6, 4, 2, 5, 0, 3], #[5, 0, 3, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5299 in the degree row witness data. -/
noncomputable def m5299 : CheckedMaskMove where
  level := 5
  source := 1485355
  destination := 16316
  witness := ⟨#[1, 6, 5, 2, 4, 0, 3], #[5, 0, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5300 in the degree row witness data. -/
noncomputable def m5300 : CheckedMaskMove where
  level := 5
  source := 1485443
  destination := 8124
  witness := ⟨#[2, 3, 4, 0, 5, 1, 6], #[3, 5, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5301 in the degree row witness data. -/
noncomputable def m5301 : CheckedMaskMove where
  level := 5
  source := 1485443
  destination := 8124
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5302 in the degree row witness data. -/
noncomputable def m5302 : CheckedMaskMove where
  level := 5
  source := 1485443
  destination := 8124
  witness := ⟨#[2, 3, 4, 1, 6, 0, 5], #[5, 3, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5303 in the degree row witness data. -/
noncomputable def m5303 : CheckedMaskMove where
  level := 5
  source := 1485443
  destination := 8124
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5304 in the degree row witness data. -/
noncomputable def m5304 : CheckedMaskMove where
  level := 5
  source := 1485475
  destination := 16316
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5305 in the degree row witness data. -/
noncomputable def m5305 : CheckedMaskMove where
  level := 5
  source := 1485475
  destination := 16316
  witness := ⟨#[2, 3, 4, 1, 6, 0, 5], #[5, 3, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5306 in the degree row witness data. -/
noncomputable def m5306 : CheckedMaskMove where
  level := 5
  source := 1485475
  destination := 16316
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5307 in the degree row witness data. -/
noncomputable def m5307 : CheckedMaskMove where
  level := 5
  source := 1485475
  destination := 16316
  witness := ⟨#[2, 4, 3, 1, 6, 0, 5], #[5, 3, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5308 in the degree row witness data. -/
noncomputable def m5308 : CheckedMaskMove where
  level := 5
  source := 1485475
  destination := 16316
  witness := ⟨#[2, 4, 5, 1, 6, 0, 3], #[5, 3, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5309 in the degree row witness data. -/
noncomputable def m5309 : CheckedMaskMove where
  level := 5
  source := 1485835
  destination := 61112
  witness := ⟨#[0, 4, 5, 1, 6, 2, 3], #[0, 3, 5, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5310 in the degree row witness data. -/
noncomputable def m5310 : CheckedMaskMove where
  level := 5
  source := 1485835
  destination := 61112
  witness := ⟨#[0, 4, 5, 2, 6, 1, 3], #[0, 5, 3, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5311 in the degree row witness data. -/
noncomputable def m5311 : CheckedMaskMove where
  level := 5
  source := 1485835
  destination := 61112
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5312 in the degree row witness data. -/
noncomputable def m5312 : CheckedMaskMove where
  level := 5
  source := 1485835
  destination := 61112
  witness := ⟨#[0, 4, 6, 2, 5, 1, 3], #[0, 5, 3, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5313 in the degree row witness data. -/
noncomputable def m5313 : CheckedMaskMove where
  level := 5
  source := 1485835
  destination := 61112
  witness := ⟨#[3, 4, 1, 5, 2, 6, 0], #[6, 2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5314 in the degree row witness data. -/
noncomputable def m5314 : CheckedMaskMove where
  level := 5
  source := 1485835
  destination := 61112
  witness := ⟨#[3, 4, 1, 6, 2, 5, 0], #[6, 2, 4, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5315 in the degree row witness data. -/
noncomputable def m5315 : CheckedMaskMove where
  level := 5
  source := 1485835
  destination := 61112
  witness := ⟨#[3, 4, 2, 5, 1, 6, 0], #[6, 4, 2, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5316 in the degree row witness data. -/
noncomputable def m5316 : CheckedMaskMove where
  level := 5
  source := 1485835
  destination := 61112
  witness := ⟨#[3, 4, 2, 6, 1, 5, 0], #[6, 4, 2, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5317 in the degree row witness data. -/
noncomputable def m5317 : CheckedMaskMove where
  level := 5
  source := 1485955
  destination := 44858
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5318 in the degree row witness data. -/
noncomputable def m5318 : CheckedMaskMove where
  level := 5
  source := 1550379
  destination := 15356
  witness := ⟨#[0, 6, 3, 1, 4, 2, 5], #[0, 3, 5, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5319 in the degree row witness data. -/
noncomputable def m5319 : CheckedMaskMove where
  level := 5
  source := 1550379
  destination := 15356
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5320 in the degree row witness data. -/
noncomputable def m5320 : CheckedMaskMove where
  level := 5
  source := 1550379
  destination := 15356
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5321 in the degree row witness data. -/
noncomputable def m5321 : CheckedMaskMove where
  level := 5
  source := 1550379
  destination := 15356
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5322 in the degree row witness data. -/
noncomputable def m5322 : CheckedMaskMove where
  level := 5
  source := 1550379
  destination := 15356
  witness := ⟨#[0, 6, 4, 2, 3, 1, 5], #[0, 5, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5323 in the degree row witness data. -/
noncomputable def m5323 : CheckedMaskMove where
  level := 5
  source := 1550379
  destination := 15356
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5324 in the degree row witness data. -/
noncomputable def m5324 : CheckedMaskMove where
  level := 5
  source := 1550379
  destination := 15356
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5325 in the degree row witness data. -/
noncomputable def m5325 : CheckedMaskMove where
  level := 5
  source := 1550379
  destination := 15356
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5326 in the degree row witness data. -/
noncomputable def m5326 : CheckedMaskMove where
  level := 5
  source := 1550859
  destination := 15805
  witness := ⟨#[2, 5, 3, 1, 4, 0, 6], #[5, 3, 0, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5327 in the degree row witness data. -/
noncomputable def m5327 : CheckedMaskMove where
  level := 5
  source := 1550859
  destination := 15805
  witness := ⟨#[2, 5, 4, 1, 3, 0, 6], #[5, 3, 0, 4, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5328 in the degree row witness data. -/
noncomputable def m5328 : CheckedMaskMove where
  level := 5
  source := 1550891
  destination := 16318
  witness := ⟨#[1, 6, 3, 2, 4, 0, 5], #[5, 0, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5329 in the degree row witness data. -/
noncomputable def m5329 : CheckedMaskMove where
  level := 5
  source := 1550891
  destination := 16318
  witness := ⟨#[1, 6, 3, 2, 5, 0, 4], #[5, 0, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5330 in the degree row witness data. -/
noncomputable def m5330 : CheckedMaskMove where
  level := 5
  source := 1550891
  destination := 16318
  witness := ⟨#[1, 6, 4, 2, 3, 0, 5], #[5, 0, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5331 in the degree row witness data. -/
noncomputable def m5331 : CheckedMaskMove where
  level := 5
  source := 1550891
  destination := 16318
  witness := ⟨#[1, 6, 4, 2, 5, 0, 3], #[5, 0, 3, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5332 in the degree row witness data. -/
noncomputable def m5332 : CheckedMaskMove where
  level := 5
  source := 1550891
  destination := 16318
  witness := ⟨#[1, 6, 5, 2, 4, 0, 3], #[5, 0, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5333 in the degree row witness data. -/
noncomputable def m5333 : CheckedMaskMove where
  level := 5
  source := 1550979
  destination := 8125
  witness := ⟨#[2, 3, 4, 0, 5, 1, 6], #[3, 5, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5334 in the degree row witness data. -/
noncomputable def m5334 : CheckedMaskMove where
  level := 5
  source := 1550979
  destination := 8125
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5335 in the degree row witness data. -/
noncomputable def m5335 : CheckedMaskMove where
  level := 5
  source := 1550979
  destination := 8125
  witness := ⟨#[2, 3, 4, 1, 6, 0, 5], #[5, 3, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5336 in the degree row witness data. -/
noncomputable def m5336 : CheckedMaskMove where
  level := 5
  source := 1550979
  destination := 8125
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5337 in the degree row witness data. -/
noncomputable def m5337 : CheckedMaskMove where
  level := 5
  source := 1551011
  destination := 16317
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5338 in the degree row witness data. -/
noncomputable def m5338 : CheckedMaskMove where
  level := 5
  source := 1551011
  destination := 16317
  witness := ⟨#[2, 3, 4, 1, 6, 0, 5], #[5, 3, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5339 in the degree row witness data. -/
noncomputable def m5339 : CheckedMaskMove where
  level := 5
  source := 1551011
  destination := 16317
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5340 in the degree row witness data. -/
noncomputable def m5340 : CheckedMaskMove where
  level := 5
  source := 1551011
  destination := 16317
  witness := ⟨#[2, 4, 3, 1, 6, 0, 5], #[5, 3, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5341 in the degree row witness data. -/
noncomputable def m5341 : CheckedMaskMove where
  level := 5
  source := 1551011
  destination := 16317
  witness := ⟨#[2, 4, 5, 1, 6, 0, 3], #[5, 3, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5342 in the degree row witness data. -/
noncomputable def m5342 : CheckedMaskMove where
  level := 5
  source := 1551371
  destination := 61176
  witness := ⟨#[0, 4, 5, 1, 6, 2, 3], #[0, 3, 5, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5343 in the degree row witness data. -/
noncomputable def m5343 : CheckedMaskMove where
  level := 5
  source := 1551371
  destination := 61176
  witness := ⟨#[0, 4, 5, 2, 6, 1, 3], #[0, 5, 3, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5344 in the degree row witness data. -/
noncomputable def m5344 : CheckedMaskMove where
  level := 5
  source := 1551371
  destination := 61176
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5345 in the degree row witness data. -/
noncomputable def m5345 : CheckedMaskMove where
  level := 5
  source := 1551371
  destination := 61176
  witness := ⟨#[0, 4, 6, 2, 5, 1, 3], #[0, 5, 3, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5346 in the degree row witness data. -/
noncomputable def m5346 : CheckedMaskMove where
  level := 5
  source := 1551491
  destination := 44859
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5347 in the degree row witness data. -/
noncomputable def m5347 : CheckedMaskMove where
  level := 5
  source := 1615915
  destination := 43815
  witness := ⟨#[0, 6, 1, 4, 3, 5, 2], #[0, 2, 6, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5348 in the degree row witness data. -/
noncomputable def m5348 : CheckedMaskMove where
  level := 5
  source := 1615915
  destination := 43815
  witness := ⟨#[0, 6, 1, 5, 2, 4, 3], #[0, 2, 4, 6, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5349 in the degree row witness data. -/
noncomputable def m5349 : CheckedMaskMove where
  level := 5
  source := 1616395
  destination := 44404
  witness := ⟨#[2, 5, 3, 4, 1, 0, 6], #[5, 4, 0, 2, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5350 in the degree row witness data. -/
noncomputable def m5350 : CheckedMaskMove where
  level := 5
  source := 1616395
  destination := 44404
  witness := ⟨#[3, 4, 2, 5, 0, 1, 6], #[4, 5, 2, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5351 in the degree row witness data. -/
noncomputable def m5351 : CheckedMaskMove where
  level := 5
  source := 1616427
  destination := 44858
  witness := ⟨#[0, 6, 4, 3, 2, 1, 5], #[0, 5, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5352 in the degree row witness data. -/
noncomputable def m5352 : CheckedMaskMove where
  level := 5
  source := 1616515
  destination := 44856
  witness := ⟨#[6, 0, 1, 4, 3, 5, 2], #[1, 2, 6, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5353 in the degree row witness data. -/
noncomputable def m5353 : CheckedMaskMove where
  level := 5
  source := 1616515
  destination := 44856
  witness := ⟨#[6, 0, 1, 5, 2, 4, 3], #[1, 2, 4, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5354 in the degree row witness data. -/
noncomputable def m5354 : CheckedMaskMove where
  level := 5
  source := 1616515
  destination := 44856
  witness := ⟨#[6, 1, 0, 5, 2, 4, 3], #[2, 1, 4, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5355 in the degree row witness data. -/
noncomputable def m5355 : CheckedMaskMove where
  level := 5
  source := 1616547
  destination := 61112
  witness := ⟨#[1, 5, 6, 0, 4, 2, 3], #[3, 0, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5356 in the degree row witness data. -/
noncomputable def m5356 : CheckedMaskMove where
  level := 5
  source := 1616547
  destination := 61112
  witness := ⟨#[5, 1, 2, 3, 4, 6, 0], #[6, 1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5357 in the degree row witness data. -/
noncomputable def m5357 : CheckedMaskMove where
  level := 5
  source := 1616547
  destination := 61112
  witness := ⟨#[6, 1, 2, 3, 4, 5, 0], #[6, 1, 2, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5358 in the degree row witness data. -/
noncomputable def m5358 : CheckedMaskMove where
  level := 5
  source := 1616907
  destination := 44404
  witness := ⟨#[2, 5, 1, 4, 3, 6, 0], #[6, 2, 0, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5359 in the degree row witness data. -/
noncomputable def m5359 : CheckedMaskMove where
  level := 5
  source := 1616907
  destination := 44404
  witness := ⟨#[3, 4, 0, 5, 2, 6, 1], #[2, 6, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5360 in the degree row witness data. -/
noncomputable def m5360 : CheckedMaskMove where
  level := 5
  source := 1617027
  destination := 44404
  witness := ⟨#[4, 3, 1, 2, 5, 6, 0], #[6, 2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5361 in the degree row witness data. -/
noncomputable def m5361 : CheckedMaskMove where
  level := 5
  source := 1617027
  destination := 44404
  witness := ⟨#[5, 2, 0, 3, 4, 6, 1], #[2, 6, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5362 in the degree row witness data. -/
noncomputable def m5362 : CheckedMaskMove where
  level := 5
  source := 1681451
  destination := 43900
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5363 in the degree row witness data. -/
noncomputable def m5363 : CheckedMaskMove where
  level := 5
  source := 1681451
  destination := 43900
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5364 in the degree row witness data. -/
noncomputable def m5364 : CheckedMaskMove where
  level := 5
  source := 1681931
  destination := 44412
  witness := ⟨#[1, 6, 4, 3, 2, 0, 5], #[5, 0, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5365 in the degree row witness data. -/
noncomputable def m5365 : CheckedMaskMove where
  level := 5
  source := 1681931
  destination := 44412
  witness := ⟨#[2, 5, 3, 4, 1, 0, 6], #[5, 4, 0, 2, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5366 in the degree row witness data. -/
noncomputable def m5366 : CheckedMaskMove where
  level := 5
  source := 1681963
  destination := 44924
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5367 in the degree row witness data. -/
noncomputable def m5367 : CheckedMaskMove where
  level := 5
  source := 1681963
  destination := 44924
  witness := ⟨#[1, 6, 4, 3, 2, 0, 5], #[5, 0, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5368 in the degree row witness data. -/
noncomputable def m5368 : CheckedMaskMove where
  level := 5
  source := 1682051
  destination := 59065
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5369 in the degree row witness data. -/
noncomputable def m5369 : CheckedMaskMove where
  level := 5
  source := 1682051
  destination := 59065
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5370 in the degree row witness data. -/
noncomputable def m5370 : CheckedMaskMove where
  level := 5
  source := 1682051
  destination := 59065
  witness := ⟨#[2, 6, 5, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5371 in the degree row witness data. -/
noncomputable def m5371 : CheckedMaskMove where
  level := 5
  source := 1682083
  destination := 61113
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5372 in the degree row witness data. -/
noncomputable def m5372 : CheckedMaskMove where
  level := 5
  source := 1682083
  destination := 61113
  witness := ⟨#[2, 6, 5, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5373 in the degree row witness data. -/
noncomputable def m5373 : CheckedMaskMove where
  level := 5
  source := 1682443
  destination := 48824
  witness := ⟨#[0, 6, 4, 2, 5, 3, 1], #[0, 6, 3, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5374 in the degree row witness data. -/
noncomputable def m5374 : CheckedMaskMove where
  level := 5
  source := 1682443
  destination := 48824
  witness := ⟨#[1, 6, 3, 2, 5, 4, 0], #[6, 0, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5375 in the degree row witness data. -/
noncomputable def m5375 : CheckedMaskMove where
  level := 5
  source := 1682563
  destination := 44858
  witness := ⟨#[3, 4, 2, 0, 6, 5, 1], #[3, 6, 2, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5376 in the degree row witness data. -/
noncomputable def m5376 : CheckedMaskMove where
  level := 5
  source := 1746987
  destination := 43893
  witness := ⟨#[0, 6, 3, 2, 5, 4, 1], #[0, 6, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5377 in the degree row witness data. -/
noncomputable def m5377 : CheckedMaskMove where
  level := 5
  source := 1747467
  destination := 48824
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5378 in the degree row witness data. -/
noncomputable def m5378 : CheckedMaskMove where
  level := 5
  source := 1747467
  destination := 48824
  witness := ⟨#[1, 6, 5, 2, 3, 0, 4], #[5, 0, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5379 in the degree row witness data. -/
noncomputable def m5379 : CheckedMaskMove where
  level := 5
  source := 1747499
  destination := 48828
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5380 in the degree row witness data. -/
noncomputable def m5380 : CheckedMaskMove where
  level := 5
  source := 1747587
  destination := 48820
  witness := ⟨#[6, 0, 1, 3, 4, 5, 2], #[1, 2, 6, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5381 in the degree row witness data. -/
noncomputable def m5381 : CheckedMaskMove where
  level := 5
  source := 1747587
  destination := 48820
  witness := ⟨#[6, 1, 0, 3, 4, 5, 2], #[2, 1, 6, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5382 in the degree row witness data. -/
noncomputable def m5382 : CheckedMaskMove where
  level := 5
  source := 1747619
  destination := 61116
  witness := ⟨#[1, 5, 6, 0, 4, 2, 3], #[3, 0, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5383 in the degree row witness data. -/
noncomputable def m5383 : CheckedMaskMove where
  level := 5
  source := 1747619
  destination := 61116
  witness := ⟨#[5, 1, 2, 3, 4, 6, 0], #[6, 1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5384 in the degree row witness data. -/
noncomputable def m5384 : CheckedMaskMove where
  level := 5
  source := 1747619
  destination := 61116
  witness := ⟨#[6, 1, 2, 3, 4, 5, 0], #[6, 1, 2, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5385 in the degree row witness data. -/
noncomputable def m5385 : CheckedMaskMove where
  level := 5
  source := 1747979
  destination := 44412
  witness := ⟨#[1, 6, 2, 3, 4, 5, 0], #[6, 0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5386 in the degree row witness data. -/
noncomputable def m5386 : CheckedMaskMove where
  level := 5
  source := 1747979
  destination := 44412
  witness := ⟨#[2, 5, 1, 4, 3, 6, 0], #[6, 2, 0, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5387 in the degree row witness data. -/
noncomputable def m5387 : CheckedMaskMove where
  level := 5
  source := 1748099
  destination := 44406
  witness := ⟨#[4, 3, 1, 2, 5, 6, 0], #[6, 2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5388 in the degree row witness data. -/
noncomputable def m5388 : CheckedMaskMove where
  level := 5
  source := 1812523
  destination := 44026
  witness := ⟨#[0, 6, 4, 1, 5, 3, 2], #[0, 3, 6, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5389 in the degree row witness data. -/
noncomputable def m5389 : CheckedMaskMove where
  level := 5
  source := 1813003
  destination := 48826
  witness := ⟨#[1, 6, 5, 2, 3, 0, 4], #[5, 0, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5390 in the degree row witness data. -/
noncomputable def m5390 : CheckedMaskMove where
  level := 5
  source := 1813035
  destination := 48892
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5391 in the degree row witness data. -/
noncomputable def m5391 : CheckedMaskMove where
  level := 5
  source := 1813123
  destination := 59069
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5392 in the degree row witness data. -/
noncomputable def m5392 : CheckedMaskMove where
  level := 5
  source := 1813123
  destination := 59069
  witness := ⟨#[2, 6, 5, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5393 in the degree row witness data. -/
noncomputable def m5393 : CheckedMaskMove where
  level := 5
  source := 1813155
  destination := 61117
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5394 in the degree row witness data. -/
noncomputable def m5394 : CheckedMaskMove where
  level := 5
  source := 1813155
  destination := 61117
  witness := ⟨#[2, 6, 5, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5395 in the degree row witness data. -/
noncomputable def m5395 : CheckedMaskMove where
  level := 5
  source := 1813515
  destination := 48826
  witness := ⟨#[1, 6, 3, 2, 5, 4, 0], #[6, 0, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5396 in the degree row witness data. -/
noncomputable def m5396 : CheckedMaskMove where
  level := 5
  source := 1813635
  destination := 44859
  witness := ⟨#[3, 4, 2, 0, 6, 5, 1], #[3, 6, 2, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5397 in the degree row witness data. -/
noncomputable def m5397 : CheckedMaskMove where
  level := 5
  source := 1878059
  destination := 43893
  witness := ⟨#[0, 6, 3, 4, 1, 2, 5], #[0, 4, 5, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5398 in the degree row witness data. -/
noncomputable def m5398 : CheckedMaskMove where
  level := 5
  source := 1878539
  destination := 44405
  witness := ⟨#[2, 5, 3, 4, 1, 0, 6], #[5, 4, 0, 2, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5399 in the degree row witness data. -/
noncomputable def m5399 : CheckedMaskMove where
  level := 5
  source := 1878539
  destination := 44405
  witness := ⟨#[3, 4, 2, 5, 0, 1, 6], #[4, 5, 2, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5400 in the degree row witness data. -/
noncomputable def m5400 : CheckedMaskMove where
  level := 5
  source := 1878571
  destination := 44922
  witness := ⟨#[0, 6, 4, 3, 2, 1, 5], #[0, 5, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5401 in the degree row witness data. -/
noncomputable def m5401 : CheckedMaskMove where
  level := 5
  source := 1878571
  destination := 44922
  witness := ⟨#[1, 6, 4, 3, 2, 0, 5], #[5, 0, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5402 in the degree row witness data. -/
noncomputable def m5402 : CheckedMaskMove where
  level := 5
  source := 1878659
  destination := 48820
  witness := ⟨#[6, 0, 1, 5, 2, 3, 4], #[1, 2, 4, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5403 in the degree row witness data. -/
noncomputable def m5403 : CheckedMaskMove where
  level := 5
  source := 1878659
  destination := 48820
  witness := ⟨#[6, 1, 0, 5, 2, 3, 4], #[2, 1, 4, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5404 in the degree row witness data. -/
noncomputable def m5404 : CheckedMaskMove where
  level := 5
  source := 1878691
  destination := 61244
  witness := ⟨#[1, 5, 6, 2, 3, 0, 4], #[5, 0, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5405 in the degree row witness data. -/
noncomputable def m5405 : CheckedMaskMove where
  level := 5
  source := 1878691
  destination := 61244
  witness := ⟨#[1, 6, 5, 2, 3, 0, 4], #[5, 0, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5406 in the degree row witness data. -/
noncomputable def m5406 : CheckedMaskMove where
  level := 5
  source := 1878691
  destination := 61244
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5407 in the degree row witness data. -/
noncomputable def m5407 : CheckedMaskMove where
  level := 5
  source := 1879051
  destination := 44858
  witness := ⟨#[4, 3, 1, 6, 0, 5, 2], #[4, 2, 6, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5408 in the degree row witness data. -/
noncomputable def m5408 : CheckedMaskMove where
  level := 5
  source := 1879171
  destination := 48824
  witness := ⟨#[6, 0, 1, 5, 2, 3, 4], #[1, 2, 4, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5409 in the degree row witness data. -/
noncomputable def m5409 : CheckedMaskMove where
  level := 5
  source := 1879171
  destination := 48824
  witness := ⟨#[6, 1, 0, 5, 2, 4, 3], #[2, 1, 4, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5410 in the degree row witness data. -/
noncomputable def m5410 : CheckedMaskMove where
  level := 5
  source := 1943595
  destination := 44026
  witness := ⟨#[0, 6, 4, 3, 2, 1, 5], #[0, 5, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5411 in the degree row witness data. -/
noncomputable def m5411 : CheckedMaskMove where
  level := 5
  source := 1944075
  destination := 44413
  witness := ⟨#[2, 5, 3, 4, 1, 0, 6], #[5, 4, 0, 2, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5412 in the degree row witness data. -/
noncomputable def m5412 : CheckedMaskMove where
  level := 5
  source := 1944107
  destination := 44926
  witness := ⟨#[1, 6, 4, 3, 2, 0, 5], #[5, 0, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5413 in the degree row witness data. -/
noncomputable def m5413 : CheckedMaskMove where
  level := 5
  source := 1944195
  destination := 59069
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5414 in the degree row witness data. -/
noncomputable def m5414 : CheckedMaskMove where
  level := 5
  source := 1944195
  destination := 59069
  witness := ⟨#[2, 6, 5, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5415 in the degree row witness data. -/
noncomputable def m5415 : CheckedMaskMove where
  level := 5
  source := 1944227
  destination := 61245
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5416 in the degree row witness data. -/
noncomputable def m5416 : CheckedMaskMove where
  level := 5
  source := 1944227
  destination := 61245
  witness := ⟨#[2, 6, 5, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5417 in the degree row witness data. -/
noncomputable def m5417 : CheckedMaskMove where
  level := 5
  source := 1944587
  destination := 114040
  witness := ⟨#[0, 6, 5, 3, 4, 2, 1], #[0, 6, 5, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5418 in the degree row witness data. -/
noncomputable def m5418 : CheckedMaskMove where
  level := 5
  source := 1944707
  destination := 114040
  witness := ⟨#[6, 0, 1, 4, 3, 2, 5], #[1, 2, 5, 4, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5419 in the degree row witness data. -/
noncomputable def m5419 : CheckedMaskMove where
  level := 5
  source := 2009131
  destination := 48060
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5420 in the degree row witness data. -/
noncomputable def m5420 : CheckedMaskMove where
  level := 5
  source := 2009131
  destination := 48060
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5421 in the degree row witness data. -/
noncomputable def m5421 : CheckedMaskMove where
  level := 5
  source := 2009131
  destination := 48060
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5422 in the degree row witness data. -/
noncomputable def m5422 : CheckedMaskMove where
  level := 5
  source := 2009131
  destination := 48060
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5423 in the degree row witness data. -/
noncomputable def m5423 : CheckedMaskMove where
  level := 5
  source := 2009611
  destination := 48828
  witness := ⟨#[1, 6, 5, 2, 3, 0, 4], #[5, 0, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5424 in the degree row witness data. -/
noncomputable def m5424 : CheckedMaskMove where
  level := 5
  source := 2009643
  destination := 49084
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5425 in the degree row witness data. -/
noncomputable def m5425 : CheckedMaskMove where
  level := 5
  source := 2009643
  destination := 49084
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5426 in the degree row witness data. -/
noncomputable def m5426 : CheckedMaskMove where
  level := 5
  source := 2009643
  destination := 49084
  witness := ⟨#[1, 6, 5, 2, 3, 0, 4], #[5, 0, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5427 in the degree row witness data. -/
noncomputable def m5427 : CheckedMaskMove where
  level := 5
  source := 2009643
  destination := 49084
  witness := ⟨#[1, 6, 5, 2, 4, 0, 3], #[5, 0, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5428 in the degree row witness data. -/
noncomputable def m5428 : CheckedMaskMove where
  level := 5
  source := 2009731
  destination := 59324
  witness := ⟨#[2, 5, 6, 0, 3, 1, 4], #[3, 5, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5429 in the degree row witness data. -/
noncomputable def m5429 : CheckedMaskMove where
  level := 5
  source := 2009731
  destination := 59324
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5430 in the degree row witness data. -/
noncomputable def m5430 : CheckedMaskMove where
  level := 5
  source := 2009731
  destination := 59324
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5431 in the degree row witness data. -/
noncomputable def m5431 : CheckedMaskMove where
  level := 5
  source := 2009731
  destination := 59324
  witness := ⟨#[2, 6, 5, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5432 in the degree row witness data. -/
noncomputable def m5432 : CheckedMaskMove where
  level := 5
  source := 2009763
  destination := 61372
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5433 in the degree row witness data. -/
noncomputable def m5433 : CheckedMaskMove where
  level := 5
  source := 2009763
  destination := 61372
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5434 in the degree row witness data. -/
noncomputable def m5434 : CheckedMaskMove where
  level := 5
  source := 2009763
  destination := 61372
  witness := ⟨#[2, 6, 5, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5435 in the degree row witness data. -/
noncomputable def m5435 : CheckedMaskMove where
  level := 5
  source := 2010123
  destination := 61113
  witness := ⟨#[3, 4, 2, 5, 1, 6, 0], #[6, 4, 2, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5436 in the degree row witness data. -/
noncomputable def m5436 : CheckedMaskMove where
  level := 5
  source := 2010123
  destination := 61113
  witness := ⟨#[3, 4, 2, 6, 1, 5, 0], #[6, 4, 2, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5437 in the degree row witness data. -/
noncomputable def m5437 : CheckedMaskMove where
  level := 5
  source := 2010243
  destination := 114040
  witness := ⟨#[6, 1, 0, 4, 3, 5, 2], #[2, 1, 6, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5438 in the degree row witness data. -/
noncomputable def m5438 : CheckedMaskMove where
  level := 5
  source := 2074667
  destination := 48124
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5439 in the degree row witness data. -/
noncomputable def m5439 : CheckedMaskMove where
  level := 5
  source := 2074667
  destination := 48124
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5440 in the degree row witness data. -/
noncomputable def m5440 : CheckedMaskMove where
  level := 5
  source := 2074667
  destination := 48124
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5441 in the degree row witness data. -/
noncomputable def m5441 : CheckedMaskMove where
  level := 5
  source := 2074667
  destination := 48124
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5442 in the degree row witness data. -/
noncomputable def m5442 : CheckedMaskMove where
  level := 5
  source := 2075147
  destination := 48830
  witness := ⟨#[1, 6, 5, 2, 3, 0, 4], #[5, 0, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5443 in the degree row witness data. -/
noncomputable def m5443 : CheckedMaskMove where
  level := 5
  source := 2075179
  destination := 49086
  witness := ⟨#[1, 6, 5, 2, 3, 0, 4], #[5, 0, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5444 in the degree row witness data. -/
noncomputable def m5444 : CheckedMaskMove where
  level := 5
  source := 2075179
  destination := 49086
  witness := ⟨#[1, 6, 5, 2, 4, 0, 3], #[5, 0, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5445 in the degree row witness data. -/
noncomputable def m5445 : CheckedMaskMove where
  level := 5
  source := 2075267
  destination := 59325
  witness := ⟨#[2, 5, 6, 0, 3, 1, 4], #[3, 5, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5446 in the degree row witness data. -/
noncomputable def m5446 : CheckedMaskMove where
  level := 5
  source := 2075267
  destination := 59325
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5447 in the degree row witness data. -/
noncomputable def m5447 : CheckedMaskMove where
  level := 5
  source := 2075267
  destination := 59325
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5448 in the degree row witness data. -/
noncomputable def m5448 : CheckedMaskMove where
  level := 5
  source := 2075267
  destination := 59325
  witness := ⟨#[2, 6, 5, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5449 in the degree row witness data. -/
noncomputable def m5449 : CheckedMaskMove where
  level := 5
  source := 2075299
  destination := 61373
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5450 in the degree row witness data. -/
noncomputable def m5450 : CheckedMaskMove where
  level := 5
  source := 2075299
  destination := 61373
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5451 in the degree row witness data. -/
noncomputable def m5451 : CheckedMaskMove where
  level := 5
  source := 2075299
  destination := 61373
  witness := ⟨#[2, 6, 5, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5452 in the degree row witness data. -/
noncomputable def m5452 : CheckedMaskMove where
  level := 5
  source := 2075659
  destination := 114168
  witness := ⟨#[0, 6, 5, 2, 4, 3, 1], #[0, 6, 3, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5453 in the degree row witness data. -/
noncomputable def m5453 : CheckedMaskMove where
  level := 5
  source := 2075659
  destination := 114168
  witness := ⟨#[0, 6, 5, 3, 4, 2, 1], #[0, 6, 5, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5454 in the degree row witness data. -/
noncomputable def m5454 : CheckedMaskMove where
  level := 5
  source := 2075779
  destination := 120443
  witness := ⟨#[3, 4, 5, 0, 6, 1, 2], #[3, 5, 6, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5455 in the degree row witness data. -/
noncomputable def m5455 : CheckedMaskMove where
  level := 5
  source := 2075779
  destination := 120443
  witness := ⟨#[3, 5, 4, 0, 6, 2, 1], #[3, 6, 5, 0, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5456 in the degree row witness data. -/
noncomputable def m5456 : CheckedMaskMove where
  level := 4
  source := 6979
  destination := 954
  witness := ⟨#[4, 1, 0, 2, 3, 5], #[2, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5457 in the degree row witness data. -/
noncomputable def m5457 : CheckedMaskMove where
  level := 4
  source := 6979
  destination := 954
  witness := ⟨#[5, 0, 1, 2, 3, 4], #[1, 2, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5458 in the degree row witness data. -/
noncomputable def m5458 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5459 in the degree row witness data. -/
noncomputable def m5459 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[3, 1, 0, 5, 4, 2], #[2, 1, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5460 in the degree row witness data. -/
noncomputable def m5460 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[3, 1, 2, 4, 5, 0], #[5, 1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5461 in the degree row witness data. -/
noncomputable def m5461 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[3, 2, 1, 4, 5, 0], #[5, 2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5462 in the degree row witness data. -/
noncomputable def m5462 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[5, 0, 1, 4, 3, 2], #[1, 2, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5463 in the degree row witness data. -/
noncomputable def m5463 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[5, 1, 0, 4, 3, 2], #[2, 1, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5464 in the degree row witness data. -/
noncomputable def m5464 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[5, 1, 2, 4, 3, 0], #[5, 1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5465 in the degree row witness data. -/
noncomputable def m5465 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[5, 2, 0, 4, 3, 1], #[2, 5, 1, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5466 in the degree row witness data. -/
noncomputable def m5466 : CheckedMaskMove where
  level := 4
  source := 26323
  destination := 4060
  witness := ⟨#[5, 2, 1, 4, 3, 0], #[5, 2, 1, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5467 in the degree row witness data. -/
noncomputable def m5467 : CheckedMaskMove where
  level := 5
  source := 1092227
  destination := 7084
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5468 in the degree row witness data. -/
noncomputable def m5468 : CheckedMaskMove where
  level := 5
  source := 1092259
  destination := 15276
  witness := ⟨#[1, 4, 3, 0, 6, 2, 5], #[3, 0, 5, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5469 in the degree row witness data. -/
noncomputable def m5469 : CheckedMaskMove where
  level := 5
  source := 1092259
  destination := 15276
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5470 in the degree row witness data. -/
noncomputable def m5470 : CheckedMaskMove where
  level := 5
  source := 1092259
  destination := 15276
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5471 in the degree row witness data. -/
noncomputable def m5471 : CheckedMaskMove where
  level := 5
  source := 1092267
  destination := 15804
  witness := ⟨#[0, 3, 4, 1, 6, 2, 5], #[0, 3, 5, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5472 in the degree row witness data. -/
noncomputable def m5472 : CheckedMaskMove where
  level := 5
  source := 1092267
  destination := 15804
  witness := ⟨#[0, 3, 4, 2, 5, 1, 6], #[0, 5, 3, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5473 in the degree row witness data. -/
noncomputable def m5473 : CheckedMaskMove where
  level := 5
  source := 1092747
  destination := 44856
  witness := ⟨#[0, 4, 5, 1, 6, 2, 3], #[0, 3, 5, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5474 in the degree row witness data. -/
noncomputable def m5474 : CheckedMaskMove where
  level := 5
  source := 1157763
  destination := 7085
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5475 in the degree row witness data. -/
noncomputable def m5475 : CheckedMaskMove where
  level := 5
  source := 1157803
  destination := 15868
  witness := ⟨#[0, 3, 4, 1, 6, 2, 5], #[0, 3, 5, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5476 in the degree row witness data. -/
noncomputable def m5476 : CheckedMaskMove where
  level := 5
  source := 1157803
  destination := 15868
  witness := ⟨#[0, 3, 4, 2, 5, 1, 6], #[0, 5, 3, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5477 in the degree row witness data. -/
noncomputable def m5477 : CheckedMaskMove where
  level := 5
  source := 1158283
  destination := 44858
  witness := ⟨#[1, 4, 5, 0, 6, 2, 3], #[3, 0, 5, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5478 in the degree row witness data. -/
noncomputable def m5478 : CheckedMaskMove where
  level := 5
  source := 1223331
  destination := 15292
  witness := ⟨#[1, 4, 3, 0, 6, 2, 5], #[3, 0, 5, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5479 in the degree row witness data. -/
noncomputable def m5479 : CheckedMaskMove where
  level := 5
  source := 1223331
  destination := 15292
  witness := ⟨#[1, 4, 5, 0, 6, 2, 3], #[3, 0, 5, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5480 in the degree row witness data. -/
noncomputable def m5480 : CheckedMaskMove where
  level := 5
  source := 1223331
  destination := 15292
  witness := ⟨#[1, 5, 3, 0, 6, 2, 4], #[3, 0, 5, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5481 in the degree row witness data. -/
noncomputable def m5481 : CheckedMaskMove where
  level := 5
  source := 1223331
  destination := 15292
  witness := ⟨#[1, 5, 4, 0, 6, 2, 3], #[3, 0, 5, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5482 in the degree row witness data. -/
noncomputable def m5482 : CheckedMaskMove where
  level := 5
  source := 1223331
  destination := 15292
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5483 in the degree row witness data. -/
noncomputable def m5483 : CheckedMaskMove where
  level := 5
  source := 1223331
  destination := 15292
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5484 in the degree row witness data. -/
noncomputable def m5484 : CheckedMaskMove where
  level := 5
  source := 1223331
  destination := 15292
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5485 in the degree row witness data. -/
noncomputable def m5485 : CheckedMaskMove where
  level := 5
  source := 1223331
  destination := 15292
  witness := ⟨#[2, 4, 5, 0, 6, 1, 3], #[3, 5, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5486 in the degree row witness data. -/
noncomputable def m5486 : CheckedMaskMove where
  level := 5
  source := 1223331
  destination := 15292
  witness := ⟨#[2, 5, 3, 0, 6, 1, 4], #[3, 5, 0, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5487 in the degree row witness data. -/
noncomputable def m5487 : CheckedMaskMove where
  level := 5
  source := 1223339
  destination := 16316
  witness := ⟨#[0, 3, 4, 1, 6, 2, 5], #[0, 3, 5, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5488 in the degree row witness data. -/
noncomputable def m5488 : CheckedMaskMove where
  level := 5
  source := 1223339
  destination := 16316
  witness := ⟨#[0, 3, 5, 1, 6, 2, 4], #[0, 3, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5489 in the degree row witness data. -/
noncomputable def m5489 : CheckedMaskMove where
  level := 5
  source := 1223819
  destination := 44858
  witness := ⟨#[1, 5, 4, 0, 6, 3, 2], #[3, 0, 6, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5490 in the degree row witness data. -/
noncomputable def m5490 : CheckedMaskMove where
  level := 5
  source := 1288867
  destination := 15293
  witness := ⟨#[2, 5, 3, 0, 6, 1, 4], #[3, 5, 0, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5491 in the degree row witness data. -/
noncomputable def m5491 : CheckedMaskMove where
  level := 5
  source := 1288867
  destination := 15293
  witness := ⟨#[2, 5, 4, 0, 6, 1, 3], #[3, 5, 0, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5492 in the degree row witness data. -/
noncomputable def m5492 : CheckedMaskMove where
  level := 5
  source := 1288875
  destination := 16318
  witness := ⟨#[1, 3, 4, 0, 6, 2, 5], #[3, 0, 5, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5493 in the degree row witness data. -/
noncomputable def m5493 : CheckedMaskMove where
  level := 5
  source := 1288875
  destination := 16318
  witness := ⟨#[1, 3, 5, 0, 6, 2, 4], #[3, 0, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5494 in the degree row witness data. -/
noncomputable def m5494 : CheckedMaskMove where
  level := 5
  source := 1289355
  destination := 44862
  witness := ⟨#[1, 4, 5, 0, 6, 2, 3], #[3, 0, 5, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5495 in the degree row witness data. -/
noncomputable def m5495 : CheckedMaskMove where
  level := 5
  source := 1354403
  destination := 15804
  witness := ⟨#[2, 4, 3, 1, 6, 0, 5], #[5, 3, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5496 in the degree row witness data. -/
noncomputable def m5496 : CheckedMaskMove where
  level := 5
  source := 1354411
  destination := 16316
  witness := ⟨#[0, 3, 4, 2, 5, 1, 6], #[0, 5, 3, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5497 in the degree row witness data. -/
noncomputable def m5497 : CheckedMaskMove where
  level := 5
  source := 1354891
  destination := 61112
  witness := ⟨#[1, 3, 5, 2, 6, 0, 4], #[5, 0, 3, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5498 in the degree row witness data. -/
noncomputable def m5498 : CheckedMaskMove where
  level := 5
  source := 1354891
  destination := 61112
  witness := ⟨#[5, 0, 1, 6, 2, 3, 4], #[1, 2, 4, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5499 in the degree row witness data. -/
noncomputable def m5499 : CheckedMaskMove where
  level := 5
  source := 1419947
  destination := 16318
  witness := ⟨#[1, 3, 4, 2, 5, 0, 6], #[5, 0, 3, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5500 in the degree row witness data. -/
noncomputable def m5500 : CheckedMaskMove where
  level := 5
  source := 1419947
  destination := 16318
  witness := ⟨#[1, 4, 3, 2, 5, 0, 6], #[5, 0, 3, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5501 in the degree row witness data. -/
noncomputable def m5501 : CheckedMaskMove where
  level := 5
  source := 1420427
  destination := 61113
  witness := ⟨#[2, 3, 5, 1, 6, 0, 4], #[5, 3, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5502 in the degree row witness data. -/
noncomputable def m5502 : CheckedMaskMove where
  level := 5
  source := 1485443
  destination := 8124
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5503 in the degree row witness data. -/
noncomputable def m5503 : CheckedMaskMove where
  level := 5
  source := 1485443
  destination := 8124
  witness := ⟨#[2, 4, 3, 0, 5, 1, 6], #[3, 5, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5504 in the degree row witness data. -/
noncomputable def m5504 : CheckedMaskMove where
  level := 5
  source := 1485443
  destination := 8124
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5505 in the degree row witness data. -/
noncomputable def m5505 : CheckedMaskMove where
  level := 5
  source := 1485443
  destination := 8124
  witness := ⟨#[2, 4, 3, 1, 6, 0, 5], #[5, 3, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5506 in the degree row witness data. -/
noncomputable def m5506 : CheckedMaskMove where
  level := 5
  source := 1485475
  destination := 16316
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5507 in the degree row witness data. -/
noncomputable def m5507 : CheckedMaskMove where
  level := 5
  source := 1485475
  destination := 16316
  witness := ⟨#[2, 4, 5, 0, 6, 1, 3], #[3, 5, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5508 in the degree row witness data. -/
noncomputable def m5508 : CheckedMaskMove where
  level := 5
  source := 1485475
  destination := 16316
  witness := ⟨#[2, 5, 3, 0, 6, 1, 4], #[3, 5, 0, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5509 in the degree row witness data. -/
noncomputable def m5509 : CheckedMaskMove where
  level := 5
  source := 1485475
  destination := 16316
  witness := ⟨#[2, 5, 4, 0, 6, 1, 3], #[3, 5, 0, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5510 in the degree row witness data. -/
noncomputable def m5510 : CheckedMaskMove where
  level := 5
  source := 1485475
  destination := 16316
  witness := ⟨#[2, 5, 4, 1, 6, 0, 3], #[5, 3, 0, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5511 in the degree row witness data. -/
noncomputable def m5511 : CheckedMaskMove where
  level := 5
  source := 1485483
  destination := 32700
  witness := ⟨#[0, 3, 4, 1, 5, 2, 6], #[0, 3, 5, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5512 in the degree row witness data. -/
noncomputable def m5512 : CheckedMaskMove where
  level := 5
  source := 1485483
  destination := 32700
  witness := ⟨#[0, 3, 4, 2, 5, 1, 6], #[0, 5, 3, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5513 in the degree row witness data. -/
noncomputable def m5513 : CheckedMaskMove where
  level := 5
  source := 1485483
  destination := 32700
  witness := ⟨#[0, 3, 5, 1, 6, 2, 4], #[0, 3, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5514 in the degree row witness data. -/
noncomputable def m5514 : CheckedMaskMove where
  level := 5
  source := 1485483
  destination := 32700
  witness := ⟨#[0, 3, 5, 2, 6, 1, 4], #[0, 5, 3, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5515 in the degree row witness data. -/
noncomputable def m5515 : CheckedMaskMove where
  level := 5
  source := 1485963
  destination := 61244
  witness := ⟨#[1, 4, 5, 0, 6, 2, 3], #[3, 0, 5, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5516 in the degree row witness data. -/
noncomputable def m5516 : CheckedMaskMove where
  level := 5
  source := 1550979
  destination := 8125
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5517 in the degree row witness data. -/
noncomputable def m5517 : CheckedMaskMove where
  level := 5
  source := 1550979
  destination := 8125
  witness := ⟨#[2, 4, 3, 0, 5, 1, 6], #[3, 5, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5518 in the degree row witness data. -/
noncomputable def m5518 : CheckedMaskMove where
  level := 5
  source := 1550979
  destination := 8125
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5519 in the degree row witness data. -/
noncomputable def m5519 : CheckedMaskMove where
  level := 5
  source := 1550979
  destination := 8125
  witness := ⟨#[2, 4, 3, 1, 6, 0, 5], #[5, 3, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5520 in the degree row witness data. -/
noncomputable def m5520 : CheckedMaskMove where
  level := 5
  source := 1551011
  destination := 16317
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5521 in the degree row witness data. -/
noncomputable def m5521 : CheckedMaskMove where
  level := 5
  source := 1551011
  destination := 16317
  witness := ⟨#[2, 4, 5, 0, 6, 1, 3], #[3, 5, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5522 in the degree row witness data. -/
noncomputable def m5522 : CheckedMaskMove where
  level := 5
  source := 1551011
  destination := 16317
  witness := ⟨#[2, 5, 3, 0, 6, 1, 4], #[3, 5, 0, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5523 in the degree row witness data. -/
noncomputable def m5523 : CheckedMaskMove where
  level := 5
  source := 1551011
  destination := 16317
  witness := ⟨#[2, 5, 4, 0, 6, 1, 3], #[3, 5, 0, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5524 in the degree row witness data. -/
noncomputable def m5524 : CheckedMaskMove where
  level := 5
  source := 1551011
  destination := 16317
  witness := ⟨#[2, 5, 4, 1, 6, 0, 3], #[5, 3, 0, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5525 in the degree row witness data. -/
noncomputable def m5525 : CheckedMaskMove where
  level := 5
  source := 1551019
  destination := 32701
  witness := ⟨#[2, 3, 4, 0, 5, 1, 6], #[3, 5, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5526 in the degree row witness data. -/
noncomputable def m5526 : CheckedMaskMove where
  level := 5
  source := 1551019
  destination := 32701
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5527 in the degree row witness data. -/
noncomputable def m5527 : CheckedMaskMove where
  level := 5
  source := 1551019
  destination := 32701
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5528 in the degree row witness data. -/
noncomputable def m5528 : CheckedMaskMove where
  level := 5
  source := 1551019
  destination := 32701
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5529 in the degree row witness data. -/
noncomputable def m5529 : CheckedMaskMove where
  level := 5
  source := 1551019
  destination := 32701
  witness := ⟨#[2, 4, 5, 1, 6, 0, 3], #[5, 3, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5530 in the degree row witness data. -/
noncomputable def m5530 : CheckedMaskMove where
  level := 5
  source := 1551499
  destination := 61245
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5531 in the degree row witness data. -/
noncomputable def m5531 : CheckedMaskMove where
  level := 5
  source := 1616515
  destination := 44856
  witness := ⟨#[6, 1, 0, 4, 3, 5, 2], #[2, 1, 6, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5532 in the degree row witness data. -/
noncomputable def m5532 : CheckedMaskMove where
  level := 5
  source := 1616547
  destination := 61112
  witness := ⟨#[1, 6, 5, 0, 4, 2, 3], #[3, 0, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5533 in the degree row witness data. -/
noncomputable def m5533 : CheckedMaskMove where
  level := 5
  source := 1616547
  destination := 61112
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5534 in the degree row witness data. -/
noncomputable def m5534 : CheckedMaskMove where
  level := 5
  source := 1616547
  destination := 61112
  witness := ⟨#[2, 6, 5, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5535 in the degree row witness data. -/
noncomputable def m5535 : CheckedMaskMove where
  level := 5
  source := 1616547
  destination := 61112
  witness := ⟨#[5, 2, 1, 3, 4, 6, 0], #[6, 2, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5536 in the degree row witness data. -/
noncomputable def m5536 : CheckedMaskMove where
  level := 5
  source := 1616547
  destination := 61112
  witness := ⟨#[6, 2, 1, 3, 4, 5, 0], #[6, 2, 1, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5537 in the degree row witness data. -/
noncomputable def m5537 : CheckedMaskMove where
  level := 5
  source := 1616555
  destination := 61244
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5538 in the degree row witness data. -/
noncomputable def m5538 : CheckedMaskMove where
  level := 5
  source := 1616555
  destination := 61244
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5539 in the degree row witness data. -/
noncomputable def m5539 : CheckedMaskMove where
  level := 5
  source := 1617035
  destination := 61112
  witness := ⟨#[1, 5, 3, 2, 6, 4, 0], #[6, 0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5540 in the degree row witness data. -/
noncomputable def m5540 : CheckedMaskMove where
  level := 5
  source := 1617035
  destination := 61112
  witness := ⟨#[5, 1, 0, 6, 2, 4, 3], #[2, 1, 4, 6, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5541 in the degree row witness data. -/
noncomputable def m5541 : CheckedMaskMove where
  level := 5
  source := 1682051
  destination := 59065
  witness := ⟨#[2, 6, 5, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5542 in the degree row witness data. -/
noncomputable def m5542 : CheckedMaskMove where
  level := 5
  source := 1682091
  destination := 61308
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5543 in the degree row witness data. -/
noncomputable def m5543 : CheckedMaskMove where
  level := 5
  source := 1682091
  destination := 61308
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5544 in the degree row witness data. -/
noncomputable def m5544 : CheckedMaskMove where
  level := 5
  source := 1682571
  destination := 61244
  witness := ⟨#[1, 5, 4, 0, 6, 3, 2], #[3, 0, 6, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5545 in the degree row witness data. -/
noncomputable def m5545 : CheckedMaskMove where
  level := 5
  source := 1682571
  destination := 61244
  witness := ⟨#[2, 5, 3, 0, 6, 4, 1], #[3, 6, 0, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5546 in the degree row witness data. -/
noncomputable def m5546 : CheckedMaskMove where
  level := 5
  source := 1747619
  destination := 61116
  witness := ⟨#[1, 6, 5, 0, 4, 2, 3], #[3, 0, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5547 in the degree row witness data. -/
noncomputable def m5547 : CheckedMaskMove where
  level := 5
  source := 1747619
  destination := 61116
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5548 in the degree row witness data. -/
noncomputable def m5548 : CheckedMaskMove where
  level := 5
  source := 1747619
  destination := 61116
  witness := ⟨#[2, 6, 5, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5549 in the degree row witness data. -/
noncomputable def m5549 : CheckedMaskMove where
  level := 5
  source := 1747619
  destination := 61116
  witness := ⟨#[5, 2, 1, 3, 4, 6, 0], #[6, 2, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5550 in the degree row witness data. -/
noncomputable def m5550 : CheckedMaskMove where
  level := 5
  source := 1747619
  destination := 61116
  witness := ⟨#[6, 2, 1, 3, 4, 5, 0], #[6, 2, 1, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5551 in the degree row witness data. -/
noncomputable def m5551 : CheckedMaskMove where
  level := 5
  source := 1747627
  destination := 61372
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5552 in the degree row witness data. -/
noncomputable def m5552 : CheckedMaskMove where
  level := 5
  source := 1748107
  destination := 61113
  witness := ⟨#[2, 5, 3, 1, 6, 4, 0], #[6, 3, 0, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5553 in the degree row witness data. -/
noncomputable def m5553 : CheckedMaskMove where
  level := 5
  source := 1813163
  destination := 61374
  witness := ⟨#[1, 5, 6, 0, 4, 2, 3], #[3, 0, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5554 in the degree row witness data. -/
noncomputable def m5554 : CheckedMaskMove where
  level := 5
  source := 1813643
  destination := 61245
  witness := ⟨#[2, 5, 3, 0, 6, 4, 1], #[3, 6, 0, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5555 in the degree row witness data. -/
noncomputable def m5555 : CheckedMaskMove where
  level := 5
  source := 1878691
  destination := 61244
  witness := ⟨#[2, 6, 5, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5556 in the degree row witness data. -/
noncomputable def m5556 : CheckedMaskMove where
  level := 5
  source := 1878699
  destination := 61372
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5557 in the degree row witness data. -/
noncomputable def m5557 : CheckedMaskMove where
  level := 5
  source := 1878699
  destination := 61372
  witness := ⟨#[1, 5, 6, 2, 3, 0, 4], #[5, 0, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5558 in the degree row witness data. -/
noncomputable def m5558 : CheckedMaskMove where
  level := 5
  source := 1879179
  destination := 61244
  witness := ⟨#[5, 1, 2, 6, 0, 3, 4], #[4, 1, 2, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5559 in the degree row witness data. -/
noncomputable def m5559 : CheckedMaskMove where
  level := 5
  source := 1879179
  destination := 61244
  witness := ⟨#[5, 2, 1, 6, 0, 4, 3], #[4, 2, 1, 6, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5560 in the degree row witness data. -/
noncomputable def m5560 : CheckedMaskMove where
  level := 5
  source := 1944235
  destination := 61374
  witness := ⟨#[1, 5, 6, 2, 3, 0, 4], #[5, 0, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5561 in the degree row witness data. -/
noncomputable def m5561 : CheckedMaskMove where
  level := 5
  source := 1944235
  destination := 61374
  witness := ⟨#[1, 6, 5, 2, 3, 0, 4], #[5, 0, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5562 in the degree row witness data. -/
noncomputable def m5562 : CheckedMaskMove where
  level := 5
  source := 1944715
  destination := 122682
  witness := ⟨#[1, 5, 6, 0, 4, 2, 3], #[3, 0, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5563 in the degree row witness data. -/
noncomputable def m5563 : CheckedMaskMove where
  level := 5
  source := 1944715
  destination := 122682
  witness := ⟨#[5, 1, 3, 4, 0, 2, 6], #[4, 1, 5, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5564 in the degree row witness data. -/
noncomputable def m5564 : CheckedMaskMove where
  level := 5
  source := 2009731
  destination := 59324
  witness := ⟨#[2, 6, 5, 0, 3, 1, 4], #[3, 5, 0, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5565 in the degree row witness data. -/
noncomputable def m5565 : CheckedMaskMove where
  level := 5
  source := 2009731
  destination := 59324
  witness := ⟨#[2, 6, 5, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5566 in the degree row witness data. -/
noncomputable def m5566 : CheckedMaskMove where
  level := 5
  source := 2009763
  destination := 61372
  witness := ⟨#[2, 6, 5, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5567 in the degree row witness data. -/
noncomputable def m5567 : CheckedMaskMove where
  level := 5
  source := 2009771
  destination := 65468
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5568 in the degree row witness data. -/
noncomputable def m5568 : CheckedMaskMove where
  level := 5
  source := 2009771
  destination := 65468
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5569 in the degree row witness data. -/
noncomputable def m5569 : CheckedMaskMove where
  level := 5
  source := 2009771
  destination := 65468
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5570 in the degree row witness data. -/
noncomputable def m5570 : CheckedMaskMove where
  level := 5
  source := 2009771
  destination := 65468
  witness := ⟨#[1, 5, 6, 2, 4, 0, 3], #[5, 0, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5571 in the degree row witness data. -/
noncomputable def m5571 : CheckedMaskMove where
  level := 5
  source := 2010251
  destination := 122682
  witness := ⟨#[1, 6, 5, 0, 4, 3, 2], #[3, 0, 6, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5572 in the degree row witness data. -/
noncomputable def m5572 : CheckedMaskMove where
  level := 5
  source := 2075267
  destination := 59325
  witness := ⟨#[2, 6, 5, 0, 3, 1, 4], #[3, 5, 0, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5573 in the degree row witness data. -/
noncomputable def m5573 : CheckedMaskMove where
  level := 5
  source := 2075267
  destination := 59325
  witness := ⟨#[2, 6, 5, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5574 in the degree row witness data. -/
noncomputable def m5574 : CheckedMaskMove where
  level := 5
  source := 2075299
  destination := 61373
  witness := ⟨#[2, 6, 5, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5575 in the degree row witness data. -/
noncomputable def m5575 : CheckedMaskMove where
  level := 5
  source := 2075307
  destination := 65469
  witness := ⟨#[2, 5, 6, 0, 3, 1, 4], #[3, 5, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5576 in the degree row witness data. -/
noncomputable def m5576 : CheckedMaskMove where
  level := 5
  source := 2075307
  destination := 65469
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5577 in the degree row witness data. -/
noncomputable def m5577 : CheckedMaskMove where
  level := 5
  source := 2075307
  destination := 65469
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5578 in the degree row witness data. -/
noncomputable def m5578 : CheckedMaskMove where
  level := 5
  source := 2075307
  destination := 65469
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5579 in the degree row witness data. -/
noncomputable def m5579 : CheckedMaskMove where
  level := 5
  source := 2075307
  destination := 65469
  witness := ⟨#[2, 6, 5, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5580 in the degree row witness data. -/
noncomputable def m5580 : CheckedMaskMove where
  level := 5
  source := 2075787
  destination := 122686
  witness := ⟨#[1, 5, 6, 0, 4, 2, 3], #[3, 0, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5581 in the degree row witness data. -/
noncomputable def m5581 : CheckedMaskMove where
  level := 5
  source := 1092267
  destination := 15804
  witness := ⟨#[0, 4, 3, 1, 6, 2, 5], #[0, 3, 5, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5582 in the degree row witness data. -/
noncomputable def m5582 : CheckedMaskMove where
  level := 5
  source := 1092267
  destination := 15804
  witness := ⟨#[0, 4, 3, 2, 5, 1, 6], #[0, 5, 3, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5583 in the degree row witness data. -/
noncomputable def m5583 : CheckedMaskMove where
  level := 5
  source := 1092747
  destination := 44856
  witness := ⟨#[0, 5, 4, 1, 6, 3, 2], #[0, 3, 6, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5584 in the degree row witness data. -/
noncomputable def m5584 : CheckedMaskMove where
  level := 5
  source := 1092747
  destination := 44856
  witness := ⟨#[1, 4, 5, 0, 6, 2, 3], #[3, 0, 5, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5585 in the degree row witness data. -/
noncomputable def m5585 : CheckedMaskMove where
  level := 5
  source := 1092747
  destination := 44856
  witness := ⟨#[1, 5, 4, 0, 6, 3, 2], #[3, 0, 6, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5586 in the degree row witness data. -/
noncomputable def m5586 : CheckedMaskMove where
  level := 5
  source := 1092867
  destination := 42232
  witness := ⟨#[6, 0, 1, 2, 5, 3, 4], #[1, 2, 3, 5, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5587 in the degree row witness data. -/
noncomputable def m5587 : CheckedMaskMove where
  level := 5
  source := 1092867
  destination := 42232
  witness := ⟨#[6, 0, 1, 3, 4, 2, 5], #[1, 2, 5, 3, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5588 in the degree row witness data. -/
noncomputable def m5588 : CheckedMaskMove where
  level := 5
  source := 1092867
  destination := 42232
  witness := ⟨#[6, 1, 0, 4, 3, 5, 2], #[2, 1, 6, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5589 in the degree row witness data. -/
noncomputable def m5589 : CheckedMaskMove where
  level := 5
  source := 1092867
  destination := 42232
  witness := ⟨#[6, 1, 0, 5, 2, 4, 3], #[2, 1, 4, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5590 in the degree row witness data. -/
noncomputable def m5590 : CheckedMaskMove where
  level := 5
  source := 1157803
  destination := 15868
  witness := ⟨#[0, 4, 3, 1, 6, 2, 5], #[0, 3, 5, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5591 in the degree row witness data. -/
noncomputable def m5591 : CheckedMaskMove where
  level := 5
  source := 1157803
  destination := 15868
  witness := ⟨#[0, 4, 3, 2, 5, 1, 6], #[0, 5, 3, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5592 in the degree row witness data. -/
noncomputable def m5592 : CheckedMaskMove where
  level := 5
  source := 1158403
  destination := 44280
  witness := ⟨#[4, 0, 3, 1, 6, 2, 5], #[1, 3, 5, 2, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5593 in the degree row witness data. -/
noncomputable def m5593 : CheckedMaskMove where
  level := 5
  source := 1158403
  destination := 44280
  witness := ⟨#[4, 0, 3, 2, 5, 1, 6], #[1, 5, 3, 2, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5594 in the degree row witness data. -/
noncomputable def m5594 : CheckedMaskMove where
  level := 5
  source := 1158403
  destination := 44280
  witness := ⟨#[5, 0, 2, 1, 6, 3, 4], #[1, 3, 2, 5, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5595 in the degree row witness data. -/
noncomputable def m5595 : CheckedMaskMove where
  level := 5
  source := 1158403
  destination := 44280
  witness := ⟨#[5, 0, 2, 3, 4, 1, 6], #[1, 5, 2, 3, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5596 in the degree row witness data. -/
noncomputable def m5596 : CheckedMaskMove where
  level := 5
  source := 1158403
  destination := 44280
  witness := ⟨#[6, 0, 1, 2, 5, 3, 4], #[1, 2, 3, 5, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5597 in the degree row witness data. -/
noncomputable def m5597 : CheckedMaskMove where
  level := 5
  source := 1158403
  destination := 44280
  witness := ⟨#[6, 0, 1, 3, 4, 2, 5], #[1, 2, 5, 3, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5598 in the degree row witness data. -/
noncomputable def m5598 : CheckedMaskMove where
  level := 5
  source := 1223339
  destination := 16316
  witness := ⟨#[0, 4, 3, 1, 6, 2, 5], #[0, 3, 5, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5599 in the degree row witness data. -/
noncomputable def m5599 : CheckedMaskMove where
  level := 5
  source := 1223339
  destination := 16316
  witness := ⟨#[0, 4, 5, 1, 6, 2, 3], #[0, 3, 5, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end
