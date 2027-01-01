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

/- ENReplay.RowMoves000325.P022 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 8800 in the degree row witness data. -/
noncomputable def m8800 : CheckedMaskMove where
  level := 5
  source := 687757
  destination := 112122
  witness := ⟨#[5, 0, 1, 2, 3, 6, 4], #[1, 2, 3, 4, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8801 in the degree row witness data. -/
noncomputable def m8801 : CheckedMaskMove where
  level := 5
  source := 688001
  destination := 7166
  witness := ⟨#[6, 0, 1, 3, 4, 5, 2], #[1, 2, 6, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8802 in the degree row witness data. -/
noncomputable def m8802 : CheckedMaskMove where
  level := 5
  source := 752297
  destination := 380278
  witness := ⟨#[1, 4, 0, 3, 6, 5, 2], #[2, 0, 6, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8803 in the degree row witness data. -/
noncomputable def m8803 : CheckedMaskMove where
  level := 5
  source := 752313
  destination := 380410
  witness := ⟨#[0, 5, 1, 3, 6, 4, 2], #[0, 2, 6, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8804 in the degree row witness data. -/
noncomputable def m8804 : CheckedMaskMove where
  level := 5
  source := 752313
  destination := 380410
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8805 in the degree row witness data. -/
noncomputable def m8805 : CheckedMaskMove where
  level := 5
  source := 752317
  destination := 380411
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8806 in the degree row witness data. -/
noncomputable def m8806 : CheckedMaskMove where
  level := 5
  source := 753289
  destination := 114044
  witness := ⟨#[6, 0, 2, 3, 1, 5, 4], #[1, 4, 2, 3, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8807 in the degree row witness data. -/
noncomputable def m8807 : CheckedMaskMove where
  level := 5
  source := 753293
  destination := 122683
  witness := ⟨#[5, 1, 2, 0, 3, 6, 4], #[3, 1, 2, 4, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8808 in the degree row witness data. -/
noncomputable def m8808 : CheckedMaskMove where
  level := 5
  source := 753537
  destination := 44030
  witness := ⟨#[6, 0, 1, 2, 4, 5, 3], #[1, 2, 3, 6, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8809 in the degree row witness data. -/
noncomputable def m8809 : CheckedMaskMove where
  level := 5
  source := 753537
  destination := 44030
  witness := ⟨#[6, 0, 1, 3, 5, 4, 2], #[1, 2, 6, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8810 in the degree row witness data. -/
noncomputable def m8810 : CheckedMaskMove where
  level := 5
  source := 817833
  destination := 48826
  witness := ⟨#[3, 1, 0, 6, 2, 5, 4], #[2, 1, 4, 0, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8811 in the degree row witness data. -/
noncomputable def m8811 : CheckedMaskMove where
  level := 5
  source := 817849
  destination := 114044
  witness := ⟨#[2, 1, 0, 6, 3, 4, 5], #[2, 1, 0, 4, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8812 in the degree row witness data. -/
noncomputable def m8812 : CheckedMaskMove where
  level := 5
  source := 817853
  destination := 120702
  witness := ⟨#[0, 3, 1, 5, 2, 4, 6], #[0, 2, 4, 1, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8813 in the degree row witness data. -/
noncomputable def m8813 : CheckedMaskMove where
  level := 5
  source := 818825
  destination := 15868
  witness := ⟨#[5, 0, 1, 6, 2, 3, 4], #[1, 2, 4, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8814 in the degree row witness data. -/
noncomputable def m8814 : CheckedMaskMove where
  level := 5
  source := 818829
  destination := 61308
  witness := ⟨#[3, 0, 1, 4, 2, 5, 6], #[1, 2, 4, 0, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8815 in the degree row witness data. -/
noncomputable def m8815 : CheckedMaskMove where
  level := 5
  source := 818829
  destination := 61308
  witness := ⟨#[4, 0, 2, 3, 1, 5, 6], #[1, 4, 2, 3, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8816 in the degree row witness data. -/
noncomputable def m8816 : CheckedMaskMove where
  level := 5
  source := 819073
  destination := 7166
  witness := ⟨#[6, 0, 1, 5, 2, 3, 4], #[1, 2, 4, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8817 in the degree row witness data. -/
noncomputable def m8817 : CheckedMaskMove where
  level := 5
  source := 883369
  destination := 380278
  witness := ⟨#[1, 4, 0, 5, 2, 3, 6], #[2, 0, 4, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8818 in the degree row witness data. -/
noncomputable def m8818 : CheckedMaskMove where
  level := 5
  source := 883385
  destination := 380406
  witness := ⟨#[1, 4, 0, 5, 2, 3, 6], #[2, 0, 4, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8819 in the degree row witness data. -/
noncomputable def m8819 : CheckedMaskMove where
  level := 5
  source := 883389
  destination := 380411
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8820 in the degree row witness data. -/
noncomputable def m8820 : CheckedMaskMove where
  level := 5
  source := 884361
  destination := 48892
  witness := ⟨#[6, 0, 2, 4, 1, 3, 5], #[1, 4, 2, 5, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8821 in the degree row witness data. -/
noncomputable def m8821 : CheckedMaskMove where
  level := 5
  source := 884365
  destination := 122748
  witness := ⟨#[5, 0, 2, 3, 1, 4, 6], #[1, 4, 2, 3, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8822 in the degree row witness data. -/
noncomputable def m8822 : CheckedMaskMove where
  level := 5
  source := 884365
  destination := 122748
  witness := ⟨#[6, 1, 3, 2, 0, 4, 5], #[4, 1, 3, 2, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8823 in the degree row witness data. -/
noncomputable def m8823 : CheckedMaskMove where
  level := 5
  source := 884609
  destination := 44030
  witness := ⟨#[6, 0, 1, 5, 3, 2, 4], #[1, 2, 5, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8824 in the degree row witness data. -/
noncomputable def m8824 : CheckedMaskMove where
  level := 5
  source := 948905
  destination := 122616
  witness := ⟨#[4, 0, 1, 5, 2, 6, 3], #[1, 2, 4, 6, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8825 in the degree row witness data. -/
noncomputable def m8825 : CheckedMaskMove where
  level := 5
  source := 948921
  destination := 384697
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8826 in the degree row witness data. -/
noncomputable def m8826 : CheckedMaskMove where
  level := 5
  source := 948921
  destination := 384697
  witness := ⟨#[3, 2, 0, 6, 5, 4, 1], #[2, 6, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8827 in the degree row witness data. -/
noncomputable def m8827 : CheckedMaskMove where
  level := 5
  source := 948921
  destination := 384697
  witness := ⟨#[4, 2, 1, 6, 5, 3, 0], #[6, 2, 1, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8828 in the degree row witness data. -/
noncomputable def m8828 : CheckedMaskMove where
  level := 5
  source := 948925
  destination := 384699
  witness := ⟨#[0, 6, 3, 1, 4, 2, 5], #[0, 3, 5, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8829 in the degree row witness data. -/
noncomputable def m8829 : CheckedMaskMove where
  level := 5
  source := 948925
  destination := 384699
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8830 in the degree row witness data. -/
noncomputable def m8830 : CheckedMaskMove where
  level := 5
  source := 949897
  destination := 48892
  witness := ⟨#[6, 0, 2, 4, 1, 5, 3], #[1, 4, 2, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8831 in the degree row witness data. -/
noncomputable def m8831 : CheckedMaskMove where
  level := 5
  source := 949901
  destination := 122748
  witness := ⟨#[5, 0, 2, 3, 1, 6, 4], #[1, 4, 2, 3, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8832 in the degree row witness data. -/
noncomputable def m8832 : CheckedMaskMove where
  level := 5
  source := 949901
  destination := 122748
  witness := ⟨#[6, 1, 3, 2, 0, 5, 4], #[4, 1, 3, 2, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8833 in the degree row witness data. -/
noncomputable def m8833 : CheckedMaskMove where
  level := 5
  source := 950145
  destination := 44030
  witness := ⟨#[6, 0, 1, 4, 2, 5, 3], #[1, 2, 4, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8834 in the degree row witness data. -/
noncomputable def m8834 : CheckedMaskMove where
  level := 5
  source := 950145
  destination := 44030
  witness := ⟨#[6, 0, 1, 5, 3, 4, 2], #[1, 2, 6, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8835 in the degree row witness data. -/
noncomputable def m8835 : CheckedMaskMove where
  level := 5
  source := 1014441
  destination := 384697
  witness := ⟨#[6, 2, 5, 3, 0, 4, 1], #[4, 6, 1, 3, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8836 in the degree row witness data. -/
noncomputable def m8836 : CheckedMaskMove where
  level := 5
  source := 1014457
  destination := 384699
  witness := ⟨#[1, 6, 4, 2, 5, 0, 3], #[5, 0, 3, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8837 in the degree row witness data. -/
noncomputable def m8837 : CheckedMaskMove where
  level := 5
  source := 1014461
  destination := 384763
  witness := ⟨#[0, 6, 3, 1, 4, 2, 5], #[0, 3, 5, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8838 in the degree row witness data. -/
noncomputable def m8838 : CheckedMaskMove where
  level := 5
  source := 1014461
  destination := 384763
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8839 in the degree row witness data. -/
noncomputable def m8839 : CheckedMaskMove where
  level := 5
  source := 1014461
  destination := 384763
  witness := ⟨#[1, 6, 4, 0, 3, 2, 5], #[3, 0, 5, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8840 in the degree row witness data. -/
noncomputable def m8840 : CheckedMaskMove where
  level := 5
  source := 1014461
  destination := 384763
  witness := ⟨#[1, 6, 4, 2, 5, 0, 3], #[5, 0, 3, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8841 in the degree row witness data. -/
noncomputable def m8841 : CheckedMaskMove where
  level := 5
  source := 1014461
  destination := 384763
  witness := ⟨#[2, 6, 5, 0, 3, 1, 4], #[3, 5, 0, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8842 in the degree row witness data. -/
noncomputable def m8842 : CheckedMaskMove where
  level := 5
  source := 1014461
  destination := 384763
  witness := ⟨#[2, 6, 5, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8843 in the degree row witness data. -/
noncomputable def m8843 : CheckedMaskMove where
  level := 5
  source := 1015433
  destination := 114556
  witness := ⟨#[6, 1, 3, 2, 0, 4, 5], #[4, 1, 3, 2, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8844 in the degree row witness data. -/
noncomputable def m8844 : CheckedMaskMove where
  level := 5
  source := 1015437
  destination := 128958
  witness := ⟨#[6, 2, 3, 0, 1, 4, 5], #[3, 4, 1, 2, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8845 in the degree row witness data. -/
noncomputable def m8845 : CheckedMaskMove where
  level := 5
  source := 1015681
  destination := 111614
  witness := ⟨#[6, 0, 1, 2, 3, 4, 5], #[1, 2, 3, 4, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8846 in the degree row witness data. -/
noncomputable def m8846 : CheckedMaskMove where
  level := 5
  source := 1015681
  destination := 111614
  witness := ⟨#[6, 0, 1, 4, 5, 2, 3], #[1, 2, 5, 6, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8847 in the degree row witness data. -/
noncomputable def m8847 : CheckedMaskMove where
  level := 5
  source := 32641
  destination := 1022
  witness := ⟨#[6, 0, 1, 2, 4, 3, 5], #[1, 2, 3, 5, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8848 in the degree row witness data. -/
noncomputable def m8848 : CheckedMaskMove where
  level := 5
  source := 425857
  destination := 41982
  witness := ⟨#[6, 0, 1, 2, 4, 3, 5], #[1, 2, 3, 5, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8849 in the degree row witness data. -/
noncomputable def m8849 : CheckedMaskMove where
  level := 5
  source := 491393
  destination := 44030
  witness := ⟨#[6, 0, 1, 2, 4, 3, 5], #[1, 2, 3, 5, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8850 in the degree row witness data. -/
noncomputable def m8850 : CheckedMaskMove where
  level := 5
  source := 622465
  destination := 41982
  witness := ⟨#[6, 0, 1, 2, 3, 5, 4], #[1, 2, 3, 4, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8851 in the degree row witness data. -/
noncomputable def m8851 : CheckedMaskMove where
  level := 5
  source := 884609
  destination := 44030
  witness := ⟨#[6, 0, 1, 4, 2, 3, 5], #[1, 2, 4, 5, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8852 in the degree row witness data. -/
noncomputable def m8852 : CheckedMaskMove where
  level := 3
  source := 397
  destination := 62
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8853 in the degree row witness data. -/
noncomputable def m8853 : CheckedMaskMove where
  level := 3
  source := 397
  destination := 62
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8854 in the degree row witness data. -/
noncomputable def m8854 : CheckedMaskMove where
  level := 3
  source := 425
  destination := 220
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8855 in the degree row witness data. -/
noncomputable def m8855 : CheckedMaskMove where
  level := 3
  source := 425
  destination := 220
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8856 in the degree row witness data. -/
noncomputable def m8856 : CheckedMaskMove where
  level := 3
  source := 425
  destination := 220
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8857 in the degree row witness data. -/
noncomputable def m8857 : CheckedMaskMove where
  level := 3
  source := 425
  destination := 220
  witness := ⟨#[2, 1, 0, 4, 3], #[2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8858 in the degree row witness data. -/
noncomputable def m8858 : CheckedMaskMove where
  level := 3
  source := 425
  destination := 220
  witness := ⟨#[2, 3, 4, 0, 1], #[3, 4, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8859 in the degree row witness data. -/
noncomputable def m8859 : CheckedMaskMove where
  level := 3
  source := 425
  destination := 220
  witness := ⟨#[3, 0, 1, 4, 2], #[1, 2, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8860 in the degree row witness data. -/
noncomputable def m8860 : CheckedMaskMove where
  level := 3
  source := 425
  destination := 220
  witness := ⟨#[4, 0, 2, 3, 1], #[1, 4, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8861 in the degree row witness data. -/
noncomputable def m8861 : CheckedMaskMove where
  level := 3
  source := 429
  destination := 221
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8862 in the degree row witness data. -/
noncomputable def m8862 : CheckedMaskMove where
  level := 3
  source := 453
  destination := 220
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8863 in the degree row witness data. -/
noncomputable def m8863 : CheckedMaskMove where
  level := 3
  source := 453
  destination := 220
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8864 in the degree row witness data. -/
noncomputable def m8864 : CheckedMaskMove where
  level := 3
  source := 453
  destination := 220
  witness := ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8865 in the degree row witness data. -/
noncomputable def m8865 : CheckedMaskMove where
  level := 3
  source := 453
  destination := 220
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8866 in the degree row witness data. -/
noncomputable def m8866 : CheckedMaskMove where
  level := 3
  source := 453
  destination := 220
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8867 in the degree row witness data. -/
noncomputable def m8867 : CheckedMaskMove where
  level := 3
  source := 453
  destination := 220
  witness := ⟨#[3, 2, 4, 0, 1], #[3, 4, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8868 in the degree row witness data. -/
noncomputable def m8868 : CheckedMaskMove where
  level := 3
  source := 453
  destination := 220
  witness := ⟨#[4, 0, 2, 1, 3], #[1, 3, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8869 in the degree row witness data. -/
noncomputable def m8869 : CheckedMaskMove where
  level := 3
  source := 461
  destination := 221
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8870 in the degree row witness data. -/
noncomputable def m8870 : CheckedMaskMove where
  level := 3
  source := 461
  destination := 221
  witness := ⟨#[1, 4, 3, 2, 0], #[4, 0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8871 in the degree row witness data. -/
noncomputable def m8871 : CheckedMaskMove where
  level := 3
  source := 481
  destination := 62
  witness := ⟨#[4, 0, 1, 2, 3], #[1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8872 in the degree row witness data. -/
noncomputable def m8872 : CheckedMaskMove where
  level := 3
  source := 481
  destination := 62
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8873 in the degree row witness data. -/
noncomputable def m8873 : CheckedMaskMove where
  level := 3
  source := 485
  destination := 221
  witness := ⟨#[4, 0, 2, 1, 3], #[1, 3, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8874 in the degree row witness data. -/
noncomputable def m8874 : CheckedMaskMove where
  level := 3
  source := 489
  destination := 221
  witness := ⟨#[4, 0, 2, 3, 1], #[1, 4, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8875 in the degree row witness data. -/
noncomputable def m8875 : CheckedMaskMove where
  level := 3
  source := 489
  destination := 221
  witness := ⟨#[4, 1, 3, 2, 0], #[4, 1, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8876 in the degree row witness data. -/
noncomputable def m8876 : CheckedMaskMove where
  level := 3
  source := 493
  destination := 254
  witness := ⟨#[2, 3, 4, 0, 1], #[3, 4, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8877 in the degree row witness data. -/
noncomputable def m8877 : CheckedMaskMove where
  level := 3
  source := 493
  destination := 254
  witness := ⟨#[2, 3, 4, 1, 0], #[4, 3, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8878 in the degree row witness data. -/
noncomputable def m8878 : CheckedMaskMove where
  level := 3
  source := 493
  destination := 254
  witness := ⟨#[3, 2, 4, 1, 0], #[4, 3, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8879 in the degree row witness data. -/
noncomputable def m8879 : CheckedMaskMove where
  level := 3
  source := 909
  destination := 187
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8880 in the degree row witness data. -/
noncomputable def m8880 : CheckedMaskMove where
  level := 3
  source := 909
  destination := 187
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8881 in the degree row witness data. -/
noncomputable def m8881 : CheckedMaskMove where
  level := 3
  source := 937
  destination := 221
  witness := ⟨#[2, 3, 4, 0, 1], #[3, 4, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8882 in the degree row witness data. -/
noncomputable def m8882 : CheckedMaskMove where
  level := 3
  source := 937
  destination := 221
  witness := ⟨#[3, 2, 4, 1, 0], #[4, 3, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8883 in the degree row witness data. -/
noncomputable def m8883 : CheckedMaskMove where
  level := 3
  source := 941
  destination := 223
  witness := ⟨#[1, 4, 3, 0, 2], #[3, 0, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8884 in the degree row witness data. -/
noncomputable def m8884 : CheckedMaskMove where
  level := 3
  source := 965
  destination := 221
  witness := ⟨#[2, 3, 4, 1, 0], #[4, 3, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8885 in the degree row witness data. -/
noncomputable def m8885 : CheckedMaskMove where
  level := 3
  source := 965
  destination := 221
  witness := ⟨#[3, 2, 4, 0, 1], #[3, 4, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8886 in the degree row witness data. -/
noncomputable def m8886 : CheckedMaskMove where
  level := 3
  source := 973
  destination := 223
  witness := ⟨#[1, 4, 3, 2, 0], #[4, 0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8887 in the degree row witness data. -/
noncomputable def m8887 : CheckedMaskMove where
  level := 3
  source := 973
  destination := 223
  witness := ⟨#[2, 3, 4, 1, 0], #[4, 3, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8888 in the degree row witness data. -/
noncomputable def m8888 : CheckedMaskMove where
  level := 3
  source := 993
  destination := 187
  witness := ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8889 in the degree row witness data. -/
noncomputable def m8889 : CheckedMaskMove where
  level := 3
  source := 993
  destination := 187
  witness := ⟨#[4, 0, 3, 2, 1], #[1, 4, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8890 in the degree row witness data. -/
noncomputable def m8890 : CheckedMaskMove where
  level := 3
  source := 997
  destination := 223
  witness := ⟨#[3, 2, 4, 0, 1], #[3, 4, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8891 in the degree row witness data. -/
noncomputable def m8891 : CheckedMaskMove where
  level := 3
  source := 997
  destination := 223
  witness := ⟨#[4, 1, 3, 0, 2], #[3, 1, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8892 in the degree row witness data. -/
noncomputable def m8892 : CheckedMaskMove where
  level := 3
  source := 1001
  destination := 223
  witness := ⟨#[3, 2, 4, 1, 0], #[4, 3, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8893 in the degree row witness data. -/
noncomputable def m8893 : CheckedMaskMove where
  level := 3
  source := 1001
  destination := 223
  witness := ⟨#[4, 1, 3, 2, 0], #[4, 1, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8894 in the degree row witness data. -/
noncomputable def m8894 : CheckedMaskMove where
  level := 3
  source := 1005
  destination := 255
  witness := ⟨#[2, 3, 4, 0, 1], #[3, 4, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8895 in the degree row witness data. -/
noncomputable def m8895 : CheckedMaskMove where
  level := 3
  source := 1005
  destination := 255
  witness := ⟨#[2, 3, 4, 1, 0], #[4, 3, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8896 in the degree row witness data. -/
noncomputable def m8896 : CheckedMaskMove where
  level := 3
  source := 1005
  destination := 255
  witness := ⟨#[3, 2, 4, 1, 0], #[4, 3, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8897 in the degree row witness data. -/
noncomputable def m8897 : CheckedMaskMove where
  level := 4
  source := 3981
  destination := 1916
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8898 in the degree row witness data. -/
noncomputable def m8898 : CheckedMaskMove where
  level := 4
  source := 3981
  destination := 1916
  witness := ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8899 in the degree row witness data. -/
noncomputable def m8899 : CheckedMaskMove where
  level := 4
  source := 4041
  destination := 958
  witness := ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8900 in the degree row witness data. -/
noncomputable def m8900 : CheckedMaskMove where
  level := 4
  source := 4041
  destination := 958
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8901 in the degree row witness data. -/
noncomputable def m8901 : CheckedMaskMove where
  level := 4
  source := 4045
  destination := 2014
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8902 in the degree row witness data. -/
noncomputable def m8902 : CheckedMaskMove where
  level := 4
  source := 4045
  destination := 2014
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8903 in the degree row witness data. -/
noncomputable def m8903 : CheckedMaskMove where
  level := 4
  source := 8077
  destination := 6010
  witness := ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8904 in the degree row witness data. -/
noncomputable def m8904 : CheckedMaskMove where
  level := 4
  source := 8077
  destination := 6010
  witness := ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8905 in the degree row witness data. -/
noncomputable def m8905 : CheckedMaskMove where
  level := 4
  source := 8137
  destination := 1917
  witness := ⟨#[5, 0, 2, 3, 1, 4], #[1, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8906 in the degree row witness data. -/
noncomputable def m8906 : CheckedMaskMove where
  level := 4
  source := 8141
  destination := 6014
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8907 in the degree row witness data. -/
noncomputable def m8907 : CheckedMaskMove where
  level := 4
  source := 8141
  destination := 6014
  witness := ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8908 in the degree row witness data. -/
noncomputable def m8908 : CheckedMaskMove where
  level := 4
  source := 12173
  destination := 7100
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8909 in the degree row witness data. -/
noncomputable def m8909 : CheckedMaskMove where
  level := 4
  source := 12173
  destination := 7100
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8910 in the degree row witness data. -/
noncomputable def m8910 : CheckedMaskMove where
  level := 4
  source := 12173
  destination := 7100
  witness := ⟨#[1, 2, 0, 4, 5, 3], #[2, 0, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8911 in the degree row witness data. -/
noncomputable def m8911 : CheckedMaskMove where
  level := 4
  source := 12173
  destination := 7100
  witness := ⟨#[2, 1, 0, 3, 5, 4], #[2, 1, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8912 in the degree row witness data. -/
noncomputable def m8912 : CheckedMaskMove where
  level := 4
  source := 12173
  destination := 7100
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8913 in the degree row witness data. -/
noncomputable def m8913 : CheckedMaskMove where
  level := 4
  source := 12173
  destination := 7100
  witness := ⟨#[4, 0, 2, 1, 3, 5], #[1, 3, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8914 in the degree row witness data. -/
noncomputable def m8914 : CheckedMaskMove where
  level := 4
  source := 12233
  destination := 5949
  witness := ⟨#[5, 0, 2, 3, 1, 4], #[1, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8915 in the degree row witness data. -/
noncomputable def m8915 : CheckedMaskMove where
  level := 4
  source := 12233
  destination := 5949
  witness := ⟨#[5, 0, 2, 4, 1, 3], #[1, 4, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8916 in the degree row witness data. -/
noncomputable def m8916 : CheckedMaskMove where
  level := 4
  source := 12237
  destination := 7101
  witness := ⟨#[4, 0, 2, 1, 3, 5], #[1, 3, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8917 in the degree row witness data. -/
noncomputable def m8917 : CheckedMaskMove where
  level := 4
  source := 12237
  destination := 7101
  witness := ⟨#[5, 1, 3, 0, 2, 4], #[3, 1, 4, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8918 in the degree row witness data. -/
noncomputable def m8918 : CheckedMaskMove where
  level := 4
  source := 16269
  destination := 7101
  witness := ⟨#[4, 3, 5, 1, 0, 2], #[4, 3, 5, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8919 in the degree row witness data. -/
noncomputable def m8919 : CheckedMaskMove where
  level := 4
  source := 16269
  destination := 7101
  witness := ⟨#[5, 2, 4, 0, 1, 3], #[3, 4, 1, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8920 in the degree row witness data. -/
noncomputable def m8920 : CheckedMaskMove where
  level := 4
  source := 16329
  destination := 6011
  witness := ⟨#[5, 0, 3, 2, 1, 4], #[1, 4, 3, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8921 in the degree row witness data. -/
noncomputable def m8921 : CheckedMaskMove where
  level := 4
  source := 16329
  destination := 6011
  witness := ⟨#[5, 1, 4, 2, 0, 3], #[4, 1, 3, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8922 in the degree row witness data. -/
noncomputable def m8922 : CheckedMaskMove where
  level := 4
  source := 16333
  destination := 7103
  witness := ⟨#[5, 1, 3, 0, 2, 4], #[3, 1, 4, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8923 in the degree row witness data. -/
noncomputable def m8923 : CheckedMaskMove where
  level := 4
  source := 16333
  destination := 7103
  witness := ⟨#[5, 2, 4, 0, 1, 3], #[3, 4, 1, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8924 in the degree row witness data. -/
noncomputable def m8924 : CheckedMaskMove where
  level := 4
  source := 17933
  destination := 693
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8925 in the degree row witness data. -/
noncomputable def m8925 : CheckedMaskMove where
  level := 4
  source := 17933
  destination := 693
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8926 in the degree row witness data. -/
noncomputable def m8926 : CheckedMaskMove where
  level := 4
  source := 17941
  destination := 700
  witness := ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8927 in the degree row witness data. -/
noncomputable def m8927 : CheckedMaskMove where
  level := 4
  source := 17941
  destination := 700
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8928 in the degree row witness data. -/
noncomputable def m8928 : CheckedMaskMove where
  level := 4
  source := 17949
  destination := 701
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8929 in the degree row witness data. -/
noncomputable def m8929 : CheckedMaskMove where
  level := 4
  source := 17993
  destination := 700
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8930 in the degree row witness data. -/
noncomputable def m8930 : CheckedMaskMove where
  level := 4
  source := 17993
  destination := 700
  witness := ⟨#[4, 1, 3, 2, 0, 5], #[4, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8931 in the degree row witness data. -/
noncomputable def m8931 : CheckedMaskMove where
  level := 4
  source := 17997
  destination := 762
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8932 in the degree row witness data. -/
noncomputable def m8932 : CheckedMaskMove where
  level := 4
  source := 18001
  destination := 1880
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8933 in the degree row witness data. -/
noncomputable def m8933 : CheckedMaskMove where
  level := 4
  source := 18001
  destination := 1880
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8934 in the degree row witness data. -/
noncomputable def m8934 : CheckedMaskMove where
  level := 4
  source := 18001
  destination := 1880
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8935 in the degree row witness data. -/
noncomputable def m8935 : CheckedMaskMove where
  level := 4
  source := 18001
  destination := 1880
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8936 in the degree row witness data. -/
noncomputable def m8936 : CheckedMaskMove where
  level := 4
  source := 18001
  destination := 1880
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8937 in the degree row witness data. -/
noncomputable def m8937 : CheckedMaskMove where
  level := 4
  source := 18001
  destination := 1880
  witness := ⟨#[2, 4, 5, 0, 1, 3], #[3, 4, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8938 in the degree row witness data. -/
noncomputable def m8938 : CheckedMaskMove where
  level := 4
  source := 18001
  destination := 1880
  witness := ⟨#[3, 1, 0, 5, 4, 2], #[2, 1, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8939 in the degree row witness data. -/
noncomputable def m8939 : CheckedMaskMove where
  level := 4
  source := 18001
  destination := 1880
  witness := ⟨#[4, 0, 1, 5, 3, 2], #[1, 2, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8940 in the degree row witness data. -/
noncomputable def m8940 : CheckedMaskMove where
  level := 4
  source := 18005
  destination := 1881
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8941 in the degree row witness data. -/
noncomputable def m8941 : CheckedMaskMove where
  level := 4
  source := 18005
  destination := 1881
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8942 in the degree row witness data. -/
noncomputable def m8942 : CheckedMaskMove where
  level := 4
  source := 18009
  destination := 1881
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8943 in the degree row witness data. -/
noncomputable def m8943 : CheckedMaskMove where
  level := 4
  source := 18009
  destination := 1881
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8944 in the degree row witness data. -/
noncomputable def m8944 : CheckedMaskMove where
  level := 4
  source := 18013
  destination := 1883
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8945 in the degree row witness data. -/
noncomputable def m8945 : CheckedMaskMove where
  level := 4
  source := 18013
  destination := 1883
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8946 in the degree row witness data. -/
noncomputable def m8946 : CheckedMaskMove where
  level := 4
  source := 18053
  destination := 700
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8947 in the degree row witness data. -/
noncomputable def m8947 : CheckedMaskMove where
  level := 4
  source := 18113
  destination := 693
  witness := ⟨#[5, 0, 2, 3, 1, 4], #[1, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8948 in the degree row witness data. -/
noncomputable def m8948 : CheckedMaskMove where
  level := 4
  source := 18117
  destination := 762
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8949 in the degree row witness data. -/
noncomputable def m8949 : CheckedMaskMove where
  level := 4
  source := 22029
  destination := 695
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8950 in the degree row witness data. -/
noncomputable def m8950 : CheckedMaskMove where
  level := 4
  source := 22037
  destination := 762
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8951 in the degree row witness data. -/
noncomputable def m8951 : CheckedMaskMove where
  level := 4
  source := 22045
  destination := 763
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8952 in the degree row witness data. -/
noncomputable def m8952 : CheckedMaskMove where
  level := 4
  source := 22089
  destination := 701
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8953 in the degree row witness data. -/
noncomputable def m8953 : CheckedMaskMove where
  level := 4
  source := 22093
  destination := 763
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8954 in the degree row witness data. -/
noncomputable def m8954 : CheckedMaskMove where
  level := 4
  source := 22097
  destination := 1881
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8955 in the degree row witness data. -/
noncomputable def m8955 : CheckedMaskMove where
  level := 4
  source := 22097
  destination := 1881
  witness := ⟨#[2, 4, 5, 0, 1, 3], #[3, 4, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8956 in the degree row witness data. -/
noncomputable def m8956 : CheckedMaskMove where
  level := 4
  source := 22101
  destination := 1883
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8957 in the degree row witness data. -/
noncomputable def m8957 : CheckedMaskMove where
  level := 4
  source := 22101
  destination := 1883
  witness := ⟨#[2, 4, 5, 0, 1, 3], #[3, 4, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8958 in the degree row witness data. -/
noncomputable def m8958 : CheckedMaskMove where
  level := 4
  source := 22105
  destination := 1883
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8959 in the degree row witness data. -/
noncomputable def m8959 : CheckedMaskMove where
  level := 4
  source := 22105
  destination := 1883
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8960 in the degree row witness data. -/
noncomputable def m8960 : CheckedMaskMove where
  level := 4
  source := 22109
  destination := 1915
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8961 in the degree row witness data. -/
noncomputable def m8961 : CheckedMaskMove where
  level := 4
  source := 22109
  destination := 1915
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8962 in the degree row witness data. -/
noncomputable def m8962 : CheckedMaskMove where
  level := 4
  source := 22109
  destination := 1915
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8963 in the degree row witness data. -/
noncomputable def m8963 : CheckedMaskMove where
  level := 4
  source := 22109
  destination := 1915
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8964 in the degree row witness data. -/
noncomputable def m8964 : CheckedMaskMove where
  level := 4
  source := 22149
  destination := 701
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8965 in the degree row witness data. -/
noncomputable def m8965 : CheckedMaskMove where
  level := 4
  source := 22209
  destination := 695
  witness := ⟨#[4, 1, 3, 2, 0, 5], #[4, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8966 in the degree row witness data. -/
noncomputable def m8966 : CheckedMaskMove where
  level := 4
  source := 22213
  destination := 763
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8967 in the degree row witness data. -/
noncomputable def m8967 : CheckedMaskMove where
  level := 4
  source := 26125
  destination := 954
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8968 in the degree row witness data. -/
noncomputable def m8968 : CheckedMaskMove where
  level := 4
  source := 26125
  destination := 954
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8969 in the degree row witness data. -/
noncomputable def m8969 : CheckedMaskMove where
  level := 4
  source := 26125
  destination := 954
  witness := ⟨#[2, 3, 5, 0, 1, 4], #[3, 4, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8970 in the degree row witness data. -/
noncomputable def m8970 : CheckedMaskMove where
  level := 4
  source := 26125
  destination := 954
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8971 in the degree row witness data. -/
noncomputable def m8971 : CheckedMaskMove where
  level := 4
  source := 26133
  destination := 1749
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8972 in the degree row witness data. -/
noncomputable def m8972 : CheckedMaskMove where
  level := 4
  source := 26133
  destination := 1749
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8973 in the degree row witness data. -/
noncomputable def m8973 : CheckedMaskMove where
  level := 4
  source := 26141
  destination := 1751
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8974 in the degree row witness data. -/
noncomputable def m8974 : CheckedMaskMove where
  level := 4
  source := 26141
  destination := 1751
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8975 in the degree row witness data. -/
noncomputable def m8975 : CheckedMaskMove where
  level := 4
  source := 26185
  destination := 956
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8976 in the degree row witness data. -/
noncomputable def m8976 : CheckedMaskMove where
  level := 4
  source := 26185
  destination := 956
  witness := ⟨#[2, 3, 5, 0, 1, 4], #[3, 4, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8977 in the degree row witness data. -/
noncomputable def m8977 : CheckedMaskMove where
  level := 4
  source := 26185
  destination := 956
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8978 in the degree row witness data. -/
noncomputable def m8978 : CheckedMaskMove where
  level := 4
  source := 26185
  destination := 956
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8979 in the degree row witness data. -/
noncomputable def m8979 : CheckedMaskMove where
  level := 4
  source := 26189
  destination := 958
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8980 in the degree row witness data. -/
noncomputable def m8980 : CheckedMaskMove where
  level := 4
  source := 26189
  destination := 958
  witness := ⟨#[2, 3, 5, 0, 1, 4], #[3, 4, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8981 in the degree row witness data. -/
noncomputable def m8981 : CheckedMaskMove where
  level := 4
  source := 26193
  destination := 1884
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8982 in the degree row witness data. -/
noncomputable def m8982 : CheckedMaskMove where
  level := 4
  source := 26193
  destination := 1884
  witness := ⟨#[2, 4, 5, 0, 1, 3], #[3, 4, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8983 in the degree row witness data. -/
noncomputable def m8983 : CheckedMaskMove where
  level := 4
  source := 26193
  destination := 1884
  witness := ⟨#[4, 2, 1, 3, 5, 0], #[5, 2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8984 in the degree row witness data. -/
noncomputable def m8984 : CheckedMaskMove where
  level := 4
  source := 26193
  destination := 1884
  witness := ⟨#[5, 1, 2, 3, 4, 0], #[5, 1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8985 in the degree row witness data. -/
noncomputable def m8985 : CheckedMaskMove where
  level := 4
  source := 26197
  destination := 1885
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8986 in the degree row witness data. -/
noncomputable def m8986 : CheckedMaskMove where
  level := 4
  source := 26201
  destination := 1916
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8987 in the degree row witness data. -/
noncomputable def m8987 : CheckedMaskMove where
  level := 4
  source := 26201
  destination := 1916
  witness := ⟨#[2, 4, 5, 0, 1, 3], #[3, 4, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8988 in the degree row witness data. -/
noncomputable def m8988 : CheckedMaskMove where
  level := 4
  source := 26205
  destination := 1917
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8989 in the degree row witness data. -/
noncomputable def m8989 : CheckedMaskMove where
  level := 4
  source := 26245
  destination := 956
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8990 in the degree row witness data. -/
noncomputable def m8990 : CheckedMaskMove where
  level := 4
  source := 26305
  destination := 954
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8991 in the degree row witness data. -/
noncomputable def m8991 : CheckedMaskMove where
  level := 4
  source := 26309
  destination := 958
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8992 in the degree row witness data. -/
noncomputable def m8992 : CheckedMaskMove where
  level := 4
  source := 30221
  destination := 955
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8993 in the degree row witness data. -/
noncomputable def m8993 : CheckedMaskMove where
  level := 4
  source := 30221
  destination := 955
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8994 in the degree row witness data. -/
noncomputable def m8994 : CheckedMaskMove where
  level := 4
  source := 30221
  destination := 955
  witness := ⟨#[2, 3, 5, 0, 1, 4], #[3, 4, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8995 in the degree row witness data. -/
noncomputable def m8995 : CheckedMaskMove where
  level := 4
  source := 30221
  destination := 955
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8996 in the degree row witness data. -/
noncomputable def m8996 : CheckedMaskMove where
  level := 4
  source := 30229
  destination := 1781
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8997 in the degree row witness data. -/
noncomputable def m8997 : CheckedMaskMove where
  level := 4
  source := 30237
  destination := 1783
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8998 in the degree row witness data. -/
noncomputable def m8998 : CheckedMaskMove where
  level := 4
  source := 30237
  destination := 1783
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8999 in the degree row witness data. -/
noncomputable def m8999 : CheckedMaskMove where
  level := 4
  source := 30281
  destination := 957
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9000 in the degree row witness data. -/
noncomputable def m9000 : CheckedMaskMove where
  level := 4
  source := 30281
  destination := 957
  witness := ⟨#[2, 3, 5, 0, 1, 4], #[3, 4, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9001 in the degree row witness data. -/
noncomputable def m9001 : CheckedMaskMove where
  level := 4
  source := 30281
  destination := 957
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9002 in the degree row witness data. -/
noncomputable def m9002 : CheckedMaskMove where
  level := 4
  source := 30281
  destination := 957
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9003 in the degree row witness data. -/
noncomputable def m9003 : CheckedMaskMove where
  level := 4
  source := 30285
  destination := 959
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9004 in the degree row witness data. -/
noncomputable def m9004 : CheckedMaskMove where
  level := 4
  source := 30285
  destination := 959
  witness := ⟨#[2, 3, 5, 0, 1, 4], #[3, 4, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9005 in the degree row witness data. -/
noncomputable def m9005 : CheckedMaskMove where
  level := 4
  source := 30289
  destination := 1885
  witness := ⟨#[2, 4, 5, 0, 1, 3], #[3, 4, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9006 in the degree row witness data. -/
noncomputable def m9006 : CheckedMaskMove where
  level := 4
  source := 30293
  destination := 1887
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9007 in the degree row witness data. -/
noncomputable def m9007 : CheckedMaskMove where
  level := 4
  source := 30293
  destination := 1887
  witness := ⟨#[2, 4, 5, 0, 1, 3], #[3, 4, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9008 in the degree row witness data. -/
noncomputable def m9008 : CheckedMaskMove where
  level := 4
  source := 30297
  destination := 1917
  witness := ⟨#[2, 4, 5, 0, 1, 3], #[3, 4, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9009 in the degree row witness data. -/
noncomputable def m9009 : CheckedMaskMove where
  level := 4
  source := 30301
  destination := 1919
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9010 in the degree row witness data. -/
noncomputable def m9010 : CheckedMaskMove where
  level := 4
  source := 30301
  destination := 1919
  witness := ⟨#[2, 4, 5, 0, 1, 3], #[3, 4, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9011 in the degree row witness data. -/
noncomputable def m9011 : CheckedMaskMove where
  level := 4
  source := 30341
  destination := 957
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9012 in the degree row witness data. -/
noncomputable def m9012 : CheckedMaskMove where
  level := 4
  source := 30401
  destination := 955
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9013 in the degree row witness data. -/
noncomputable def m9013 : CheckedMaskMove where
  level := 4
  source := 30405
  destination := 959
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9014 in the degree row witness data. -/
noncomputable def m9014 : CheckedMaskMove where
  level := 3
  source := 429
  destination := 221
  witness := ⟨#[1, 4, 3, 0, 2], #[3, 0, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9015 in the degree row witness data. -/
noncomputable def m9015 : CheckedMaskMove where
  level := 3
  source := 485
  destination := 221
  witness := ⟨#[4, 1, 3, 0, 2], #[3, 1, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9016 in the degree row witness data. -/
noncomputable def m9016 : CheckedMaskMove where
  level := 3
  source := 493
  destination := 254
  witness := ⟨#[3, 2, 4, 0, 1], #[3, 4, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9017 in the degree row witness data. -/
noncomputable def m9017 : CheckedMaskMove where
  level := 3
  source := 941
  destination := 223
  witness := ⟨#[2, 3, 4, 0, 1], #[3, 4, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9018 in the degree row witness data. -/
noncomputable def m9018 : CheckedMaskMove where
  level := 3
  source := 1005
  destination := 255
  witness := ⟨#[3, 2, 4, 0, 1], #[3, 4, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9019 in the degree row witness data. -/
noncomputable def m9019 : CheckedMaskMove where
  level := 4
  source := 3797
  destination := 1916
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9020 in the degree row witness data. -/
noncomputable def m9020 : CheckedMaskMove where
  level := 4
  source := 3797
  destination := 1916
  witness := ⟨#[2, 1, 0, 3, 5, 4], #[2, 1, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9021 in the degree row witness data. -/
noncomputable def m9021 : CheckedMaskMove where
  level := 4
  source := 4037
  destination := 958
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9022 in the degree row witness data. -/
noncomputable def m9022 : CheckedMaskMove where
  level := 4
  source := 11989
  destination := 6010
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9023 in the degree row witness data. -/
noncomputable def m9023 : CheckedMaskMove where
  level := 4
  source := 11989
  destination := 6010
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9024 in the degree row witness data. -/
noncomputable def m9024 : CheckedMaskMove where
  level := 4
  source := 12229
  destination := 1917
  witness := ⟨#[5, 0, 2, 1, 4, 3], #[1, 3, 2, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9025 in the degree row witness data. -/
noncomputable def m9025 : CheckedMaskMove where
  level := 4
  source := 20181
  destination := 7100
  witness := ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9026 in the degree row witness data. -/
noncomputable def m9026 : CheckedMaskMove where
  level := 4
  source := 20181
  destination := 7100
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9027 in the degree row witness data. -/
noncomputable def m9027 : CheckedMaskMove where
  level := 4
  source := 20181
  destination := 7100
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9028 in the degree row witness data. -/
noncomputable def m9028 : CheckedMaskMove where
  level := 4
  source := 20181
  destination := 7100
  witness := ⟨#[1, 5, 3, 2, 0, 4], #[4, 0, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9029 in the degree row witness data. -/
noncomputable def m9029 : CheckedMaskMove where
  level := 4
  source := 20181
  destination := 7100
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9030 in the degree row witness data. -/
noncomputable def m9030 : CheckedMaskMove where
  level := 4
  source := 20181
  destination := 7100
  witness := ⟨#[3, 0, 1, 4, 5, 2], #[1, 2, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9031 in the degree row witness data. -/
noncomputable def m9031 : CheckedMaskMove where
  level := 4
  source := 20181
  destination := 7100
  witness := ⟨#[4, 0, 2, 3, 5, 1], #[1, 5, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9032 in the degree row witness data. -/
noncomputable def m9032 : CheckedMaskMove where
  level := 4
  source := 20181
  destination := 7100
  witness := ⟨#[4, 3, 5, 0, 2, 1], #[3, 5, 4, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9033 in the degree row witness data. -/
noncomputable def m9033 : CheckedMaskMove where
  level := 4
  source := 20421
  destination := 5949
  witness := ⟨#[5, 0, 2, 1, 3, 4], #[1, 3, 2, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9034 in the degree row witness data. -/
noncomputable def m9034 : CheckedMaskMove where
  level := 4
  source := 22109
  destination := 1915
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9035 in the degree row witness data. -/
noncomputable def m9035 : CheckedMaskMove where
  level := 4
  source := 22109
  destination := 1915
  witness := ⟨#[2, 4, 5, 0, 1, 3], #[3, 4, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9036 in the degree row witness data. -/
noncomputable def m9036 : CheckedMaskMove where
  level := 4
  source := 28373
  destination := 7101
  witness := ⟨#[4, 3, 5, 0, 2, 1], #[3, 5, 4, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9037 in the degree row witness data. -/
noncomputable def m9037 : CheckedMaskMove where
  level := 4
  source := 28373
  destination := 7101
  witness := ⟨#[5, 2, 4, 1, 3, 0], #[5, 3, 1, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9038 in the degree row witness data. -/
noncomputable def m9038 : CheckedMaskMove where
  level := 4
  source := 28613
  destination := 6011
  witness := ⟨#[5, 0, 3, 1, 4, 2], #[1, 3, 5, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9039 in the degree row witness data. -/
noncomputable def m9039 : CheckedMaskMove where
  level := 4
  source := 28613
  destination := 6011
  witness := ⟨#[5, 1, 4, 0, 3, 2], #[3, 1, 5, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9040 in the degree row witness data. -/
noncomputable def m9040 : CheckedMaskMove where
  level := 5
  source := 32661
  destination := 8126
  witness := ⟨#[2, 0, 1, 3, 5, 4, 6], #[1, 2, 0, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9041 in the degree row witness data. -/
noncomputable def m9041 : CheckedMaskMove where
  level := 5
  source := 32661
  destination := 8126
  witness := ⟨#[2, 0, 1, 3, 6, 4, 5], #[1, 2, 0, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9042 in the degree row witness data. -/
noncomputable def m9042 : CheckedMaskMove where
  level := 5
  source := 32661
  destination := 8126
  witness := ⟨#[2, 0, 1, 4, 5, 3, 6], #[1, 2, 0, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9043 in the degree row witness data. -/
noncomputable def m9043 : CheckedMaskMove where
  level := 5
  source := 98197
  destination := 40702
  witness := ⟨#[4, 0, 1, 2, 5, 3, 6], #[1, 2, 3, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9044 in the degree row witness data. -/
noncomputable def m9044 : CheckedMaskMove where
  level := 5
  source := 98197
  destination := 40702
  witness := ⟨#[4, 0, 1, 2, 6, 3, 5], #[1, 2, 3, 5, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9045 in the degree row witness data. -/
noncomputable def m9045 : CheckedMaskMove where
  level := 5
  source := 98197
  destination := 40702
  witness := ⟨#[4, 0, 1, 3, 5, 2, 6], #[1, 2, 5, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9046 in the degree row witness data. -/
noncomputable def m9046 : CheckedMaskMove where
  level := 5
  source := 163733
  destination := 44926
  witness := ⟨#[3, 0, 1, 2, 6, 4, 5], #[1, 2, 3, 0, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9047 in the degree row witness data. -/
noncomputable def m9047 : CheckedMaskMove where
  level := 5
  source := 229269
  destination := 48894
  witness := ⟨#[4, 0, 1, 2, 6, 3, 5], #[1, 2, 3, 5, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9048 in the degree row witness data. -/
noncomputable def m9048 : CheckedMaskMove where
  level := 5
  source := 294805
  destination := 44926
  witness := ⟨#[3, 0, 1, 4, 5, 2, 6], #[1, 2, 5, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9049 in the degree row witness data. -/
noncomputable def m9049 : CheckedMaskMove where
  level := 5
  source := 360341
  destination := 48894
  witness := ⟨#[4, 0, 1, 3, 5, 2, 6], #[1, 2, 5, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9050 in the degree row witness data. -/
noncomputable def m9050 : CheckedMaskMove where
  level := 5
  source := 425877
  destination := 120574
  witness := ⟨#[4, 0, 1, 2, 5, 3, 6], #[1, 2, 3, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9051 in the degree row witness data. -/
noncomputable def m9051 : CheckedMaskMove where
  level := 5
  source := 425877
  destination := 120574
  witness := ⟨#[4, 0, 1, 3, 6, 2, 5], #[1, 2, 5, 3, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9052 in the degree row witness data. -/
noncomputable def m9052 : CheckedMaskMove where
  level := 5
  source := 491413
  destination := 122619
  witness := ⟨#[6, 0, 3, 1, 4, 2, 5], #[1, 3, 5, 2, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9053 in the degree row witness data. -/
noncomputable def m9053 : CheckedMaskMove where
  level := 5
  source := 491413
  destination := 122619
  witness := ⟨#[6, 0, 3, 2, 5, 1, 4], #[1, 5, 3, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9054 in the degree row witness data. -/
noncomputable def m9054 : CheckedMaskMove where
  level := 5
  source := 556949
  destination := 59326
  witness := ⟨#[2, 0, 1, 5, 3, 6, 4], #[1, 2, 0, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9055 in the degree row witness data. -/
noncomputable def m9055 : CheckedMaskMove where
  level := 5
  source := 556949
  destination := 59326
  witness := ⟨#[2, 0, 1, 5, 4, 6, 3], #[1, 2, 0, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9056 in the degree row witness data. -/
noncomputable def m9056 : CheckedMaskMove where
  level := 5
  source := 556949
  destination := 59326
  witness := ⟨#[2, 0, 1, 6, 3, 5, 4], #[1, 2, 0, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9057 in the degree row witness data. -/
noncomputable def m9057 : CheckedMaskMove where
  level := 5
  source := 622485
  destination := 378366
  witness := ⟨#[5, 0, 1, 3, 2, 4, 6], #[1, 2, 4, 3, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9058 in the degree row witness data. -/
noncomputable def m9058 : CheckedMaskMove where
  level := 5
  source := 622485
  destination := 378366
  witness := ⟨#[5, 0, 1, 3, 6, 4, 2], #[1, 2, 6, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9059 in the degree row witness data. -/
noncomputable def m9059 : CheckedMaskMove where
  level := 5
  source := 622485
  destination := 378366
  witness := ⟨#[5, 0, 1, 4, 2, 3, 6], #[1, 2, 4, 5, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9060 in the degree row witness data. -/
noncomputable def m9060 : CheckedMaskMove where
  level := 5
  source := 688021
  destination := 120702
  witness := ⟨#[3, 0, 1, 4, 6, 5, 2], #[1, 2, 6, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9061 in the degree row witness data. -/
noncomputable def m9061 : CheckedMaskMove where
  level := 5
  source := 753557
  destination := 380411
  witness := ⟨#[6, 0, 3, 1, 5, 2, 4], #[1, 3, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9062 in the degree row witness data. -/
noncomputable def m9062 : CheckedMaskMove where
  level := 5
  source := 819093
  destination := 120702
  witness := ⟨#[3, 0, 1, 5, 2, 4, 6], #[1, 2, 4, 0, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9063 in the degree row witness data. -/
noncomputable def m9063 : CheckedMaskMove where
  level := 5
  source := 884629
  destination := 380411
  witness := ⟨#[6, 0, 3, 2, 4, 1, 5], #[1, 5, 3, 2, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9064 in the degree row witness data. -/
noncomputable def m9064 : CheckedMaskMove where
  level := 5
  source := 950165
  destination := 384699
  witness := ⟨#[6, 0, 3, 1, 4, 2, 5], #[1, 3, 5, 2, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9065 in the degree row witness data. -/
noncomputable def m9065 : CheckedMaskMove where
  level := 5
  source := 950165
  destination := 384699
  witness := ⟨#[6, 0, 3, 2, 5, 1, 4], #[1, 5, 3, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9066 in the degree row witness data. -/
noncomputable def m9066 : CheckedMaskMove where
  level := 5
  source := 1015701
  destination := 384763
  witness := ⟨#[6, 0, 3, 1, 4, 2, 5], #[1, 3, 5, 2, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9067 in the degree row witness data. -/
noncomputable def m9067 : CheckedMaskMove where
  level := 5
  source := 1015701
  destination := 384763
  witness := ⟨#[6, 0, 3, 2, 5, 1, 4], #[1, 5, 3, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9068 in the degree row witness data. -/
noncomputable def m9068 : CheckedMaskMove where
  level := 5
  source := 1015701
  destination := 384763
  witness := ⟨#[6, 1, 4, 0, 3, 2, 5], #[3, 1, 5, 4, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9069 in the degree row witness data. -/
noncomputable def m9069 : CheckedMaskMove where
  level := 5
  source := 1015701
  destination := 384763
  witness := ⟨#[6, 1, 4, 2, 5, 0, 3], #[5, 1, 3, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9070 in the degree row witness data. -/
noncomputable def m9070 : CheckedMaskMove where
  level := 5
  source := 1015701
  destination := 384763
  witness := ⟨#[6, 2, 5, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9071 in the degree row witness data. -/
noncomputable def m9071 : CheckedMaskMove where
  level := 5
  source := 1015701
  destination := 384763
  witness := ⟨#[6, 2, 5, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9072 in the degree row witness data. -/
noncomputable def m9072 : CheckedMaskMove where
  level := 5
  source := 1063317
  destination := 43892
  witness := ⟨#[5, 1, 3, 2, 4, 0, 6], #[5, 1, 3, 2, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9073 in the degree row witness data. -/
noncomputable def m9073 : CheckedMaskMove where
  level := 5
  source := 1063333
  destination := 44472
  witness := ⟨#[3, 1, 0, 4, 6, 5, 2], #[2, 1, 6, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9074 in the degree row witness data. -/
noncomputable def m9074 : CheckedMaskMove where
  level := 5
  source := 1063349
  destination := 48756
  witness := ⟨#[2, 1, 0, 5, 6, 3, 4], #[2, 1, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9075 in the degree row witness data. -/
noncomputable def m9075 : CheckedMaskMove where
  level := 5
  source := 1063813
  destination := 42222
  witness := ⟨#[4, 0, 1, 3, 6, 2, 5], #[1, 2, 5, 3, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9076 in the degree row witness data. -/
noncomputable def m9076 : CheckedMaskMove where
  level := 5
  source := 1128853
  destination := 43894
  witness := ⟨#[5, 1, 3, 2, 4, 0, 6], #[5, 1, 3, 2, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9077 in the degree row witness data. -/
noncomputable def m9077 : CheckedMaskMove where
  level := 5
  source := 1128869
  destination := 111980
  witness := ⟨#[0, 3, 2, 4, 5, 1, 6], #[0, 5, 2, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9078 in the degree row witness data. -/
noncomputable def m9078 : CheckedMaskMove where
  level := 5
  source := 1128869
  destination := 111980
  witness := ⟨#[1, 2, 3, 4, 5, 0, 6], #[5, 0, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9079 in the degree row witness data. -/
noncomputable def m9079 : CheckedMaskMove where
  level := 5
  source := 1128869
  destination := 111980
  witness := ⟨#[2, 1, 0, 4, 6, 3, 5], #[2, 1, 0, 5, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9080 in the degree row witness data. -/
noncomputable def m9080 : CheckedMaskMove where
  level := 5
  source := 1128869
  destination := 111980
  witness := ⟨#[3, 0, 1, 4, 6, 2, 5], #[1, 2, 5, 0, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9081 in the degree row witness data. -/
noncomputable def m9081 : CheckedMaskMove where
  level := 5
  source := 1128885
  destination := 111981
  witness := ⟨#[0, 3, 2, 4, 5, 1, 6], #[0, 5, 2, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9082 in the degree row witness data. -/
noncomputable def m9082 : CheckedMaskMove where
  level := 5
  source := 1128885
  destination := 111981
  witness := ⟨#[1, 2, 3, 4, 5, 0, 6], #[5, 0, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9083 in the degree row witness data. -/
noncomputable def m9083 : CheckedMaskMove where
  level := 5
  source := 1129349
  destination := 43879
  witness := ⟨#[5, 1, 3, 2, 4, 0, 6], #[5, 1, 3, 2, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9084 in the degree row witness data. -/
noncomputable def m9084 : CheckedMaskMove where
  level := 5
  source := 1194389
  destination := 44858
  witness := ⟨#[5, 2, 4, 0, 3, 1, 6], #[3, 5, 1, 4, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9085 in the degree row witness data. -/
noncomputable def m9085 : CheckedMaskMove where
  level := 5
  source := 1194405
  destination := 48564
  witness := ⟨#[4, 1, 0, 3, 6, 5, 2], #[2, 1, 6, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9086 in the degree row witness data. -/
noncomputable def m9086 : CheckedMaskMove where
  level := 5
  source := 1194405
  destination := 48564
  witness := ⟨#[4, 2, 0, 3, 5, 6, 1], #[2, 6, 1, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9087 in the degree row witness data. -/
noncomputable def m9087 : CheckedMaskMove where
  level := 5
  source := 1194421
  destination := 114040
  witness := ⟨#[2, 1, 0, 4, 6, 5, 3], #[2, 1, 0, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9088 in the degree row witness data. -/
noncomputable def m9088 : CheckedMaskMove where
  level := 5
  source := 1194885
  destination := 44405
  witness := ⟨#[6, 0, 2, 1, 5, 3, 4], #[1, 3, 2, 5, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9089 in the degree row witness data. -/
noncomputable def m9089 : CheckedMaskMove where
  level := 5
  source := 1194885
  destination := 44405
  witness := ⟨#[6, 1, 3, 0, 4, 2, 5], #[3, 1, 5, 2, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9090 in the degree row witness data. -/
noncomputable def m9090 : CheckedMaskMove where
  level := 5
  source := 1259925
  destination := 44859
  witness := ⟨#[5, 2, 4, 0, 3, 1, 6], #[3, 5, 1, 4, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9091 in the degree row witness data. -/
noncomputable def m9091 : CheckedMaskMove where
  level := 5
  source := 1259941
  destination := 114034
  witness := ⟨#[4, 1, 0, 2, 6, 5, 3], #[2, 1, 3, 6, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9092 in the degree row witness data. -/
noncomputable def m9092 : CheckedMaskMove where
  level := 5
  source := 1259941
  destination := 114034
  witness := ⟨#[5, 0, 1, 2, 6, 4, 3], #[1, 2, 3, 6, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9093 in the degree row witness data. -/
noncomputable def m9093 : CheckedMaskMove where
  level := 5
  source := 1259957
  destination := 120443
  witness := ⟨#[1, 5, 4, 0, 3, 2, 6], #[3, 0, 5, 4, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9094 in the degree row witness data. -/
noncomputable def m9094 : CheckedMaskMove where
  level := 5
  source := 1259957
  destination := 120443
  witness := ⟨#[2, 4, 5, 0, 3, 1, 6], #[3, 5, 0, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9095 in the degree row witness data. -/
noncomputable def m9095 : CheckedMaskMove where
  level := 5
  source := 1260421
  destination := 44407
  witness := ⟨#[6, 1, 3, 0, 4, 2, 5], #[3, 1, 5, 2, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9096 in the degree row witness data. -/
noncomputable def m9096 : CheckedMaskMove where
  level := 5
  source := 1325461
  destination := 43900
  witness := ⟨#[5, 1, 3, 2, 4, 0, 6], #[5, 1, 3, 2, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9097 in the degree row witness data. -/
noncomputable def m9097 : CheckedMaskMove where
  level := 5
  source := 1325461
  destination := 43900
  witness := ⟨#[5, 2, 4, 1, 3, 0, 6], #[5, 3, 1, 4, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9098 in the degree row witness data. -/
noncomputable def m9098 : CheckedMaskMove where
  level := 5
  source := 1325477
  destination := 111988
  witness := ⟨#[0, 3, 2, 5, 4, 1, 6], #[0, 5, 2, 1, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9099 in the degree row witness data. -/
noncomputable def m9099 : CheckedMaskMove where
  level := 5
  source := 1325477
  destination := 111988
  witness := ⟨#[0, 5, 4, 3, 2, 1, 6], #[0, 5, 4, 3, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9100 in the degree row witness data. -/
noncomputable def m9100 : CheckedMaskMove where
  level := 5
  source := 1325477
  destination := 111988
  witness := ⟨#[1, 2, 3, 4, 5, 0, 6], #[5, 0, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9101 in the degree row witness data. -/
noncomputable def m9101 : CheckedMaskMove where
  level := 5
  source := 1325477
  destination := 111988
  witness := ⟨#[1, 4, 5, 2, 3, 0, 6], #[5, 0, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9102 in the degree row witness data. -/
noncomputable def m9102 : CheckedMaskMove where
  level := 5
  source := 1325493
  destination := 111989
  witness := ⟨#[0, 3, 2, 5, 4, 1, 6], #[0, 5, 2, 1, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9103 in the degree row witness data. -/
noncomputable def m9103 : CheckedMaskMove where
  level := 5
  source := 1325493
  destination := 111989
  witness := ⟨#[0, 5, 4, 3, 2, 1, 6], #[0, 5, 4, 3, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9104 in the degree row witness data. -/
noncomputable def m9104 : CheckedMaskMove where
  level := 5
  source := 1325493
  destination := 111989
  witness := ⟨#[1, 2, 3, 4, 5, 0, 6], #[5, 0, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9105 in the degree row witness data. -/
noncomputable def m9105 : CheckedMaskMove where
  level := 5
  source := 1325493
  destination := 111989
  witness := ⟨#[1, 4, 5, 2, 3, 0, 6], #[5, 0, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9106 in the degree row witness data. -/
noncomputable def m9106 : CheckedMaskMove where
  level := 5
  source := 1325957
  destination := 43885
  witness := ⟨#[5, 1, 3, 2, 4, 0, 6], #[5, 1, 3, 2, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9107 in the degree row witness data. -/
noncomputable def m9107 : CheckedMaskMove where
  level := 5
  source := 1390997
  destination := 43901
  witness := ⟨#[5, 2, 4, 1, 3, 0, 6], #[5, 3, 1, 4, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9108 in the degree row witness data. -/
noncomputable def m9108 : CheckedMaskMove where
  level := 5
  source := 1391013
  destination := 111990
  witness := ⟨#[1, 4, 5, 2, 3, 0, 6], #[5, 0, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9109 in the degree row witness data. -/
noncomputable def m9109 : CheckedMaskMove where
  level := 5
  source := 1391029
  destination := 111991
  witness := ⟨#[1, 4, 5, 2, 3, 0, 6], #[5, 0, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9110 in the degree row witness data. -/
noncomputable def m9110 : CheckedMaskMove where
  level := 5
  source := 1391493
  destination := 43887
  witness := ⟨#[5, 1, 3, 2, 4, 0, 6], #[5, 1, 3, 2, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9111 in the degree row witness data. -/
noncomputable def m9111 : CheckedMaskMove where
  level := 5
  source := 1391493
  destination := 43887
  witness := ⟨#[5, 2, 4, 1, 3, 0, 6], #[5, 3, 1, 4, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9112 in the degree row witness data. -/
noncomputable def m9112 : CheckedMaskMove where
  level := 5
  source := 1456533
  destination := 44924
  witness := ⟨#[4, 3, 5, 0, 2, 1, 6], #[3, 5, 4, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9113 in the degree row witness data. -/
noncomputable def m9113 : CheckedMaskMove where
  level := 5
  source := 1456533
  destination := 44924
  witness := ⟨#[5, 2, 4, 1, 3, 0, 6], #[5, 3, 1, 4, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9114 in the degree row witness data. -/
noncomputable def m9114 : CheckedMaskMove where
  level := 5
  source := 1456549
  destination := 120444
  witness := ⟨#[3, 4, 6, 0, 2, 1, 5], #[3, 5, 4, 0, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9115 in the degree row witness data. -/
noncomputable def m9115 : CheckedMaskMove where
  level := 5
  source := 1456549
  destination := 120444
  witness := ⟨#[3, 5, 6, 0, 1, 2, 4], #[3, 4, 5, 0, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9116 in the degree row witness data. -/
noncomputable def m9116 : CheckedMaskMove where
  level := 5
  source := 1456565
  destination := 120570
  witness := ⟨#[2, 4, 5, 0, 3, 1, 6], #[3, 5, 0, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9117 in the degree row witness data. -/
noncomputable def m9117 : CheckedMaskMove where
  level := 5
  source := 1457029
  destination := 44538
  witness := ⟨#[5, 2, 4, 0, 3, 1, 6], #[3, 5, 1, 4, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9118 in the degree row witness data. -/
noncomputable def m9118 : CheckedMaskMove where
  level := 5
  source := 1522069
  destination := 44925
  witness := ⟨#[4, 3, 5, 0, 2, 1, 6], #[3, 5, 4, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9119 in the degree row witness data. -/
noncomputable def m9119 : CheckedMaskMove where
  level := 5
  source := 1522069
  destination := 44925
  witness := ⟨#[5, 2, 4, 1, 3, 0, 6], #[5, 3, 1, 4, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9120 in the degree row witness data. -/
noncomputable def m9120 : CheckedMaskMove where
  level := 5
  source := 1522085
  destination := 120445
  witness := ⟨#[3, 4, 6, 0, 2, 1, 5], #[3, 5, 4, 0, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9121 in the degree row witness data. -/
noncomputable def m9121 : CheckedMaskMove where
  level := 5
  source := 1522101
  destination := 120571
  witness := ⟨#[2, 4, 5, 0, 3, 1, 6], #[3, 5, 0, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9122 in the degree row witness data. -/
noncomputable def m9122 : CheckedMaskMove where
  level := 5
  source := 1522565
  destination := 44539
  witness := ⟨#[5, 2, 4, 0, 3, 1, 6], #[3, 5, 1, 4, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9123 in the degree row witness data. -/
noncomputable def m9123 : CheckedMaskMove where
  level := 5
  source := 1587605
  destination := 48824
  witness := ⟨#[3, 4, 5, 2, 0, 1, 6], #[4, 5, 3, 0, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9124 in the degree row witness data. -/
noncomputable def m9124 : CheckedMaskMove where
  level := 5
  source := 1587605
  destination := 48824
  witness := ⟨#[4, 3, 5, 2, 1, 0, 6], #[5, 4, 3, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9125 in the degree row witness data. -/
noncomputable def m9125 : CheckedMaskMove where
  level := 5
  source := 1587621
  destination := 48824
  witness := ⟨#[3, 2, 0, 4, 5, 6, 1], #[2, 6, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9126 in the degree row witness data. -/
noncomputable def m9126 : CheckedMaskMove where
  level := 5
  source := 1587621
  destination := 48824
  witness := ⟨#[4, 2, 1, 3, 5, 6, 0], #[6, 2, 1, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9127 in the degree row witness data. -/
noncomputable def m9127 : CheckedMaskMove where
  level := 5
  source := 1587637
  destination := 120568
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9128 in the degree row witness data. -/
noncomputable def m9128 : CheckedMaskMove where
  level := 5
  source := 1587637
  destination := 120568
  witness := ⟨#[1, 3, 0, 5, 4, 6, 2], #[2, 0, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9129 in the degree row witness data. -/
noncomputable def m9129 : CheckedMaskMove where
  level := 5
  source := 1587637
  destination := 120568
  witness := ⟨#[1, 5, 4, 3, 0, 2, 6], #[4, 0, 5, 3, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9130 in the degree row witness data. -/
noncomputable def m9130 : CheckedMaskMove where
  level := 5
  source := 1587637
  destination := 120568
  witness := ⟨#[1, 6, 4, 2, 0, 3, 5], #[4, 0, 3, 5, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9131 in the degree row witness data. -/
noncomputable def m9131 : CheckedMaskMove where
  level := 5
  source := 1588101
  destination := 48820
  witness := ⟨#[4, 3, 5, 2, 0, 1, 6], #[4, 5, 3, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9132 in the degree row witness data. -/
noncomputable def m9132 : CheckedMaskMove where
  level := 5
  source := 1653141
  destination := 48826
  witness := ⟨#[4, 3, 5, 2, 1, 0, 6], #[5, 4, 3, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9133 in the degree row witness data. -/
noncomputable def m9133 : CheckedMaskMove where
  level := 5
  source := 1653157
  destination := 120568
  witness := ⟨#[2, 6, 5, 1, 0, 3, 4], #[4, 3, 0, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9134 in the degree row witness data. -/
noncomputable def m9134 : CheckedMaskMove where
  level := 5
  source := 1653157
  destination := 120568
  witness := ⟨#[3, 5, 6, 1, 0, 2, 4], #[4, 3, 5, 0, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9135 in the degree row witness data. -/
noncomputable def m9135 : CheckedMaskMove where
  level := 5
  source := 1653157
  destination := 120568
  witness := ⟨#[5, 3, 2, 1, 4, 6, 0], #[6, 3, 2, 1, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9136 in the degree row witness data. -/
noncomputable def m9136 : CheckedMaskMove where
  level := 5
  source := 1653157
  destination := 120568
  witness := ⟨#[6, 2, 3, 1, 4, 5, 0], #[6, 3, 1, 2, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9137 in the degree row witness data. -/
noncomputable def m9137 : CheckedMaskMove where
  level := 5
  source := 1653173
  destination := 122616
  witness := ⟨#[1, 5, 4, 3, 0, 2, 6], #[4, 0, 5, 3, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9138 in the degree row witness data. -/
noncomputable def m9138 : CheckedMaskMove where
  level := 5
  source := 1653173
  destination := 122616
  witness := ⟨#[1, 6, 4, 2, 0, 3, 5], #[4, 0, 3, 5, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9139 in the degree row witness data. -/
noncomputable def m9139 : CheckedMaskMove where
  level := 5
  source := 1653173
  destination := 122616
  witness := ⟨#[2, 4, 5, 3, 0, 1, 6], #[4, 5, 0, 3, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9140 in the degree row witness data. -/
noncomputable def m9140 : CheckedMaskMove where
  level := 5
  source := 1653173
  destination := 122616
  witness := ⟨#[2, 6, 5, 1, 0, 3, 4], #[4, 3, 0, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9141 in the degree row witness data. -/
noncomputable def m9141 : CheckedMaskMove where
  level := 5
  source := 1653173
  destination := 122616
  witness := ⟨#[3, 4, 6, 2, 0, 1, 5], #[4, 5, 3, 0, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9142 in the degree row witness data. -/
noncomputable def m9142 : CheckedMaskMove where
  level := 5
  source := 1653173
  destination := 122616
  witness := ⟨#[3, 5, 6, 1, 0, 2, 4], #[4, 3, 5, 0, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9143 in the degree row witness data. -/
noncomputable def m9143 : CheckedMaskMove where
  level := 5
  source := 1653637
  destination := 48822
  witness := ⟨#[4, 3, 5, 2, 1, 0, 6], #[5, 4, 3, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9144 in the degree row witness data. -/
noncomputable def m9144 : CheckedMaskMove where
  level := 5
  source := 1718677
  destination := 61244
  witness := ⟨#[3, 4, 5, 0, 1, 2, 6], #[3, 4, 5, 0, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9145 in the degree row witness data. -/
noncomputable def m9145 : CheckedMaskMove where
  level := 5
  source := 1718677
  destination := 61244
  witness := ⟨#[3, 4, 6, 0, 1, 2, 5], #[3, 4, 5, 0, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9146 in the degree row witness data. -/
noncomputable def m9146 : CheckedMaskMove where
  level := 5
  source := 1718677
  destination := 61244
  witness := ⟨#[4, 3, 5, 0, 2, 1, 6], #[3, 5, 4, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9147 in the degree row witness data. -/
noncomputable def m9147 : CheckedMaskMove where
  level := 5
  source := 1718677
  destination := 61244
  witness := ⟨#[4, 3, 6, 0, 2, 1, 5], #[3, 5, 4, 1, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9148 in the degree row witness data. -/
noncomputable def m9148 : CheckedMaskMove where
  level := 5
  source := 1718693
  destination := 48828
  witness := ⟨#[4, 2, 1, 3, 5, 6, 0], #[6, 2, 1, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9149 in the degree row witness data. -/
noncomputable def m9149 : CheckedMaskMove where
  level := 5
  source := 1718709
  destination := 122682
  witness := ⟨#[2, 3, 1, 4, 5, 6, 0], #[6, 2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9150 in the degree row witness data. -/
noncomputable def m9150 : CheckedMaskMove where
  level := 5
  source := 1718709
  destination := 122682
  witness := ⟨#[2, 6, 5, 0, 1, 3, 4], #[3, 4, 0, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9151 in the degree row witness data. -/
noncomputable def m9151 : CheckedMaskMove where
  level := 5
  source := 1719173
  destination := 61116
  witness := ⟨#[4, 0, 1, 3, 5, 6, 2], #[1, 2, 6, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9152 in the degree row witness data. -/
noncomputable def m9152 : CheckedMaskMove where
  level := 5
  source := 1719173
  destination := 61116
  witness := ⟨#[4, 3, 5, 0, 1, 2, 6], #[3, 4, 5, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9153 in the degree row witness data. -/
noncomputable def m9153 : CheckedMaskMove where
  level := 5
  source := 1784213
  destination := 61245
  witness := ⟨#[4, 3, 5, 0, 2, 1, 6], #[3, 5, 4, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9154 in the degree row witness data. -/
noncomputable def m9154 : CheckedMaskMove where
  level := 5
  source := 1784213
  destination := 61245
  witness := ⟨#[4, 3, 6, 0, 2, 1, 5], #[3, 5, 4, 1, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9155 in the degree row witness data. -/
noncomputable def m9155 : CheckedMaskMove where
  level := 5
  source := 1784229
  destination := 120569
  witness := ⟨#[5, 3, 2, 1, 4, 6, 0], #[6, 3, 2, 1, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9156 in the degree row witness data. -/
noncomputable def m9156 : CheckedMaskMove where
  level := 5
  source := 1784229
  destination := 120569
  witness := ⟨#[6, 2, 3, 1, 4, 5, 0], #[6, 3, 1, 2, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9157 in the degree row witness data. -/
noncomputable def m9157 : CheckedMaskMove where
  level := 5
  source := 1784245
  destination := 122686
  witness := ⟨#[2, 6, 5, 0, 1, 3, 4], #[3, 4, 0, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9158 in the degree row witness data. -/
noncomputable def m9158 : CheckedMaskMove where
  level := 5
  source := 1784245
  destination := 122686
  witness := ⟨#[3, 5, 6, 0, 1, 2, 4], #[3, 4, 5, 0, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9159 in the degree row witness data. -/
noncomputable def m9159 : CheckedMaskMove where
  level := 5
  source := 1784709
  destination := 61117
  witness := ⟨#[4, 3, 5, 0, 2, 1, 6], #[3, 5, 4, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9160 in the degree row witness data. -/
noncomputable def m9160 : CheckedMaskMove where
  level := 5
  source := 1849749
  destination := 48825
  witness := ⟨#[3, 4, 5, 2, 0, 1, 6], #[4, 5, 3, 0, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9161 in the degree row witness data. -/
noncomputable def m9161 : CheckedMaskMove where
  level := 5
  source := 1849749
  destination := 48825
  witness := ⟨#[4, 3, 5, 2, 1, 0, 6], #[5, 4, 3, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9162 in the degree row witness data. -/
noncomputable def m9162 : CheckedMaskMove where
  level := 5
  source := 1849765
  destination := 120444
  witness := ⟨#[1, 6, 4, 2, 0, 3, 5], #[4, 0, 3, 5, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9163 in the degree row witness data. -/
noncomputable def m9163 : CheckedMaskMove where
  level := 5
  source := 1849765
  destination := 120444
  witness := ⟨#[2, 6, 5, 1, 0, 3, 4], #[4, 3, 0, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9164 in the degree row witness data. -/
noncomputable def m9164 : CheckedMaskMove where
  level := 5
  source := 1849781
  destination := 120570
  witness := ⟨#[1, 5, 4, 3, 0, 2, 6], #[4, 0, 5, 3, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9165 in the degree row witness data. -/
noncomputable def m9165 : CheckedMaskMove where
  level := 5
  source := 1850245
  destination := 48821
  witness := ⟨#[4, 3, 5, 2, 0, 1, 6], #[4, 5, 3, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9166 in the degree row witness data. -/
noncomputable def m9166 : CheckedMaskMove where
  level := 5
  source := 1915285
  destination := 48827
  witness := ⟨#[4, 3, 5, 2, 1, 0, 6], #[5, 4, 3, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9167 in the degree row witness data. -/
noncomputable def m9167 : CheckedMaskMove where
  level := 5
  source := 1915301
  destination := 120570
  witness := ⟨#[3, 5, 6, 1, 0, 2, 4], #[4, 3, 5, 0, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9168 in the degree row witness data. -/
noncomputable def m9168 : CheckedMaskMove where
  level := 5
  source := 1915317
  destination := 122617
  witness := ⟨#[2, 4, 5, 3, 0, 1, 6], #[4, 5, 0, 3, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9169 in the degree row witness data. -/
noncomputable def m9169 : CheckedMaskMove where
  level := 5
  source := 1915317
  destination := 122617
  witness := ⟨#[3, 4, 6, 2, 0, 1, 5], #[4, 5, 3, 0, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9170 in the degree row witness data. -/
noncomputable def m9170 : CheckedMaskMove where
  level := 5
  source := 1915781
  destination := 48823
  witness := ⟨#[4, 3, 5, 2, 1, 0, 6], #[5, 4, 3, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9171 in the degree row witness data. -/
noncomputable def m9171 : CheckedMaskMove where
  level := 5
  source := 1980821
  destination := 61308
  witness := ⟨#[3, 4, 5, 0, 1, 2, 6], #[3, 4, 5, 0, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9172 in the degree row witness data. -/
noncomputable def m9172 : CheckedMaskMove where
  level := 5
  source := 1980821
  destination := 61308
  witness := ⟨#[3, 4, 6, 0, 1, 2, 5], #[3, 4, 5, 0, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9173 in the degree row witness data. -/
noncomputable def m9173 : CheckedMaskMove where
  level := 5
  source := 1980821
  destination := 61308
  witness := ⟨#[4, 3, 5, 0, 2, 1, 6], #[3, 5, 4, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9174 in the degree row witness data. -/
noncomputable def m9174 : CheckedMaskMove where
  level := 5
  source := 1980821
  destination := 61308
  witness := ⟨#[4, 3, 6, 0, 2, 1, 5], #[3, 5, 4, 1, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9175 in the degree row witness data. -/
noncomputable def m9175 : CheckedMaskMove where
  level := 5
  source := 1980837
  destination := 120700
  witness := ⟨#[2, 6, 5, 1, 0, 3, 4], #[4, 3, 0, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9176 in the degree row witness data. -/
noncomputable def m9176 : CheckedMaskMove where
  level := 5
  source := 1980837
  destination := 120700
  witness := ⟨#[3, 5, 6, 0, 1, 2, 4], #[3, 4, 5, 0, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9177 in the degree row witness data. -/
noncomputable def m9177 : CheckedMaskMove where
  level := 5
  source := 1980853
  destination := 122748
  witness := ⟨#[2, 6, 5, 1, 0, 3, 4], #[4, 3, 0, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9178 in the degree row witness data. -/
noncomputable def m9178 : CheckedMaskMove where
  level := 5
  source := 1980853
  destination := 122748
  witness := ⟨#[3, 5, 6, 0, 1, 2, 4], #[3, 4, 5, 0, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9179 in the degree row witness data. -/
noncomputable def m9179 : CheckedMaskMove where
  level := 5
  source := 1981317
  destination := 61180
  witness := ⟨#[4, 3, 5, 0, 1, 2, 6], #[3, 4, 5, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9180 in the degree row witness data. -/
noncomputable def m9180 : CheckedMaskMove where
  level := 5
  source := 2046357
  destination := 61309
  witness := ⟨#[4, 3, 5, 0, 2, 1, 6], #[3, 5, 4, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9181 in the degree row witness data. -/
noncomputable def m9181 : CheckedMaskMove where
  level := 5
  source := 2046357
  destination := 61309
  witness := ⟨#[4, 3, 6, 0, 2, 1, 5], #[3, 5, 4, 1, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9182 in the degree row witness data. -/
noncomputable def m9182 : CheckedMaskMove where
  level := 5
  source := 2046373
  destination := 120702
  witness := ⟨#[3, 5, 6, 0, 1, 2, 4], #[3, 4, 5, 0, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9183 in the degree row witness data. -/
noncomputable def m9183 : CheckedMaskMove where
  level := 5
  source := 2046389
  destination := 122750
  witness := ⟨#[3, 5, 6, 0, 1, 2, 4], #[3, 4, 5, 0, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9184 in the degree row witness data. -/
noncomputable def m9184 : CheckedMaskMove where
  level := 5
  source := 2046853
  destination := 61181
  witness := ⟨#[4, 3, 5, 0, 2, 1, 6], #[3, 5, 4, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9185 in the degree row witness data. -/
noncomputable def m9185 : CheckedMaskMove where
  level := 4
  source := 6677
  destination := 693
  witness := ⟨#[0, 5, 2, 1, 4, 3], #[0, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9186 in the degree row witness data. -/
noncomputable def m9186 : CheckedMaskMove where
  level := 4
  source := 6917
  destination := 700
  witness := ⟨#[3, 2, 4, 0, 5, 1], #[3, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9187 in the degree row witness data. -/
noncomputable def m9187 : CheckedMaskMove where
  level := 4
  source := 6917
  destination := 700
  witness := ⟨#[4, 1, 3, 0, 5, 2], #[3, 1, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9188 in the degree row witness data. -/
noncomputable def m9188 : CheckedMaskMove where
  level := 4
  source := 6921
  destination := 1880
  witness := ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9189 in the degree row witness data. -/
noncomputable def m9189 : CheckedMaskMove where
  level := 4
  source := 14869
  destination := 695
  witness := ⟨#[1, 4, 3, 0, 5, 2], #[3, 0, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9190 in the degree row witness data. -/
noncomputable def m9190 : CheckedMaskMove where
  level := 4
  source := 15109
  destination := 701
  witness := ⟨#[3, 2, 4, 0, 5, 1], #[3, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9191 in the degree row witness data. -/
noncomputable def m9191 : CheckedMaskMove where
  level := 4
  source := 15113
  destination := 1881
  witness := ⟨#[2, 3, 5, 0, 4, 1], #[3, 5, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9192 in the degree row witness data. -/
noncomputable def m9192 : CheckedMaskMove where
  level := 4
  source := 23061
  destination := 954
  witness := ⟨#[2, 3, 4, 0, 5, 1], #[3, 5, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9193 in the degree row witness data. -/
noncomputable def m9193 : CheckedMaskMove where
  level := 4
  source := 23061
  destination := 954
  witness := ⟨#[2, 3, 4, 1, 5, 0], #[5, 3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9194 in the degree row witness data. -/
noncomputable def m9194 : CheckedMaskMove where
  level := 4
  source := 23301
  destination := 956
  witness := ⟨#[3, 2, 4, 0, 5, 1], #[3, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9195 in the degree row witness data. -/
noncomputable def m9195 : CheckedMaskMove where
  level := 4
  source := 23301
  destination := 956
  witness := ⟨#[3, 2, 5, 0, 4, 1], #[3, 5, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9196 in the degree row witness data. -/
noncomputable def m9196 : CheckedMaskMove where
  level := 4
  source := 23305
  destination := 1884
  witness := ⟨#[5, 1, 2, 4, 0, 3], #[4, 1, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9197 in the degree row witness data. -/
noncomputable def m9197 : CheckedMaskMove where
  level := 4
  source := 26245
  destination := 956
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9198 in the degree row witness data. -/
noncomputable def m9198 : CheckedMaskMove where
  level := 4
  source := 30341
  destination := 957
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9199 in the degree row witness data. -/
noncomputable def m9199 : CheckedMaskMove where
  level := 4
  source := 31253
  destination := 955
  witness := ⟨#[2, 3, 4, 0, 5, 1], #[3, 5, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end

/- ENReplay.RowMoves000325.P023 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 9200 in the degree row witness data. -/
noncomputable def m9200 : CheckedMaskMove where
  level := 4
  source := 31253
  destination := 955
  witness := ⟨#[2, 3, 4, 1, 5, 0], #[5, 3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9201 in the degree row witness data. -/
noncomputable def m9201 : CheckedMaskMove where
  level := 4
  source := 31493
  destination := 957
  witness := ⟨#[3, 2, 4, 0, 5, 1], #[3, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9202 in the degree row witness data. -/
noncomputable def m9202 : CheckedMaskMove where
  level := 4
  source := 31493
  destination := 957
  witness := ⟨#[3, 2, 5, 0, 4, 1], #[3, 5, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9203 in the degree row witness data. -/
noncomputable def m9203 : CheckedMaskMove where
  level := 4
  source := 31497
  destination := 1885
  witness := ⟨#[2, 4, 5, 1, 3, 0], #[5, 3, 0, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9204 in the degree row witness data. -/
noncomputable def m9204 : CheckedMaskMove where
  level := 5
  source := 1091605
  destination := 2922
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9205 in the degree row witness data. -/
noncomputable def m9205 : CheckedMaskMove where
  level := 5
  source := 1091605
  destination := 2922
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9206 in the degree row witness data. -/
noncomputable def m9206 : CheckedMaskMove where
  level := 5
  source := 1091621
  destination := 6825
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9207 in the degree row witness data. -/
noncomputable def m9207 : CheckedMaskMove where
  level := 5
  source := 1091621
  destination := 6825
  witness := ⟨#[1, 5, 4, 0, 6, 2, 3], #[3, 0, 5, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9208 in the degree row witness data. -/
noncomputable def m9208 : CheckedMaskMove where
  level := 5
  source := 1091625
  destination := 6840
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9209 in the degree row witness data. -/
noncomputable def m9209 : CheckedMaskMove where
  level := 5
  source := 1091625
  destination := 6840
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9210 in the degree row witness data. -/
noncomputable def m9210 : CheckedMaskMove where
  level := 5
  source := 1091637
  destination := 6827
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9211 in the degree row witness data. -/
noncomputable def m9211 : CheckedMaskMove where
  level := 5
  source := 1091641
  destination := 6841
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9212 in the degree row witness data. -/
noncomputable def m9212 : CheckedMaskMove where
  level := 5
  source := 1092101
  destination := 2924
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9213 in the degree row witness data. -/
noncomputable def m9213 : CheckedMaskMove where
  level := 5
  source := 1092105
  destination := 6840
  witness := ⟨#[1, 5, 4, 2, 3, 0, 6], #[5, 0, 3, 4, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9214 in the degree row witness data. -/
noncomputable def m9214 : CheckedMaskMove where
  level := 5
  source := 1157141
  destination := 2923
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9215 in the degree row witness data. -/
noncomputable def m9215 : CheckedMaskMove where
  level := 5
  source := 1157141
  destination := 2923
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9216 in the degree row witness data. -/
noncomputable def m9216 : CheckedMaskMove where
  level := 5
  source := 1157157
  destination := 6827
  witness := ⟨#[1, 5, 4, 0, 6, 2, 3], #[3, 0, 5, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9217 in the degree row witness data. -/
noncomputable def m9217 : CheckedMaskMove where
  level := 5
  source := 1157161
  destination := 6904
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9218 in the degree row witness data. -/
noncomputable def m9218 : CheckedMaskMove where
  level := 5
  source := 1157161
  destination := 6904
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9219 in the degree row witness data. -/
noncomputable def m9219 : CheckedMaskMove where
  level := 5
  source := 1157173
  destination := 6891
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9220 in the degree row witness data. -/
noncomputable def m9220 : CheckedMaskMove where
  level := 5
  source := 1157173
  destination := 6891
  witness := ⟨#[1, 5, 4, 0, 6, 2, 3], #[3, 0, 5, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9221 in the degree row witness data. -/
noncomputable def m9221 : CheckedMaskMove where
  level := 5
  source := 1157177
  destination := 6905
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9222 in the degree row witness data. -/
noncomputable def m9222 : CheckedMaskMove where
  level := 5
  source := 1157637
  destination := 2925
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9223 in the degree row witness data. -/
noncomputable def m9223 : CheckedMaskMove where
  level := 5
  source := 1157641
  destination := 6841
  witness := ⟨#[2, 4, 5, 1, 3, 0, 6], #[5, 3, 0, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9224 in the degree row witness data. -/
noncomputable def m9224 : CheckedMaskMove where
  level := 5
  source := 1222677
  destination := 2938
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9225 in the degree row witness data. -/
noncomputable def m9225 : CheckedMaskMove where
  level := 5
  source := 1222677
  destination := 2938
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9226 in the degree row witness data. -/
noncomputable def m9226 : CheckedMaskMove where
  level := 5
  source := 1222693
  destination := 6829
  witness := ⟨#[1, 5, 4, 0, 6, 2, 3], #[3, 0, 5, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9227 in the degree row witness data. -/
noncomputable def m9227 : CheckedMaskMove where
  level := 5
  source := 1222697
  destination := 7092
  witness := ⟨#[0, 6, 4, 1, 5, 2, 3], #[0, 3, 5, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9228 in the degree row witness data. -/
noncomputable def m9228 : CheckedMaskMove where
  level := 5
  source := 1222709
  destination := 6893
  witness := ⟨#[1, 5, 4, 0, 6, 2, 3], #[3, 0, 5, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9229 in the degree row witness data. -/
noncomputable def m9229 : CheckedMaskMove where
  level := 5
  source := 1222713
  destination := 7094
  witness := ⟨#[0, 6, 4, 1, 5, 2, 3], #[0, 3, 5, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9230 in the degree row witness data. -/
noncomputable def m9230 : CheckedMaskMove where
  level := 5
  source := 1223173
  destination := 2940
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9231 in the degree row witness data. -/
noncomputable def m9231 : CheckedMaskMove where
  level := 5
  source := 1223177
  destination := 7864
  witness := ⟨#[2, 3, 5, 0, 4, 1, 6], #[3, 5, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9232 in the degree row witness data. -/
noncomputable def m9232 : CheckedMaskMove where
  level := 5
  source := 1288213
  destination := 2939
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9233 in the degree row witness data. -/
noncomputable def m9233 : CheckedMaskMove where
  level := 5
  source := 1288213
  destination := 2939
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9234 in the degree row witness data. -/
noncomputable def m9234 : CheckedMaskMove where
  level := 5
  source := 1288229
  destination := 6831
  witness := ⟨#[1, 5, 4, 0, 6, 2, 3], #[3, 0, 5, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9235 in the degree row witness data. -/
noncomputable def m9235 : CheckedMaskMove where
  level := 5
  source := 1288233
  destination := 7156
  witness := ⟨#[0, 6, 4, 1, 5, 2, 3], #[0, 3, 5, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9236 in the degree row witness data. -/
noncomputable def m9236 : CheckedMaskMove where
  level := 5
  source := 1288245
  destination := 6895
  witness := ⟨#[1, 5, 4, 0, 6, 2, 3], #[3, 0, 5, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9237 in the degree row witness data. -/
noncomputable def m9237 : CheckedMaskMove where
  level := 5
  source := 1288249
  destination := 7158
  witness := ⟨#[0, 6, 4, 1, 5, 2, 3], #[0, 3, 5, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9238 in the degree row witness data. -/
noncomputable def m9238 : CheckedMaskMove where
  level := 5
  source := 1288709
  destination := 2941
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9239 in the degree row witness data. -/
noncomputable def m9239 : CheckedMaskMove where
  level := 5
  source := 1288713
  destination := 7865
  witness := ⟨#[2, 3, 5, 0, 4, 1, 6], #[3, 5, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9240 in the degree row witness data. -/
noncomputable def m9240 : CheckedMaskMove where
  level := 5
  source := 1353749
  destination := 2938
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9241 in the degree row witness data. -/
noncomputable def m9241 : CheckedMaskMove where
  level := 5
  source := 1353749
  destination := 2938
  witness := ⟨#[2, 3, 5, 1, 4, 0, 6], #[5, 3, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9242 in the degree row witness data. -/
noncomputable def m9242 : CheckedMaskMove where
  level := 5
  source := 1353765
  destination := 7090
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9243 in the degree row witness data. -/
noncomputable def m9243 : CheckedMaskMove where
  level := 5
  source := 1353765
  destination := 7090
  witness := ⟨#[0, 6, 4, 2, 3, 1, 5], #[0, 5, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9244 in the degree row witness data. -/
noncomputable def m9244 : CheckedMaskMove where
  level := 5
  source := 1353769
  destination := 7092
  witness := ⟨#[0, 6, 4, 2, 3, 1, 5], #[0, 5, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9245 in the degree row witness data. -/
noncomputable def m9245 : CheckedMaskMove where
  level := 5
  source := 1353781
  destination := 7091
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9246 in the degree row witness data. -/
noncomputable def m9246 : CheckedMaskMove where
  level := 5
  source := 1353781
  destination := 7091
  witness := ⟨#[0, 6, 4, 2, 3, 1, 5], #[0, 5, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9247 in the degree row witness data. -/
noncomputable def m9247 : CheckedMaskMove where
  level := 5
  source := 1353785
  destination := 7093
  witness := ⟨#[0, 6, 4, 2, 3, 1, 5], #[0, 5, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9248 in the degree row witness data. -/
noncomputable def m9248 : CheckedMaskMove where
  level := 5
  source := 1354245
  destination := 2940
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9249 in the degree row witness data. -/
noncomputable def m9249 : CheckedMaskMove where
  level := 5
  source := 1354245
  destination := 2940
  witness := ⟨#[2, 3, 5, 1, 4, 0, 6], #[5, 3, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9250 in the degree row witness data. -/
noncomputable def m9250 : CheckedMaskMove where
  level := 5
  source := 1354249
  destination := 6844
  witness := ⟨#[1, 5, 4, 2, 3, 0, 6], #[5, 0, 3, 4, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9251 in the degree row witness data. -/
noncomputable def m9251 : CheckedMaskMove where
  level := 5
  source := 1419285
  destination := 2939
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9252 in the degree row witness data. -/
noncomputable def m9252 : CheckedMaskMove where
  level := 5
  source := 1419285
  destination := 2939
  witness := ⟨#[2, 3, 5, 1, 4, 0, 6], #[5, 3, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9253 in the degree row witness data. -/
noncomputable def m9253 : CheckedMaskMove where
  level := 5
  source := 1419301
  destination := 7154
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9254 in the degree row witness data. -/
noncomputable def m9254 : CheckedMaskMove where
  level := 5
  source := 1419301
  destination := 7154
  witness := ⟨#[0, 6, 4, 2, 3, 1, 5], #[0, 5, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9255 in the degree row witness data. -/
noncomputable def m9255 : CheckedMaskMove where
  level := 5
  source := 1419305
  destination := 7156
  witness := ⟨#[0, 6, 4, 2, 3, 1, 5], #[0, 5, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9256 in the degree row witness data. -/
noncomputable def m9256 : CheckedMaskMove where
  level := 5
  source := 1419317
  destination := 7155
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9257 in the degree row witness data. -/
noncomputable def m9257 : CheckedMaskMove where
  level := 5
  source := 1419317
  destination := 7155
  witness := ⟨#[0, 6, 4, 2, 3, 1, 5], #[0, 5, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9258 in the degree row witness data. -/
noncomputable def m9258 : CheckedMaskMove where
  level := 5
  source := 1419321
  destination := 7157
  witness := ⟨#[0, 6, 4, 2, 3, 1, 5], #[0, 5, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9259 in the degree row witness data. -/
noncomputable def m9259 : CheckedMaskMove where
  level := 5
  source := 1419781
  destination := 2941
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9260 in the degree row witness data. -/
noncomputable def m9260 : CheckedMaskMove where
  level := 5
  source := 1419781
  destination := 2941
  witness := ⟨#[2, 3, 5, 1, 4, 0, 6], #[5, 3, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9261 in the degree row witness data. -/
noncomputable def m9261 : CheckedMaskMove where
  level := 5
  source := 1419785
  destination := 6845
  witness := ⟨#[2, 4, 5, 1, 3, 0, 6], #[5, 3, 0, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9262 in the degree row witness data. -/
noncomputable def m9262 : CheckedMaskMove where
  level := 5
  source := 1484821
  destination := 3962
  witness := ⟨#[2, 3, 4, 0, 5, 1, 6], #[3, 5, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9263 in the degree row witness data. -/
noncomputable def m9263 : CheckedMaskMove where
  level := 5
  source := 1484821
  destination := 3962
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9264 in the degree row witness data. -/
noncomputable def m9264 : CheckedMaskMove where
  level := 5
  source := 1484821
  destination := 3962
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9265 in the degree row witness data. -/
noncomputable def m9265 : CheckedMaskMove where
  level := 5
  source := 1484821
  destination := 3962
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9266 in the degree row witness data. -/
noncomputable def m9266 : CheckedMaskMove where
  level := 5
  source := 1484821
  destination := 3962
  witness := ⟨#[2, 3, 5, 1, 6, 0, 4], #[5, 3, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9267 in the degree row witness data. -/
noncomputable def m9267 : CheckedMaskMove where
  level := 5
  source := 1484821
  destination := 3962
  witness := ⟨#[2, 3, 6, 0, 4, 1, 5], #[3, 5, 0, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9268 in the degree row witness data. -/
noncomputable def m9268 : CheckedMaskMove where
  level := 5
  source := 1484837
  destination := 7862
  witness := ⟨#[2, 4, 5, 0, 6, 1, 3], #[3, 5, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9269 in the degree row witness data. -/
noncomputable def m9269 : CheckedMaskMove where
  level := 5
  source := 1484837
  destination := 7862
  witness := ⟨#[2, 4, 6, 0, 5, 1, 3], #[3, 5, 0, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9270 in the degree row witness data. -/
noncomputable def m9270 : CheckedMaskMove where
  level := 5
  source := 1484841
  destination := 15276
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9271 in the degree row witness data. -/
noncomputable def m9271 : CheckedMaskMove where
  level := 5
  source := 1484841
  destination := 15276
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9272 in the degree row witness data. -/
noncomputable def m9272 : CheckedMaskMove where
  level := 5
  source := 1484841
  destination := 15276
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9273 in the degree row witness data. -/
noncomputable def m9273 : CheckedMaskMove where
  level := 5
  source := 1484841
  destination := 15276
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9274 in the degree row witness data. -/
noncomputable def m9274 : CheckedMaskMove where
  level := 5
  source := 1484853
  destination := 7926
  witness := ⟨#[2, 4, 5, 0, 6, 1, 3], #[3, 5, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9275 in the degree row witness data. -/
noncomputable def m9275 : CheckedMaskMove where
  level := 5
  source := 1484853
  destination := 7926
  witness := ⟨#[2, 4, 5, 1, 6, 0, 3], #[5, 3, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9276 in the degree row witness data. -/
noncomputable def m9276 : CheckedMaskMove where
  level := 5
  source := 1484853
  destination := 7926
  witness := ⟨#[2, 4, 6, 0, 5, 1, 3], #[3, 5, 0, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9277 in the degree row witness data. -/
noncomputable def m9277 : CheckedMaskMove where
  level := 5
  source := 1484853
  destination := 7926
  witness := ⟨#[2, 4, 6, 1, 5, 0, 3], #[5, 3, 0, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9278 in the degree row witness data. -/
noncomputable def m9278 : CheckedMaskMove where
  level := 5
  source := 1484857
  destination := 15277
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9279 in the degree row witness data. -/
noncomputable def m9279 : CheckedMaskMove where
  level := 5
  source := 1484857
  destination := 15277
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9280 in the degree row witness data. -/
noncomputable def m9280 : CheckedMaskMove where
  level := 5
  source := 1485317
  destination := 3964
  witness := ⟨#[3, 2, 4, 0, 5, 1, 6], #[3, 5, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9281 in the degree row witness data. -/
noncomputable def m9281 : CheckedMaskMove where
  level := 5
  source := 1485317
  destination := 3964
  witness := ⟨#[3, 2, 5, 0, 4, 1, 6], #[3, 5, 1, 0, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9282 in the degree row witness data. -/
noncomputable def m9282 : CheckedMaskMove where
  level := 5
  source := 1485321
  destination := 7868
  witness := ⟨#[2, 4, 5, 1, 3, 0, 6], #[5, 3, 0, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9283 in the degree row witness data. -/
noncomputable def m9283 : CheckedMaskMove where
  level := 5
  source := 1550357
  destination := 3963
  witness := ⟨#[2, 3, 4, 0, 5, 1, 6], #[3, 5, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9284 in the degree row witness data. -/
noncomputable def m9284 : CheckedMaskMove where
  level := 5
  source := 1550357
  destination := 3963
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9285 in the degree row witness data. -/
noncomputable def m9285 : CheckedMaskMove where
  level := 5
  source := 1550357
  destination := 3963
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9286 in the degree row witness data. -/
noncomputable def m9286 : CheckedMaskMove where
  level := 5
  source := 1550357
  destination := 3963
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9287 in the degree row witness data. -/
noncomputable def m9287 : CheckedMaskMove where
  level := 5
  source := 1550357
  destination := 3963
  witness := ⟨#[2, 3, 5, 1, 6, 0, 4], #[5, 3, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9288 in the degree row witness data. -/
noncomputable def m9288 : CheckedMaskMove where
  level := 5
  source := 1550357
  destination := 3963
  witness := ⟨#[2, 3, 6, 0, 4, 1, 5], #[3, 5, 0, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9289 in the degree row witness data. -/
noncomputable def m9289 : CheckedMaskMove where
  level := 5
  source := 1550373
  destination := 7863
  witness := ⟨#[2, 4, 5, 0, 6, 1, 3], #[3, 5, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9290 in the degree row witness data. -/
noncomputable def m9290 : CheckedMaskMove where
  level := 5
  source := 1550373
  destination := 7863
  witness := ⟨#[2, 4, 6, 0, 5, 1, 3], #[3, 5, 0, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9291 in the degree row witness data. -/
noncomputable def m9291 : CheckedMaskMove where
  level := 5
  source := 1550377
  destination := 15340
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9292 in the degree row witness data. -/
noncomputable def m9292 : CheckedMaskMove where
  level := 5
  source := 1550377
  destination := 15340
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9293 in the degree row witness data. -/
noncomputable def m9293 : CheckedMaskMove where
  level := 5
  source := 1550377
  destination := 15340
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9294 in the degree row witness data. -/
noncomputable def m9294 : CheckedMaskMove where
  level := 5
  source := 1550377
  destination := 15340
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9295 in the degree row witness data. -/
noncomputable def m9295 : CheckedMaskMove where
  level := 5
  source := 1550389
  destination := 7927
  witness := ⟨#[2, 4, 5, 0, 6, 1, 3], #[3, 5, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9296 in the degree row witness data. -/
noncomputable def m9296 : CheckedMaskMove where
  level := 5
  source := 1550389
  destination := 7927
  witness := ⟨#[2, 4, 5, 1, 6, 0, 3], #[5, 3, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9297 in the degree row witness data. -/
noncomputable def m9297 : CheckedMaskMove where
  level := 5
  source := 1550389
  destination := 7927
  witness := ⟨#[2, 4, 6, 0, 5, 1, 3], #[3, 5, 0, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9298 in the degree row witness data. -/
noncomputable def m9298 : CheckedMaskMove where
  level := 5
  source := 1550389
  destination := 7927
  witness := ⟨#[2, 4, 6, 1, 5, 0, 3], #[5, 3, 0, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9299 in the degree row witness data. -/
noncomputable def m9299 : CheckedMaskMove where
  level := 5
  source := 1550393
  destination := 15341
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9300 in the degree row witness data. -/
noncomputable def m9300 : CheckedMaskMove where
  level := 5
  source := 1550393
  destination := 15341
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9301 in the degree row witness data. -/
noncomputable def m9301 : CheckedMaskMove where
  level := 5
  source := 1550853
  destination := 3965
  witness := ⟨#[3, 2, 4, 0, 5, 1, 6], #[3, 5, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9302 in the degree row witness data. -/
noncomputable def m9302 : CheckedMaskMove where
  level := 5
  source := 1550853
  destination := 3965
  witness := ⟨#[3, 2, 5, 0, 4, 1, 6], #[3, 5, 1, 0, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9303 in the degree row witness data. -/
noncomputable def m9303 : CheckedMaskMove where
  level := 5
  source := 1550857
  destination := 7869
  witness := ⟨#[2, 4, 5, 1, 3, 0, 6], #[5, 3, 0, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9304 in the degree row witness data. -/
noncomputable def m9304 : CheckedMaskMove where
  level := 5
  source := 1615893
  destination := 42218
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9305 in the degree row witness data. -/
noncomputable def m9305 : CheckedMaskMove where
  level := 5
  source := 1615893
  destination := 42218
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9306 in the degree row witness data. -/
noncomputable def m9306 : CheckedMaskMove where
  level := 5
  source := 1615909
  destination := 42218
  witness := ⟨#[2, 5, 3, 1, 6, 4, 0], #[6, 3, 0, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9307 in the degree row witness data. -/
noncomputable def m9307 : CheckedMaskMove where
  level := 5
  source := 1615909
  destination := 42218
  witness := ⟨#[2, 5, 4, 0, 6, 3, 1], #[3, 6, 0, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9308 in the degree row witness data. -/
noncomputable def m9308 : CheckedMaskMove where
  level := 5
  source := 1615913
  destination := 43814
  witness := ⟨#[0, 6, 1, 4, 3, 5, 2], #[0, 2, 6, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9309 in the degree row witness data. -/
noncomputable def m9309 : CheckedMaskMove where
  level := 5
  source := 1615913
  destination := 43814
  witness := ⟨#[0, 6, 1, 5, 2, 4, 3], #[0, 2, 4, 6, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9310 in the degree row witness data. -/
noncomputable def m9310 : CheckedMaskMove where
  level := 5
  source := 1615925
  destination := 43815
  witness := ⟨#[0, 6, 4, 1, 5, 3, 2], #[0, 3, 6, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9311 in the degree row witness data. -/
noncomputable def m9311 : CheckedMaskMove where
  level := 5
  source := 1615925
  destination := 43815
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9312 in the degree row witness data. -/
noncomputable def m9312 : CheckedMaskMove where
  level := 5
  source := 1615929
  destination := 43821
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9313 in the degree row witness data. -/
noncomputable def m9313 : CheckedMaskMove where
  level := 5
  source := 1616389
  destination := 42232
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9314 in the degree row witness data. -/
noncomputable def m9314 : CheckedMaskMove where
  level := 5
  source := 1616389
  destination := 42232
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9315 in the degree row witness data. -/
noncomputable def m9315 : CheckedMaskMove where
  level := 5
  source := 1616393
  destination := 42232
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9316 in the degree row witness data. -/
noncomputable def m9316 : CheckedMaskMove where
  level := 5
  source := 1681429
  destination := 42219
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9317 in the degree row witness data. -/
noncomputable def m9317 : CheckedMaskMove where
  level := 5
  source := 1681429
  destination := 42219
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9318 in the degree row witness data. -/
noncomputable def m9318 : CheckedMaskMove where
  level := 5
  source := 1681445
  destination := 42222
  witness := ⟨#[2, 5, 4, 0, 6, 3, 1], #[3, 6, 0, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9319 in the degree row witness data. -/
noncomputable def m9319 : CheckedMaskMove where
  level := 5
  source := 1681449
  destination := 43884
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9320 in the degree row witness data. -/
noncomputable def m9320 : CheckedMaskMove where
  level := 5
  source := 1681449
  destination := 43884
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9321 in the degree row witness data. -/
noncomputable def m9321 : CheckedMaskMove where
  level := 5
  source := 1681461
  destination := 43879
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9322 in the degree row witness data. -/
noncomputable def m9322 : CheckedMaskMove where
  level := 5
  source := 1681465
  destination := 43885
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9323 in the degree row witness data. -/
noncomputable def m9323 : CheckedMaskMove where
  level := 5
  source := 1681925
  destination := 42233
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9324 in the degree row witness data. -/
noncomputable def m9324 : CheckedMaskMove where
  level := 5
  source := 1681925
  destination := 42233
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9325 in the degree row witness data. -/
noncomputable def m9325 : CheckedMaskMove where
  level := 5
  source := 1681929
  destination := 42234
  witness := ⟨#[3, 4, 5, 2, 1, 0, 6], #[5, 4, 3, 0, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9326 in the degree row witness data. -/
noncomputable def m9326 : CheckedMaskMove where
  level := 5
  source := 1746965
  destination := 42222
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9327 in the degree row witness data. -/
noncomputable def m9327 : CheckedMaskMove where
  level := 5
  source := 1746981
  destination := 42219
  witness := ⟨#[2, 5, 3, 1, 6, 4, 0], #[6, 3, 0, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9328 in the degree row witness data. -/
noncomputable def m9328 : CheckedMaskMove where
  level := 5
  source := 1746981
  destination := 42219
  witness := ⟨#[2, 5, 4, 0, 6, 3, 1], #[3, 6, 0, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9329 in the degree row witness data. -/
noncomputable def m9329 : CheckedMaskMove where
  level := 5
  source := 1746985
  destination := 43889
  witness := ⟨#[0, 6, 3, 2, 5, 4, 1], #[0, 6, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9330 in the degree row witness data. -/
noncomputable def m9330 : CheckedMaskMove where
  level := 5
  source := 1746997
  destination := 43879
  witness := ⟨#[0, 6, 4, 1, 5, 3, 2], #[0, 3, 6, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9331 in the degree row witness data. -/
noncomputable def m9331 : CheckedMaskMove where
  level := 5
  source := 1747001
  destination := 43894
  witness := ⟨#[0, 6, 4, 1, 5, 3, 2], #[0, 3, 6, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9332 in the degree row witness data. -/
noncomputable def m9332 : CheckedMaskMove where
  level := 5
  source := 1747461
  destination := 42234
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9333 in the degree row witness data. -/
noncomputable def m9333 : CheckedMaskMove where
  level := 5
  source := 1747465
  destination := 44472
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9334 in the degree row witness data. -/
noncomputable def m9334 : CheckedMaskMove where
  level := 5
  source := 1812501
  destination := 42223
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9335 in the degree row witness data. -/
noncomputable def m9335 : CheckedMaskMove where
  level := 5
  source := 1812517
  destination := 42223
  witness := ⟨#[2, 5, 4, 0, 6, 3, 1], #[3, 6, 0, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9336 in the degree row witness data. -/
noncomputable def m9336 : CheckedMaskMove where
  level := 5
  source := 1812521
  destination := 44012
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9337 in the degree row witness data. -/
noncomputable def m9337 : CheckedMaskMove where
  level := 5
  source := 1812533
  destination := 44007
  witness := ⟨#[0, 6, 4, 1, 5, 3, 2], #[0, 3, 6, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9338 in the degree row witness data. -/
noncomputable def m9338 : CheckedMaskMove where
  level := 5
  source := 1812533
  destination := 44007
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9339 in the degree row witness data. -/
noncomputable def m9339 : CheckedMaskMove where
  level := 5
  source := 1812537
  destination := 44014
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9340 in the degree row witness data. -/
noncomputable def m9340 : CheckedMaskMove where
  level := 5
  source := 1812997
  destination := 42235
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9341 in the degree row witness data. -/
noncomputable def m9341 : CheckedMaskMove where
  level := 5
  source := 1813001
  destination := 44473
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9342 in the degree row witness data. -/
noncomputable def m9342 : CheckedMaskMove where
  level := 5
  source := 1878037
  destination := 42222
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9343 in the degree row witness data. -/
noncomputable def m9343 : CheckedMaskMove where
  level := 5
  source := 1878053
  destination := 43892
  witness := ⟨#[0, 6, 4, 3, 2, 1, 5], #[0, 5, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9344 in the degree row witness data. -/
noncomputable def m9344 : CheckedMaskMove where
  level := 5
  source := 1878057
  destination := 43889
  witness := ⟨#[0, 6, 3, 4, 1, 2, 5], #[0, 4, 5, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9345 in the degree row witness data. -/
noncomputable def m9345 : CheckedMaskMove where
  level := 5
  source := 1878069
  destination := 43893
  witness := ⟨#[0, 6, 4, 3, 2, 1, 5], #[0, 5, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9346 in the degree row witness data. -/
noncomputable def m9346 : CheckedMaskMove where
  level := 5
  source := 1878073
  destination := 43891
  witness := ⟨#[0, 6, 3, 4, 1, 2, 5], #[0, 4, 5, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9347 in the degree row witness data. -/
noncomputable def m9347 : CheckedMaskMove where
  level := 5
  source := 1878073
  destination := 43891
  witness := ⟨#[0, 6, 4, 3, 2, 1, 5], #[0, 5, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9348 in the degree row witness data. -/
noncomputable def m9348 : CheckedMaskMove where
  level := 5
  source := 1878533
  destination := 42234
  witness := ⟨#[3, 4, 6, 1, 2, 0, 5], #[5, 3, 4, 0, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9349 in the degree row witness data. -/
noncomputable def m9349 : CheckedMaskMove where
  level := 5
  source := 1878537
  destination := 42233
  witness := ⟨#[2, 5, 4, 3, 1, 0, 6], #[5, 4, 0, 3, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9350 in the degree row witness data. -/
noncomputable def m9350 : CheckedMaskMove where
  level := 5
  source := 1943573
  destination := 42223
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9351 in the degree row witness data. -/
noncomputable def m9351 : CheckedMaskMove where
  level := 5
  source := 1943589
  destination := 44010
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9352 in the degree row witness data. -/
noncomputable def m9352 : CheckedMaskMove where
  level := 5
  source := 1943593
  destination := 44012
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9353 in the degree row witness data. -/
noncomputable def m9353 : CheckedMaskMove where
  level := 5
  source := 1943605
  destination := 44011
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9354 in the degree row witness data. -/
noncomputable def m9354 : CheckedMaskMove where
  level := 5
  source := 1943609
  destination := 44013
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9355 in the degree row witness data. -/
noncomputable def m9355 : CheckedMaskMove where
  level := 5
  source := 1944069
  destination := 42235
  witness := ⟨#[3, 4, 6, 1, 2, 0, 5], #[5, 3, 4, 0, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9356 in the degree row witness data. -/
noncomputable def m9356 : CheckedMaskMove where
  level := 5
  source := 1944073
  destination := 42235
  witness := ⟨#[3, 4, 5, 2, 1, 0, 6], #[5, 4, 3, 0, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9357 in the degree row witness data. -/
noncomputable def m9357 : CheckedMaskMove where
  level := 5
  source := 2009109
  destination := 42478
  witness := ⟨#[2, 5, 6, 0, 3, 1, 4], #[3, 5, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9358 in the degree row witness data. -/
noncomputable def m9358 : CheckedMaskMove where
  level := 5
  source := 2009109
  destination := 42478
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9359 in the degree row witness data. -/
noncomputable def m9359 : CheckedMaskMove where
  level := 5
  source := 2009109
  destination := 42478
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9360 in the degree row witness data. -/
noncomputable def m9360 : CheckedMaskMove where
  level := 5
  source := 2009109
  destination := 42478
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9361 in the degree row witness data. -/
noncomputable def m9361 : CheckedMaskMove where
  level := 5
  source := 2009125
  destination := 44462
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9362 in the degree row witness data. -/
noncomputable def m9362 : CheckedMaskMove where
  level := 5
  source := 2009129
  destination := 48044
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9363 in the degree row witness data. -/
noncomputable def m9363 : CheckedMaskMove where
  level := 5
  source := 2009129
  destination := 48044
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9364 in the degree row witness data. -/
noncomputable def m9364 : CheckedMaskMove where
  level := 5
  source := 2009129
  destination := 48044
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9365 in the degree row witness data. -/
noncomputable def m9365 : CheckedMaskMove where
  level := 5
  source := 2009129
  destination := 48044
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9366 in the degree row witness data. -/
noncomputable def m9366 : CheckedMaskMove where
  level := 5
  source := 2009141
  destination := 44526
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9367 in the degree row witness data. -/
noncomputable def m9367 : CheckedMaskMove where
  level := 5
  source := 2009141
  destination := 44526
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9368 in the degree row witness data. -/
noncomputable def m9368 : CheckedMaskMove where
  level := 5
  source := 2009145
  destination := 48045
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9369 in the degree row witness data. -/
noncomputable def m9369 : CheckedMaskMove where
  level := 5
  source := 2009145
  destination := 48045
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9370 in the degree row witness data. -/
noncomputable def m9370 : CheckedMaskMove where
  level := 5
  source := 2009605
  destination := 42492
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9371 in the degree row witness data. -/
noncomputable def m9371 : CheckedMaskMove where
  level := 5
  source := 2009609
  destination := 44476
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9372 in the degree row witness data. -/
noncomputable def m9372 : CheckedMaskMove where
  level := 5
  source := 2074645
  destination := 42479
  witness := ⟨#[2, 5, 6, 0, 3, 1, 4], #[3, 5, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9373 in the degree row witness data. -/
noncomputable def m9373 : CheckedMaskMove where
  level := 5
  source := 2074645
  destination := 42479
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9374 in the degree row witness data. -/
noncomputable def m9374 : CheckedMaskMove where
  level := 5
  source := 2074645
  destination := 42479
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9375 in the degree row witness data. -/
noncomputable def m9375 : CheckedMaskMove where
  level := 5
  source := 2074645
  destination := 42479
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9376 in the degree row witness data. -/
noncomputable def m9376 : CheckedMaskMove where
  level := 5
  source := 2074661
  destination := 44463
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9377 in the degree row witness data. -/
noncomputable def m9377 : CheckedMaskMove where
  level := 5
  source := 2074665
  destination := 48108
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9378 in the degree row witness data. -/
noncomputable def m9378 : CheckedMaskMove where
  level := 5
  source := 2074665
  destination := 48108
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9379 in the degree row witness data. -/
noncomputable def m9379 : CheckedMaskMove where
  level := 5
  source := 2074665
  destination := 48108
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9380 in the degree row witness data. -/
noncomputable def m9380 : CheckedMaskMove where
  level := 5
  source := 2074665
  destination := 48108
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9381 in the degree row witness data. -/
noncomputable def m9381 : CheckedMaskMove where
  level := 5
  source := 2074677
  destination := 44527
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9382 in the degree row witness data. -/
noncomputable def m9382 : CheckedMaskMove where
  level := 5
  source := 2074677
  destination := 44527
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9383 in the degree row witness data. -/
noncomputable def m9383 : CheckedMaskMove where
  level := 5
  source := 2074681
  destination := 48109
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9384 in the degree row witness data. -/
noncomputable def m9384 : CheckedMaskMove where
  level := 5
  source := 2074681
  destination := 48109
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9385 in the degree row witness data. -/
noncomputable def m9385 : CheckedMaskMove where
  level := 5
  source := 2075141
  destination := 42493
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9386 in the degree row witness data. -/
noncomputable def m9386 : CheckedMaskMove where
  level := 5
  source := 2075145
  destination := 44477
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9387 in the degree row witness data. -/
noncomputable def m9387 : CheckedMaskMove where
  level := 4
  source := 6921
  destination := 1880
  witness := ⟨#[0, 4, 3, 1, 5, 2], #[0, 3, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9388 in the degree row witness data. -/
noncomputable def m9388 : CheckedMaskMove where
  level := 4
  source := 6921
  destination := 1880
  witness := ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9389 in the degree row witness data. -/
noncomputable def m9389 : CheckedMaskMove where
  level := 4
  source := 6921
  destination := 1880
  witness := ⟨#[5, 1, 2, 4, 0, 3], #[4, 1, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9390 in the degree row witness data. -/
noncomputable def m9390 : CheckedMaskMove where
  level := 4
  source := 6925
  destination := 1881
  witness := ⟨#[0, 4, 3, 1, 5, 2], #[0, 3, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9391 in the degree row witness data. -/
noncomputable def m9391 : CheckedMaskMove where
  level := 4
  source := 15117
  destination := 1883
  witness := ⟨#[1, 3, 4, 0, 5, 2], #[3, 0, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9392 in the degree row witness data. -/
noncomputable def m9392 : CheckedMaskMove where
  level := 4
  source := 15117
  destination := 1883
  witness := ⟨#[2, 3, 5, 0, 4, 1], #[3, 5, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9393 in the degree row witness data. -/
noncomputable def m9393 : CheckedMaskMove where
  level := 4
  source := 23305
  destination := 1884
  witness := ⟨#[4, 2, 1, 5, 0, 3], #[4, 2, 1, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9394 in the degree row witness data. -/
noncomputable def m9394 : CheckedMaskMove where
  level := 4
  source := 23309
  destination := 1916
  witness := ⟨#[1, 5, 4, 2, 3, 0], #[5, 0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9395 in the degree row witness data. -/
noncomputable def m9395 : CheckedMaskMove where
  level := 4
  source := 23309
  destination := 1916
  witness := ⟨#[2, 4, 5, 1, 3, 0], #[5, 3, 0, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9396 in the degree row witness data. -/
noncomputable def m9396 : CheckedMaskMove where
  level := 4
  source := 31501
  destination := 1917
  witness := ⟨#[2, 4, 5, 1, 3, 0], #[5, 3, 0, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9397 in the degree row witness data. -/
noncomputable def m9397 : CheckedMaskMove where
  level := 5
  source := 1091645
  destination := 6843
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9398 in the degree row witness data. -/
noncomputable def m9398 : CheckedMaskMove where
  level := 5
  source := 1091645
  destination := 6843
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9399 in the degree row witness data. -/
noncomputable def m9399 : CheckedMaskMove where
  level := 5
  source := 1092105
  destination := 6840
  witness := ⟨#[2, 4, 5, 1, 3, 0, 6], #[5, 3, 0, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9400 in the degree row witness data. -/
noncomputable def m9400 : CheckedMaskMove where
  level := 5
  source := 1092109
  destination := 6904
  witness := ⟨#[1, 5, 4, 2, 3, 0, 6], #[5, 0, 3, 4, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9401 in the degree row witness data. -/
noncomputable def m9401 : CheckedMaskMove where
  level := 5
  source := 1092109
  destination := 6904
  witness := ⟨#[2, 4, 5, 1, 3, 0, 6], #[5, 3, 0, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9402 in the degree row witness data. -/
noncomputable def m9402 : CheckedMaskMove where
  level := 5
  source := 1157181
  destination := 6907
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9403 in the degree row witness data. -/
noncomputable def m9403 : CheckedMaskMove where
  level := 5
  source := 1157181
  destination := 6907
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9404 in the degree row witness data. -/
noncomputable def m9404 : CheckedMaskMove where
  level := 5
  source := 1157645
  destination := 6905
  witness := ⟨#[2, 4, 5, 1, 3, 0, 6], #[5, 3, 0, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9405 in the degree row witness data. -/
noncomputable def m9405 : CheckedMaskMove where
  level := 5
  source := 1222717
  destination := 7095
  witness := ⟨#[0, 6, 4, 1, 5, 2, 3], #[0, 3, 5, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9406 in the degree row witness data. -/
noncomputable def m9406 : CheckedMaskMove where
  level := 5
  source := 1223181
  destination := 7866
  witness := ⟨#[2, 3, 5, 0, 4, 1, 6], #[3, 5, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9407 in the degree row witness data. -/
noncomputable def m9407 : CheckedMaskMove where
  level := 5
  source := 1288253
  destination := 7159
  witness := ⟨#[0, 6, 4, 1, 5, 2, 3], #[0, 3, 5, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9408 in the degree row witness data. -/
noncomputable def m9408 : CheckedMaskMove where
  level := 5
  source := 1288717
  destination := 7867
  witness := ⟨#[2, 3, 5, 0, 4, 1, 6], #[3, 5, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9409 in the degree row witness data. -/
noncomputable def m9409 : CheckedMaskMove where
  level := 5
  source := 1353789
  destination := 7095
  witness := ⟨#[0, 6, 4, 2, 3, 1, 5], #[0, 5, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9410 in the degree row witness data. -/
noncomputable def m9410 : CheckedMaskMove where
  level := 5
  source := 1354249
  destination := 6844
  witness := ⟨#[2, 4, 5, 1, 3, 0, 6], #[5, 3, 0, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9411 in the degree row witness data. -/
noncomputable def m9411 : CheckedMaskMove where
  level := 5
  source := 1354253
  destination := 6908
  witness := ⟨#[1, 5, 4, 2, 3, 0, 6], #[5, 0, 3, 4, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9412 in the degree row witness data. -/
noncomputable def m9412 : CheckedMaskMove where
  level := 5
  source := 1354253
  destination := 6908
  witness := ⟨#[2, 4, 5, 1, 3, 0, 6], #[5, 3, 0, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9413 in the degree row witness data. -/
noncomputable def m9413 : CheckedMaskMove where
  level := 5
  source := 1419325
  destination := 7159
  witness := ⟨#[0, 6, 4, 2, 3, 1, 5], #[0, 5, 3, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9414 in the degree row witness data. -/
noncomputable def m9414 : CheckedMaskMove where
  level := 5
  source := 1419789
  destination := 6909
  witness := ⟨#[2, 4, 5, 1, 3, 0, 6], #[5, 3, 0, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9415 in the degree row witness data. -/
noncomputable def m9415 : CheckedMaskMove where
  level := 5
  source := 1484861
  destination := 15279
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9416 in the degree row witness data. -/
noncomputable def m9416 : CheckedMaskMove where
  level := 5
  source := 1484861
  destination := 15279
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9417 in the degree row witness data. -/
noncomputable def m9417 : CheckedMaskMove where
  level := 5
  source := 1484861
  destination := 15279
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9418 in the degree row witness data. -/
noncomputable def m9418 : CheckedMaskMove where
  level := 5
  source := 1484861
  destination := 15279
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9419 in the degree row witness data. -/
noncomputable def m9419 : CheckedMaskMove where
  level := 5
  source := 1485325
  destination := 7932
  witness := ⟨#[2, 4, 5, 1, 3, 0, 6], #[5, 3, 0, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9420 in the degree row witness data. -/
noncomputable def m9420 : CheckedMaskMove where
  level := 5
  source := 1550397
  destination := 15343
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9421 in the degree row witness data. -/
noncomputable def m9421 : CheckedMaskMove where
  level := 5
  source := 1550397
  destination := 15343
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9422 in the degree row witness data. -/
noncomputable def m9422 : CheckedMaskMove where
  level := 5
  source := 1550397
  destination := 15343
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9423 in the degree row witness data. -/
noncomputable def m9423 : CheckedMaskMove where
  level := 5
  source := 1550397
  destination := 15343
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9424 in the degree row witness data. -/
noncomputable def m9424 : CheckedMaskMove where
  level := 5
  source := 1550861
  destination := 7933
  witness := ⟨#[2, 4, 5, 1, 3, 0, 6], #[5, 3, 0, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9425 in the degree row witness data. -/
noncomputable def m9425 : CheckedMaskMove where
  level := 5
  source := 1615929
  destination := 43821
  witness := ⟨#[0, 6, 2, 5, 1, 3, 4], #[0, 4, 2, 5, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9426 in the degree row witness data. -/
noncomputable def m9426 : CheckedMaskMove where
  level := 5
  source := 1615933
  destination := 43823
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9427 in the degree row witness data. -/
noncomputable def m9427 : CheckedMaskMove where
  level := 5
  source := 1615933
  destination := 43823
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9428 in the degree row witness data. -/
noncomputable def m9428 : CheckedMaskMove where
  level := 5
  source := 1616393
  destination := 42232
  witness := ⟨#[4, 3, 2, 5, 0, 1, 6], #[4, 5, 2, 1, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9429 in the degree row witness data. -/
noncomputable def m9429 : CheckedMaskMove where
  level := 5
  source := 1616397
  destination := 44280
  witness := ⟨#[1, 6, 4, 3, 2, 0, 5], #[5, 0, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9430 in the degree row witness data. -/
noncomputable def m9430 : CheckedMaskMove where
  level := 5
  source := 1616397
  destination := 44280
  witness := ⟨#[1, 6, 5, 2, 3, 0, 4], #[5, 0, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9431 in the degree row witness data. -/
noncomputable def m9431 : CheckedMaskMove where
  level := 5
  source := 1616397
  destination := 44280
  witness := ⟨#[3, 4, 5, 2, 1, 0, 6], #[5, 4, 3, 0, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9432 in the degree row witness data. -/
noncomputable def m9432 : CheckedMaskMove where
  level := 5
  source := 1681469
  destination := 43887
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9433 in the degree row witness data. -/
noncomputable def m9433 : CheckedMaskMove where
  level := 5
  source := 1681469
  destination := 43887
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9434 in the degree row witness data. -/
noncomputable def m9434 : CheckedMaskMove where
  level := 5
  source := 1681933
  destination := 44281
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9435 in the degree row witness data. -/
noncomputable def m9435 : CheckedMaskMove where
  level := 5
  source := 1681933
  destination := 44281
  witness := ⟨#[3, 4, 6, 1, 2, 0, 5], #[5, 3, 4, 0, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9436 in the degree row witness data. -/
noncomputable def m9436 : CheckedMaskMove where
  level := 5
  source := 1747005
  destination := 43895
  witness := ⟨#[0, 6, 4, 1, 5, 3, 2], #[0, 3, 6, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9437 in the degree row witness data. -/
noncomputable def m9437 : CheckedMaskMove where
  level := 5
  source := 1747469
  destination := 44536
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9438 in the degree row witness data. -/
noncomputable def m9438 : CheckedMaskMove where
  level := 5
  source := 1812541
  destination := 44015
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9439 in the degree row witness data. -/
noncomputable def m9439 : CheckedMaskMove where
  level := 5
  source := 1813005
  destination := 44537
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9440 in the degree row witness data. -/
noncomputable def m9440 : CheckedMaskMove where
  level := 5
  source := 1878077
  destination := 43895
  witness := ⟨#[0, 6, 4, 3, 2, 1, 5], #[0, 5, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9441 in the degree row witness data. -/
noncomputable def m9441 : CheckedMaskMove where
  level := 5
  source := 1878537
  destination := 42233
  witness := ⟨#[4, 3, 2, 5, 0, 1, 6], #[4, 5, 2, 1, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9442 in the degree row witness data. -/
noncomputable def m9442 : CheckedMaskMove where
  level := 5
  source := 1878537
  destination := 42233
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9443 in the degree row witness data. -/
noncomputable def m9443 : CheckedMaskMove where
  level := 5
  source := 1878541
  destination := 44281
  witness := ⟨#[2, 5, 4, 3, 1, 0, 6], #[5, 4, 0, 3, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9444 in the degree row witness data. -/
noncomputable def m9444 : CheckedMaskMove where
  level := 5
  source := 1878541
  destination := 44281
  witness := ⟨#[3, 4, 5, 2, 1, 0, 6], #[5, 4, 3, 0, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9445 in the degree row witness data. -/
noncomputable def m9445 : CheckedMaskMove where
  level := 5
  source := 1943613
  destination := 44015
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9446 in the degree row witness data. -/
noncomputable def m9446 : CheckedMaskMove where
  level := 5
  source := 1944077
  destination := 44283
  witness := ⟨#[3, 4, 5, 2, 1, 0, 6], #[5, 4, 3, 0, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9447 in the degree row witness data. -/
noncomputable def m9447 : CheckedMaskMove where
  level := 5
  source := 1944077
  destination := 44283
  witness := ⟨#[3, 4, 6, 1, 2, 0, 5], #[5, 3, 4, 0, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9448 in the degree row witness data. -/
noncomputable def m9448 : CheckedMaskMove where
  level := 5
  source := 2009149
  destination := 48047
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9449 in the degree row witness data. -/
noncomputable def m9449 : CheckedMaskMove where
  level := 5
  source := 2009149
  destination := 48047
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9450 in the degree row witness data. -/
noncomputable def m9450 : CheckedMaskMove where
  level := 5
  source := 2009149
  destination := 48047
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9451 in the degree row witness data. -/
noncomputable def m9451 : CheckedMaskMove where
  level := 5
  source := 2009149
  destination := 48047
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9452 in the degree row witness data. -/
noncomputable def m9452 : CheckedMaskMove where
  level := 5
  source := 2009613
  destination := 44540
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9453 in the degree row witness data. -/
noncomputable def m9453 : CheckedMaskMove where
  level := 5
  source := 2074685
  destination := 48111
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9454 in the degree row witness data. -/
noncomputable def m9454 : CheckedMaskMove where
  level := 5
  source := 2074685
  destination := 48111
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9455 in the degree row witness data. -/
noncomputable def m9455 : CheckedMaskMove where
  level := 5
  source := 2074685
  destination := 48111
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9456 in the degree row witness data. -/
noncomputable def m9456 : CheckedMaskMove where
  level := 5
  source := 2074685
  destination := 48111
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9457 in the degree row witness data. -/
noncomputable def m9457 : CheckedMaskMove where
  level := 5
  source := 2075149
  destination := 44541
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9458 in the degree row witness data. -/
noncomputable def m9458 : CheckedMaskMove where
  level := 4
  source := 6977
  destination := 693
  witness := ⟨#[5, 0, 2, 1, 4, 3], #[1, 3, 2, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9459 in the degree row witness data. -/
noncomputable def m9459 : CheckedMaskMove where
  level := 4
  source := 6993
  destination := 762
  witness := ⟨#[3, 2, 4, 0, 5, 1], #[3, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9460 in the degree row witness data. -/
noncomputable def m9460 : CheckedMaskMove where
  level := 4
  source := 6997
  destination := 766
  witness := ⟨#[2, 3, 4, 0, 5, 1], #[3, 5, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9461 in the degree row witness data. -/
noncomputable def m9461 : CheckedMaskMove where
  level := 4
  source := 6997
  destination := 766
  witness := ⟨#[3, 2, 4, 0, 5, 1], #[3, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9462 in the degree row witness data. -/
noncomputable def m9462 : CheckedMaskMove where
  level := 4
  source := 15169
  destination := 695
  witness := ⟨#[4, 1, 3, 0, 5, 2], #[3, 1, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9463 in the degree row witness data. -/
noncomputable def m9463 : CheckedMaskMove where
  level := 4
  source := 15185
  destination := 763
  witness := ⟨#[3, 2, 4, 0, 5, 1], #[3, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9464 in the degree row witness data. -/
noncomputable def m9464 : CheckedMaskMove where
  level := 4
  source := 15189
  destination := 767
  witness := ⟨#[2, 3, 4, 0, 5, 1], #[3, 5, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9465 in the degree row witness data. -/
noncomputable def m9465 : CheckedMaskMove where
  level := 4
  source := 15189
  destination := 767
  witness := ⟨#[3, 2, 4, 0, 5, 1], #[3, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9466 in the degree row witness data. -/
noncomputable def m9466 : CheckedMaskMove where
  level := 4
  source := 18053
  destination := 700
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9467 in the degree row witness data. -/
noncomputable def m9467 : CheckedMaskMove where
  level := 4
  source := 18061
  destination := 701
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9468 in the degree row witness data. -/
noncomputable def m9468 : CheckedMaskMove where
  level := 4
  source := 18069
  destination := 956
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9469 in the degree row witness data. -/
noncomputable def m9469 : CheckedMaskMove where
  level := 4
  source := 18069
  destination := 956
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9470 in the degree row witness data. -/
noncomputable def m9470 : CheckedMaskMove where
  level := 4
  source := 18069
  destination := 956
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9471 in the degree row witness data. -/
noncomputable def m9471 : CheckedMaskMove where
  level := 4
  source := 18069
  destination := 956
  witness := ⟨#[1, 5, 3, 2, 0, 4], #[4, 0, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9472 in the degree row witness data. -/
noncomputable def m9472 : CheckedMaskMove where
  level := 4
  source := 18113
  destination := 693
  witness := ⟨#[4, 1, 3, 2, 0, 5], #[4, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9473 in the degree row witness data. -/
noncomputable def m9473 : CheckedMaskMove where
  level := 4
  source := 18121
  destination := 701
  witness := ⟨#[4, 1, 3, 2, 0, 5], #[4, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9474 in the degree row witness data. -/
noncomputable def m9474 : CheckedMaskMove where
  level := 4
  source := 18125
  destination := 766
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9475 in the degree row witness data. -/
noncomputable def m9475 : CheckedMaskMove where
  level := 4
  source := 18125
  destination := 766
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9476 in the degree row witness data. -/
noncomputable def m9476 : CheckedMaskMove where
  level := 4
  source := 18129
  destination := 1884
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9477 in the degree row witness data. -/
noncomputable def m9477 : CheckedMaskMove where
  level := 4
  source := 18129
  destination := 1884
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9478 in the degree row witness data. -/
noncomputable def m9478 : CheckedMaskMove where
  level := 4
  source := 18129
  destination := 1884
  witness := ⟨#[4, 0, 1, 5, 3, 2], #[1, 2, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9479 in the degree row witness data. -/
noncomputable def m9479 : CheckedMaskMove where
  level := 4
  source := 18129
  destination := 1884
  witness := ⟨#[5, 0, 2, 4, 3, 1], #[1, 5, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9480 in the degree row witness data. -/
noncomputable def m9480 : CheckedMaskMove where
  level := 4
  source := 18133
  destination := 1916
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9481 in the degree row witness data. -/
noncomputable def m9481 : CheckedMaskMove where
  level := 4
  source := 18133
  destination := 1916
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9482 in the degree row witness data. -/
noncomputable def m9482 : CheckedMaskMove where
  level := 4
  source := 18181
  destination := 1880
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9483 in the degree row witness data. -/
noncomputable def m9483 : CheckedMaskMove where
  level := 4
  source := 18181
  destination := 1880
  witness := ⟨#[1, 3, 0, 5, 4, 2], #[2, 0, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9484 in the degree row witness data. -/
noncomputable def m9484 : CheckedMaskMove where
  level := 4
  source := 18181
  destination := 1880
  witness := ⟨#[3, 1, 4, 2, 0, 5], #[4, 1, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9485 in the degree row witness data. -/
noncomputable def m9485 : CheckedMaskMove where
  level := 4
  source := 18181
  destination := 1880
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9486 in the degree row witness data. -/
noncomputable def m9486 : CheckedMaskMove where
  level := 4
  source := 18181
  destination := 1880
  witness := ⟨#[4, 0, 3, 2, 1, 5], #[1, 4, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9487 in the degree row witness data. -/
noncomputable def m9487 : CheckedMaskMove where
  level := 4
  source := 18181
  destination := 1880
  witness := ⟨#[4, 2, 5, 0, 1, 3], #[3, 4, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9488 in the degree row witness data. -/
noncomputable def m9488 : CheckedMaskMove where
  level := 4
  source := 18181
  destination := 1880
  witness := ⟨#[5, 0, 3, 1, 2, 4], #[1, 3, 4, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9489 in the degree row witness data. -/
noncomputable def m9489 : CheckedMaskMove where
  level := 4
  source := 18181
  destination := 1880
  witness := ⟨#[5, 1, 4, 0, 2, 3], #[3, 1, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9490 in the degree row witness data. -/
noncomputable def m9490 : CheckedMaskMove where
  level := 4
  source := 18189
  destination := 1884
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9491 in the degree row witness data. -/
noncomputable def m9491 : CheckedMaskMove where
  level := 4
  source := 18241
  destination := 700
  witness := ⟨#[5, 0, 1, 4, 2, 3], #[1, 2, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9492 in the degree row witness data. -/
noncomputable def m9492 : CheckedMaskMove where
  level := 4
  source := 18241
  destination := 700
  witness := ⟨#[5, 0, 2, 3, 1, 4], #[1, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9493 in the degree row witness data. -/
noncomputable def m9493 : CheckedMaskMove where
  level := 4
  source := 18245
  destination := 1881
  witness := ⟨#[5, 0, 3, 1, 2, 4], #[1, 3, 4, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9494 in the degree row witness data. -/
noncomputable def m9494 : CheckedMaskMove where
  level := 4
  source := 18245
  destination := 1881
  witness := ⟨#[5, 1, 4, 0, 2, 3], #[3, 1, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9495 in the degree row witness data. -/
noncomputable def m9495 : CheckedMaskMove where
  level := 4
  source := 18249
  destination := 956
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9496 in the degree row witness data. -/
noncomputable def m9496 : CheckedMaskMove where
  level := 4
  source := 18253
  destination := 1916
  witness := ⟨#[3, 1, 4, 2, 0, 5], #[4, 1, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9497 in the degree row witness data. -/
noncomputable def m9497 : CheckedMaskMove where
  level := 4
  source := 18253
  destination := 1916
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9498 in the degree row witness data. -/
noncomputable def m9498 : CheckedMaskMove where
  level := 4
  source := 22157
  destination := 703
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9499 in the degree row witness data. -/
noncomputable def m9499 : CheckedMaskMove where
  level := 4
  source := 22157
  destination := 703
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9500 in the degree row witness data. -/
noncomputable def m9500 : CheckedMaskMove where
  level := 4
  source := 22165
  destination := 958
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9501 in the degree row witness data. -/
noncomputable def m9501 : CheckedMaskMove where
  level := 4
  source := 22165
  destination := 958
  witness := ⟨#[1, 5, 3, 2, 0, 4], #[4, 0, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9502 in the degree row witness data. -/
noncomputable def m9502 : CheckedMaskMove where
  level := 4
  source := 22217
  destination := 703
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9503 in the degree row witness data. -/
noncomputable def m9503 : CheckedMaskMove where
  level := 4
  source := 22217
  destination := 703
  witness := ⟨#[4, 1, 3, 2, 0, 5], #[4, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9504 in the degree row witness data. -/
noncomputable def m9504 : CheckedMaskMove where
  level := 4
  source := 22221
  destination := 767
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9505 in the degree row witness data. -/
noncomputable def m9505 : CheckedMaskMove where
  level := 4
  source := 22221
  destination := 767
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9506 in the degree row witness data. -/
noncomputable def m9506 : CheckedMaskMove where
  level := 4
  source := 22225
  destination := 1885
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9507 in the degree row witness data. -/
noncomputable def m9507 : CheckedMaskMove where
  level := 4
  source := 22229
  destination := 1917
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9508 in the degree row witness data. -/
noncomputable def m9508 : CheckedMaskMove where
  level := 4
  source := 22277
  destination := 1881
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9509 in the degree row witness data. -/
noncomputable def m9509 : CheckedMaskMove where
  level := 4
  source := 22277
  destination := 1881
  witness := ⟨#[4, 2, 5, 0, 1, 3], #[3, 4, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9510 in the degree row witness data. -/
noncomputable def m9510 : CheckedMaskMove where
  level := 4
  source := 22285
  destination := 1885
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9511 in the degree row witness data. -/
noncomputable def m9511 : CheckedMaskMove where
  level := 4
  source := 22337
  destination := 762
  witness := ⟨#[5, 0, 3, 2, 1, 4], #[1, 4, 3, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9512 in the degree row witness data. -/
noncomputable def m9512 : CheckedMaskMove where
  level := 4
  source := 22341
  destination := 1883
  witness := ⟨#[4, 2, 5, 0, 1, 3], #[3, 4, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9513 in the degree row witness data. -/
noncomputable def m9513 : CheckedMaskMove where
  level := 4
  source := 22341
  destination := 1883
  witness := ⟨#[5, 1, 4, 0, 2, 3], #[3, 1, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9514 in the degree row witness data. -/
noncomputable def m9514 : CheckedMaskMove where
  level := 4
  source := 22345
  destination := 958
  witness := ⟨#[4, 1, 3, 2, 0, 5], #[4, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9515 in the degree row witness data. -/
noncomputable def m9515 : CheckedMaskMove where
  level := 4
  source := 22349
  destination := 1917
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9516 in the degree row witness data. -/
noncomputable def m9516 : CheckedMaskMove where
  level := 4
  source := 23361
  destination := 954
  witness := ⟨#[3, 2, 4, 0, 5, 1], #[3, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9517 in the degree row witness data. -/
noncomputable def m9517 : CheckedMaskMove where
  level := 4
  source := 23377
  destination := 958
  witness := ⟨#[3, 2, 4, 1, 5, 0], #[5, 3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9518 in the degree row witness data. -/
noncomputable def m9518 : CheckedMaskMove where
  level := 4
  source := 23377
  destination := 958
  witness := ⟨#[3, 2, 5, 1, 4, 0], #[5, 3, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9519 in the degree row witness data. -/
noncomputable def m9519 : CheckedMaskMove where
  level := 4
  source := 23381
  destination := 1022
  witness := ⟨#[2, 3, 4, 0, 5, 1], #[3, 5, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9520 in the degree row witness data. -/
noncomputable def m9520 : CheckedMaskMove where
  level := 4
  source := 23381
  destination := 1022
  witness := ⟨#[2, 3, 4, 1, 5, 0], #[5, 3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9521 in the degree row witness data. -/
noncomputable def m9521 : CheckedMaskMove where
  level := 4
  source := 23381
  destination := 1022
  witness := ⟨#[3, 2, 4, 0, 5, 1], #[3, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9522 in the degree row witness data. -/
noncomputable def m9522 : CheckedMaskMove where
  level := 4
  source := 23381
  destination := 1022
  witness := ⟨#[3, 2, 4, 1, 5, 0], #[5, 3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9523 in the degree row witness data. -/
noncomputable def m9523 : CheckedMaskMove where
  level := 4
  source := 26245
  destination := 956
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9524 in the degree row witness data. -/
noncomputable def m9524 : CheckedMaskMove where
  level := 4
  source := 26245
  destination := 956
  witness := ⟨#[3, 2, 5, 0, 1, 4], #[3, 4, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9525 in the degree row witness data. -/
noncomputable def m9525 : CheckedMaskMove where
  level := 4
  source := 26253
  destination := 958
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9526 in the degree row witness data. -/
noncomputable def m9526 : CheckedMaskMove where
  level := 4
  source := 26253
  destination := 958
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9527 in the degree row witness data. -/
noncomputable def m9527 : CheckedMaskMove where
  level := 4
  source := 26261
  destination := 1916
  witness := ⟨#[1, 5, 4, 2, 0, 3], #[4, 0, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9528 in the degree row witness data. -/
noncomputable def m9528 : CheckedMaskMove where
  level := 4
  source := 26261
  destination := 1916
  witness := ⟨#[2, 4, 5, 1, 0, 3], #[4, 3, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9529 in the degree row witness data. -/
noncomputable def m9529 : CheckedMaskMove where
  level := 4
  source := 26305
  destination := 954
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9530 in the degree row witness data. -/
noncomputable def m9530 : CheckedMaskMove where
  level := 4
  source := 26305
  destination := 954
  witness := ⟨#[3, 2, 5, 0, 1, 4], #[3, 4, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9531 in the degree row witness data. -/
noncomputable def m9531 : CheckedMaskMove where
  level := 4
  source := 26305
  destination := 954
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9532 in the degree row witness data. -/
noncomputable def m9532 : CheckedMaskMove where
  level := 4
  source := 26309
  destination := 958
  witness := ⟨#[3, 2, 5, 0, 1, 4], #[3, 4, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9533 in the degree row witness data. -/
noncomputable def m9533 : CheckedMaskMove where
  level := 4
  source := 26313
  destination := 958
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9534 in the degree row witness data. -/
noncomputable def m9534 : CheckedMaskMove where
  level := 4
  source := 26313
  destination := 958
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9535 in the degree row witness data. -/
noncomputable def m9535 : CheckedMaskMove where
  level := 4
  source := 26317
  destination := 1022
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9536 in the degree row witness data. -/
noncomputable def m9536 : CheckedMaskMove where
  level := 4
  source := 26317
  destination := 1022
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9537 in the degree row witness data. -/
noncomputable def m9537 : CheckedMaskMove where
  level := 4
  source := 26317
  destination := 1022
  witness := ⟨#[2, 3, 5, 0, 1, 4], #[3, 4, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9538 in the degree row witness data. -/
noncomputable def m9538 : CheckedMaskMove where
  level := 4
  source := 26317
  destination := 1022
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9539 in the degree row witness data. -/
noncomputable def m9539 : CheckedMaskMove where
  level := 4
  source := 26317
  destination := 1022
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9540 in the degree row witness data. -/
noncomputable def m9540 : CheckedMaskMove where
  level := 4
  source := 26317
  destination := 1022
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9541 in the degree row witness data. -/
noncomputable def m9541 : CheckedMaskMove where
  level := 4
  source := 26317
  destination := 1022
  witness := ⟨#[3, 2, 5, 0, 1, 4], #[3, 4, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9542 in the degree row witness data. -/
noncomputable def m9542 : CheckedMaskMove where
  level := 4
  source := 26321
  destination := 2012
  witness := ⟨#[2, 3, 5, 0, 1, 4], #[3, 4, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9543 in the degree row witness data. -/
noncomputable def m9543 : CheckedMaskMove where
  level := 4
  source := 26321
  destination := 2012
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9544 in the degree row witness data. -/
noncomputable def m9544 : CheckedMaskMove where
  level := 4
  source := 26321
  destination := 2012
  witness := ⟨#[2, 4, 5, 0, 1, 3], #[3, 4, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9545 in the degree row witness data. -/
noncomputable def m9545 : CheckedMaskMove where
  level := 4
  source := 26321
  destination := 2012
  witness := ⟨#[2, 4, 5, 1, 0, 3], #[4, 3, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9546 in the degree row witness data. -/
noncomputable def m9546 : CheckedMaskMove where
  level := 4
  source := 26321
  destination := 2012
  witness := ⟨#[5, 0, 2, 3, 4, 1], #[1, 5, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9547 in the degree row witness data. -/
noncomputable def m9547 : CheckedMaskMove where
  level := 4
  source := 26321
  destination := 2012
  witness := ⟨#[5, 0, 2, 4, 3, 1], #[1, 5, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9548 in the degree row witness data. -/
noncomputable def m9548 : CheckedMaskMove where
  level := 4
  source := 26321
  destination := 2012
  witness := ⟨#[5, 1, 2, 3, 4, 0], #[5, 1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9549 in the degree row witness data. -/
noncomputable def m9549 : CheckedMaskMove where
  level := 4
  source := 26321
  destination := 2012
  witness := ⟨#[5, 1, 2, 4, 3, 0], #[5, 1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9550 in the degree row witness data. -/
noncomputable def m9550 : CheckedMaskMove where
  level := 4
  source := 26325
  destination := 2014
  witness := ⟨#[2, 3, 5, 0, 1, 4], #[3, 4, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9551 in the degree row witness data. -/
noncomputable def m9551 : CheckedMaskMove where
  level := 4
  source := 26325
  destination := 2014
  witness := ⟨#[2, 4, 5, 0, 1, 3], #[3, 4, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9552 in the degree row witness data. -/
noncomputable def m9552 : CheckedMaskMove where
  level := 4
  source := 26373
  destination := 1884
  witness := ⟨#[1, 5, 2, 3, 4, 0], #[5, 0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9553 in the degree row witness data. -/
noncomputable def m9553 : CheckedMaskMove where
  level := 4
  source := 26373
  destination := 1884
  witness := ⟨#[2, 4, 1, 3, 5, 0], #[5, 2, 0, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9554 in the degree row witness data. -/
noncomputable def m9554 : CheckedMaskMove where
  level := 4
  source := 26373
  destination := 1884
  witness := ⟨#[4, 2, 5, 0, 1, 3], #[3, 4, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9555 in the degree row witness data. -/
noncomputable def m9555 : CheckedMaskMove where
  level := 4
  source := 26373
  destination := 1884
  witness := ⟨#[5, 1, 4, 0, 2, 3], #[3, 1, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9556 in the degree row witness data. -/
noncomputable def m9556 : CheckedMaskMove where
  level := 4
  source := 26381
  destination := 2012
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9557 in the degree row witness data. -/
noncomputable def m9557 : CheckedMaskMove where
  level := 4
  source := 26381
  destination := 2012
  witness := ⟨#[3, 2, 5, 0, 1, 4], #[3, 4, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9558 in the degree row witness data. -/
noncomputable def m9558 : CheckedMaskMove where
  level := 4
  source := 26433
  destination := 1749
  witness := ⟨#[5, 0, 2, 3, 4, 1], #[1, 5, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9559 in the degree row witness data. -/
noncomputable def m9559 : CheckedMaskMove where
  level := 4
  source := 26433
  destination := 1749
  witness := ⟨#[5, 0, 4, 1, 2, 3], #[1, 3, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9560 in the degree row witness data. -/
noncomputable def m9560 : CheckedMaskMove where
  level := 4
  source := 26437
  destination := 1885
  witness := ⟨#[5, 1, 4, 0, 2, 3], #[3, 1, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9561 in the degree row witness data. -/
noncomputable def m9561 : CheckedMaskMove where
  level := 4
  source := 26441
  destination := 1916
  witness := ⟨#[5, 1, 4, 2, 0, 3], #[4, 1, 3, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9562 in the degree row witness data. -/
noncomputable def m9562 : CheckedMaskMove where
  level := 4
  source := 26445
  destination := 2014
  witness := ⟨#[3, 2, 5, 0, 1, 4], #[3, 4, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9563 in the degree row witness data. -/
noncomputable def m9563 : CheckedMaskMove where
  level := 4
  source := 30341
  destination := 957
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9564 in the degree row witness data. -/
noncomputable def m9564 : CheckedMaskMove where
  level := 4
  source := 30341
  destination := 957
  witness := ⟨#[3, 2, 5, 0, 1, 4], #[3, 4, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9565 in the degree row witness data. -/
noncomputable def m9565 : CheckedMaskMove where
  level := 4
  source := 30349
  destination := 959
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9566 in the degree row witness data. -/
noncomputable def m9566 : CheckedMaskMove where
  level := 4
  source := 30349
  destination := 959
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9567 in the degree row witness data. -/
noncomputable def m9567 : CheckedMaskMove where
  level := 4
  source := 30357
  destination := 1917
  witness := ⟨#[2, 4, 5, 1, 0, 3], #[4, 3, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9568 in the degree row witness data. -/
noncomputable def m9568 : CheckedMaskMove where
  level := 4
  source := 30401
  destination := 955
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9569 in the degree row witness data. -/
noncomputable def m9569 : CheckedMaskMove where
  level := 4
  source := 30401
  destination := 955
  witness := ⟨#[3, 2, 5, 0, 1, 4], #[3, 4, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9570 in the degree row witness data. -/
noncomputable def m9570 : CheckedMaskMove where
  level := 4
  source := 30401
  destination := 955
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9571 in the degree row witness data. -/
noncomputable def m9571 : CheckedMaskMove where
  level := 4
  source := 30405
  destination := 959
  witness := ⟨#[3, 2, 5, 0, 1, 4], #[3, 4, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9572 in the degree row witness data. -/
noncomputable def m9572 : CheckedMaskMove where
  level := 4
  source := 30409
  destination := 959
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9573 in the degree row witness data. -/
noncomputable def m9573 : CheckedMaskMove where
  level := 4
  source := 30409
  destination := 959
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9574 in the degree row witness data. -/
noncomputable def m9574 : CheckedMaskMove where
  level := 4
  source := 30413
  destination := 1023
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9575 in the degree row witness data. -/
noncomputable def m9575 : CheckedMaskMove where
  level := 4
  source := 30413
  destination := 1023
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9576 in the degree row witness data. -/
noncomputable def m9576 : CheckedMaskMove where
  level := 4
  source := 30413
  destination := 1023
  witness := ⟨#[2, 3, 5, 0, 1, 4], #[3, 4, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9577 in the degree row witness data. -/
noncomputable def m9577 : CheckedMaskMove where
  level := 4
  source := 30413
  destination := 1023
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9578 in the degree row witness data. -/
noncomputable def m9578 : CheckedMaskMove where
  level := 4
  source := 30413
  destination := 1023
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9579 in the degree row witness data. -/
noncomputable def m9579 : CheckedMaskMove where
  level := 4
  source := 30413
  destination := 1023
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9580 in the degree row witness data. -/
noncomputable def m9580 : CheckedMaskMove where
  level := 4
  source := 30413
  destination := 1023
  witness := ⟨#[3, 2, 5, 0, 1, 4], #[3, 4, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9581 in the degree row witness data. -/
noncomputable def m9581 : CheckedMaskMove where
  level := 4
  source := 30417
  destination := 2013
  witness := ⟨#[2, 3, 5, 0, 1, 4], #[3, 4, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9582 in the degree row witness data. -/
noncomputable def m9582 : CheckedMaskMove where
  level := 4
  source := 30417
  destination := 2013
  witness := ⟨#[2, 3, 5, 1, 0, 4], #[4, 3, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9583 in the degree row witness data. -/
noncomputable def m9583 : CheckedMaskMove where
  level := 4
  source := 30417
  destination := 2013
  witness := ⟨#[2, 4, 5, 0, 1, 3], #[3, 4, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9584 in the degree row witness data. -/
noncomputable def m9584 : CheckedMaskMove where
  level := 4
  source := 30417
  destination := 2013
  witness := ⟨#[2, 4, 5, 1, 0, 3], #[4, 3, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9585 in the degree row witness data. -/
noncomputable def m9585 : CheckedMaskMove where
  level := 4
  source := 30421
  destination := 2015
  witness := ⟨#[2, 3, 5, 0, 1, 4], #[3, 4, 0, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9586 in the degree row witness data. -/
noncomputable def m9586 : CheckedMaskMove where
  level := 4
  source := 30421
  destination := 2015
  witness := ⟨#[2, 4, 5, 0, 1, 3], #[3, 4, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9587 in the degree row witness data. -/
noncomputable def m9587 : CheckedMaskMove where
  level := 4
  source := 30469
  destination := 1885
  witness := ⟨#[4, 2, 5, 0, 1, 3], #[3, 4, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9588 in the degree row witness data. -/
noncomputable def m9588 : CheckedMaskMove where
  level := 4
  source := 30477
  destination := 2013
  witness := ⟨#[3, 2, 5, 0, 1, 4], #[3, 4, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9589 in the degree row witness data. -/
noncomputable def m9589 : CheckedMaskMove where
  level := 4
  source := 30529
  destination := 1781
  witness := ⟨#[5, 0, 4, 1, 2, 3], #[1, 3, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9590 in the degree row witness data. -/
noncomputable def m9590 : CheckedMaskMove where
  level := 4
  source := 30533
  destination := 1887
  witness := ⟨#[4, 2, 5, 0, 1, 3], #[3, 4, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9591 in the degree row witness data. -/
noncomputable def m9591 : CheckedMaskMove where
  level := 4
  source := 30533
  destination := 1887
  witness := ⟨#[5, 1, 4, 0, 2, 3], #[3, 1, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9592 in the degree row witness data. -/
noncomputable def m9592 : CheckedMaskMove where
  level := 4
  source := 30537
  destination := 1917
  witness := ⟨#[4, 2, 5, 1, 0, 3], #[4, 3, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9593 in the degree row witness data. -/
noncomputable def m9593 : CheckedMaskMove where
  level := 4
  source := 30541
  destination := 2015
  witness := ⟨#[3, 2, 5, 0, 1, 4], #[3, 4, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9594 in the degree row witness data. -/
noncomputable def m9594 : CheckedMaskMove where
  level := 4
  source := 31553
  destination := 955
  witness := ⟨#[3, 2, 4, 0, 5, 1], #[3, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9595 in the degree row witness data. -/
noncomputable def m9595 : CheckedMaskMove where
  level := 4
  source := 31569
  destination := 959
  witness := ⟨#[3, 2, 4, 1, 5, 0], #[5, 3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9596 in the degree row witness data. -/
noncomputable def m9596 : CheckedMaskMove where
  level := 4
  source := 31569
  destination := 959
  witness := ⟨#[3, 2, 5, 1, 4, 0], #[5, 3, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9597 in the degree row witness data. -/
noncomputable def m9597 : CheckedMaskMove where
  level := 4
  source := 31573
  destination := 1023
  witness := ⟨#[2, 3, 4, 0, 5, 1], #[3, 5, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9598 in the degree row witness data. -/
noncomputable def m9598 : CheckedMaskMove where
  level := 4
  source := 31573
  destination := 1023
  witness := ⟨#[2, 3, 4, 1, 5, 0], #[5, 3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9599 in the degree row witness data. -/
noncomputable def m9599 : CheckedMaskMove where
  level := 4
  source := 31573
  destination := 1023
  witness := ⟨#[3, 2, 4, 0, 5, 1], #[3, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end
