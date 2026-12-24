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

/- ENReplay.RowMoves000325.P002 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 800 in the degree row witness data. -/
noncomputable def m800 : CheckedMaskMove where
  level := 4
  source := 4559
  destination := 759
  witness := ⟨#[1, 0, 4, 3, 2, 5], #[1, 0, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 801 in the degree row witness data. -/
noncomputable def m801 : CheckedMaskMove where
  level := 4
  source := 8643
  destination := 663
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 802 in the degree row witness data. -/
noncomputable def m802 : CheckedMaskMove where
  level := 4
  source := 8647
  destination := 695
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 803 in the degree row witness data. -/
noncomputable def m803 : CheckedMaskMove where
  level := 4
  source := 8651
  destination := 761
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 804 in the degree row witness data. -/
noncomputable def m804 : CheckedMaskMove where
  level := 4
  source := 8651
  destination := 761
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 805 in the degree row witness data. -/
noncomputable def m805 : CheckedMaskMove where
  level := 4
  source := 8655
  destination := 763
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 806 in the degree row witness data. -/
noncomputable def m806 : CheckedMaskMove where
  level := 4
  source := 12507
  destination := 766
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 807 in the degree row witness data. -/
noncomputable def m807 : CheckedMaskMove where
  level := 4
  source := 12511
  destination := 767
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 808 in the degree row witness data. -/
noncomputable def m808 : CheckedMaskMove where
  level := 4
  source := 12739
  destination := 923
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 809 in the degree row witness data. -/
noncomputable def m809 : CheckedMaskMove where
  level := 4
  source := 12743
  destination := 955
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 810 in the degree row witness data. -/
noncomputable def m810 : CheckedMaskMove where
  level := 4
  source := 12743
  destination := 955
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 811 in the degree row witness data. -/
noncomputable def m811 : CheckedMaskMove where
  level := 4
  source := 12747
  destination := 1781
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 812 in the degree row witness data. -/
noncomputable def m812 : CheckedMaskMove where
  level := 4
  source := 12751
  destination := 1783
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 813 in the degree row witness data. -/
noncomputable def m813 : CheckedMaskMove where
  level := 4
  source := 12751
  destination := 1783
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 814 in the degree row witness data. -/
noncomputable def m814 : CheckedMaskMove where
  level := 3
  source := 203
  destination := 185
  witness := ⟨#[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 815 in the degree row witness data. -/
noncomputable def m815 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 816 in the degree row witness data. -/
noncomputable def m816 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 817 in the degree row witness data. -/
noncomputable def m817 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 818 in the degree row witness data. -/
noncomputable def m818 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 819 in the degree row witness data. -/
noncomputable def m819 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 820 in the degree row witness data. -/
noncomputable def m820 : CheckedMaskMove where
  level := 3
  source := 391
  destination := 59
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 821 in the degree row witness data. -/
noncomputable def m821 : CheckedMaskMove where
  level := 3
  source := 707
  destination := 220
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 822 in the degree row witness data. -/
noncomputable def m822 : CheckedMaskMove where
  level := 3
  source := 707
  destination := 220
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 823 in the degree row witness data. -/
noncomputable def m823 : CheckedMaskMove where
  level := 3
  source := 707
  destination := 220
  witness := ⟨#[2, 3, 1, 4, 0], #[4, 2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 824 in the degree row witness data. -/
noncomputable def m824 : CheckedMaskMove where
  level := 3
  source := 715
  destination := 221
  witness := ⟨#[1, 4, 2, 3, 0], #[4, 0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 825 in the degree row witness data. -/
noncomputable def m825 : CheckedMaskMove where
  level := 3
  source := 903
  destination := 187
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 826 in the degree row witness data. -/
noncomputable def m826 : CheckedMaskMove where
  level := 3
  source := 903
  destination := 187
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 827 in the degree row witness data. -/
noncomputable def m827 : CheckedMaskMove where
  level := 4
  source := 667
  destination := 663
  witness := ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 828 in the degree row witness data. -/
noncomputable def m828 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 829 in the degree row witness data. -/
noncomputable def m829 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 830 in the degree row witness data. -/
noncomputable def m830 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 831 in the degree row witness data. -/
noncomputable def m831 : CheckedMaskMove where
  level := 4
  source := 899
  destination := 122
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 832 in the degree row witness data. -/
noncomputable def m832 : CheckedMaskMove where
  level := 4
  source := 903
  destination := 633
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 833 in the degree row witness data. -/
noncomputable def m833 : CheckedMaskMove where
  level := 4
  source := 903
  destination := 633
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 834 in the degree row witness data. -/
noncomputable def m834 : CheckedMaskMove where
  level := 4
  source := 907
  destination := 694
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 835 in the degree row witness data. -/
noncomputable def m835 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 836 in the degree row witness data. -/
noncomputable def m836 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 837 in the degree row witness data. -/
noncomputable def m837 : CheckedMaskMove where
  level := 4
  source := 4995
  destination := 700
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 838 in the degree row witness data. -/
noncomputable def m838 : CheckedMaskMove where
  level := 4
  source := 4995
  destination := 700
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 839 in the degree row witness data. -/
noncomputable def m839 : CheckedMaskMove where
  level := 4
  source := 4999
  destination := 762
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 840 in the degree row witness data. -/
noncomputable def m840 : CheckedMaskMove where
  level := 4
  source := 5003
  destination := 1749
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 841 in the degree row witness data. -/
noncomputable def m841 : CheckedMaskMove where
  level := 4
  source := 5003
  destination := 1749
  witness := ⟨#[3, 0, 2, 4, 1, 5], #[1, 4, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 842 in the degree row witness data. -/
noncomputable def m842 : CheckedMaskMove where
  level := 4
  source := 5007
  destination := 1781
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 843 in the degree row witness data. -/
noncomputable def m843 : CheckedMaskMove where
  level := 4
  source := 8859
  destination := 926
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 844 in the degree row witness data. -/
noncomputable def m844 : CheckedMaskMove where
  level := 4
  source := 8859
  destination := 926
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 845 in the degree row witness data. -/
noncomputable def m845 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 846 in the degree row witness data. -/
noncomputable def m846 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 847 in the degree row witness data. -/
noncomputable def m847 : CheckedMaskMove where
  level := 4
  source := 9091
  destination := 700
  witness := ⟨#[3, 0, 2, 1, 5, 4], #[1, 3, 2, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 848 in the degree row witness data. -/
noncomputable def m848 : CheckedMaskMove where
  level := 4
  source := 9091
  destination := 700
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 849 in the degree row witness data. -/
noncomputable def m849 : CheckedMaskMove where
  level := 4
  source := 9095
  destination := 762
  witness := ⟨#[2, 0, 3, 1, 5, 4], #[1, 3, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 850 in the degree row witness data. -/
noncomputable def m850 : CheckedMaskMove where
  level := 4
  source := 9099
  destination := 1881
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 851 in the degree row witness data. -/
noncomputable def m851 : CheckedMaskMove where
  level := 4
  source := 9099
  destination := 1881
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 852 in the degree row witness data. -/
noncomputable def m852 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 853 in the degree row witness data. -/
noncomputable def m853 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 2, 5, 1, 4, 3], #[0, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 854 in the degree row witness data. -/
noncomputable def m854 : CheckedMaskMove where
  level := 4
  source := 12955
  destination := 958
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 855 in the degree row witness data. -/
noncomputable def m855 : CheckedMaskMove where
  level := 4
  source := 12959
  destination := 959
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 856 in the degree row witness data. -/
noncomputable def m856 : CheckedMaskMove where
  level := 4
  source := 13187
  destination := 956
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 857 in the degree row witness data. -/
noncomputable def m857 : CheckedMaskMove where
  level := 4
  source := 13187
  destination := 956
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 858 in the degree row witness data. -/
noncomputable def m858 : CheckedMaskMove where
  level := 4
  source := 13191
  destination := 958
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 859 in the degree row witness data. -/
noncomputable def m859 : CheckedMaskMove where
  level := 4
  source := 13195
  destination := 1916
  witness := ⟨#[1, 2, 5, 0, 3, 4], #[3, 0, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 860 in the degree row witness data. -/
noncomputable def m860 : CheckedMaskMove where
  level := 4
  source := 13195
  destination := 1916
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 861 in the degree row witness data. -/
noncomputable def m861 : CheckedMaskMove where
  level := 4
  source := 13199
  destination := 1917
  witness := ⟨#[1, 2, 5, 0, 3, 4], #[3, 0, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 862 in the degree row witness data. -/
noncomputable def m862 : CheckedMaskMove where
  level := 3
  source := 391
  destination := 59
  witness := ⟨#[1, 3, 0, 2, 4], #[2, 0, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 863 in the degree row witness data. -/
noncomputable def m863 : CheckedMaskMove where
  level := 3
  source := 419
  destination := 62
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 864 in the degree row witness data. -/
noncomputable def m864 : CheckedMaskMove where
  level := 3
  source := 419
  destination := 62
  witness := ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 865 in the degree row witness data. -/
noncomputable def m865 : CheckedMaskMove where
  level := 3
  source := 423
  destination := 187
  witness := ⟨#[1, 3, 0, 2, 4], #[2, 0, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 866 in the degree row witness data. -/
noncomputable def m866 : CheckedMaskMove where
  level := 3
  source := 747
  destination := 254
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 867 in the degree row witness data. -/
noncomputable def m867 : CheckedMaskMove where
  level := 3
  source := 747
  destination := 254
  witness := ⟨#[1, 3, 4, 0, 2], #[3, 0, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 868 in the degree row witness data. -/
noncomputable def m868 : CheckedMaskMove where
  level := 3
  source := 751
  destination := 255
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 869 in the degree row witness data. -/
noncomputable def m869 : CheckedMaskMove where
  level := 3
  source := 931
  destination := 221
  witness := ⟨#[2, 3, 1, 0, 4], #[3, 2, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 870 in the degree row witness data. -/
noncomputable def m870 : CheckedMaskMove where
  level := 3
  source := 931
  destination := 221
  witness := ⟨#[3, 2, 0, 1, 4], #[2, 3, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 871 in the degree row witness data. -/
noncomputable def m871 : CheckedMaskMove where
  level := 3
  source := 935
  destination := 223
  witness := ⟨#[1, 4, 2, 0, 3], #[3, 0, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 872 in the degree row witness data. -/
noncomputable def m872 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 873 in the degree row witness data. -/
noncomputable def m873 : CheckedMaskMove where
  level := 4
  source := 963
  destination := 126
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 874 in the degree row witness data. -/
noncomputable def m874 : CheckedMaskMove where
  level := 4
  source := 963
  destination := 126
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 875 in the degree row witness data. -/
noncomputable def m875 : CheckedMaskMove where
  level := 4
  source := 967
  destination := 635
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 876 in the degree row witness data. -/
noncomputable def m876 : CheckedMaskMove where
  level := 4
  source := 971
  destination := 701
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 877 in the degree row witness data. -/
noncomputable def m877 : CheckedMaskMove where
  level := 4
  source := 975
  destination := 763
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 878 in the degree row witness data. -/
noncomputable def m878 : CheckedMaskMove where
  level := 4
  source := 4827
  destination := 766
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 879 in the degree row witness data. -/
noncomputable def m879 : CheckedMaskMove where
  level := 4
  source := 4831
  destination := 767
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 880 in the degree row witness data. -/
noncomputable def m880 : CheckedMaskMove where
  level := 4
  source := 5059
  destination := 701
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 881 in the degree row witness data. -/
noncomputable def m881 : CheckedMaskMove where
  level := 4
  source := 5063
  destination := 763
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 882 in the degree row witness data. -/
noncomputable def m882 : CheckedMaskMove where
  level := 4
  source := 5067
  destination := 1751
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 883 in the degree row witness data. -/
noncomputable def m883 : CheckedMaskMove where
  level := 4
  source := 5067
  destination := 1751
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 884 in the degree row witness data. -/
noncomputable def m884 : CheckedMaskMove where
  level := 4
  source := 5071
  destination := 1783
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 885 in the degree row witness data. -/
noncomputable def m885 : CheckedMaskMove where
  level := 4
  source := 8923
  destination := 958
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 886 in the degree row witness data. -/
noncomputable def m886 : CheckedMaskMove where
  level := 4
  source := 8927
  destination := 959
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 887 in the degree row witness data. -/
noncomputable def m887 : CheckedMaskMove where
  level := 4
  source := 9155
  destination := 701
  witness := ⟨#[3, 0, 2, 1, 5, 4], #[1, 3, 2, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 888 in the degree row witness data. -/
noncomputable def m888 : CheckedMaskMove where
  level := 4
  source := 9159
  destination := 763
  witness := ⟨#[2, 0, 3, 1, 5, 4], #[1, 3, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 889 in the degree row witness data. -/
noncomputable def m889 : CheckedMaskMove where
  level := 4
  source := 9163
  destination := 1883
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 890 in the degree row witness data. -/
noncomputable def m890 : CheckedMaskMove where
  level := 4
  source := 9163
  destination := 1883
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 891 in the degree row witness data. -/
noncomputable def m891 : CheckedMaskMove where
  level := 4
  source := 9167
  destination := 1915
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 892 in the degree row witness data. -/
noncomputable def m892 : CheckedMaskMove where
  level := 4
  source := 9167
  destination := 1915
  witness := ⟨#[0, 2, 5, 1, 4, 3], #[0, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 893 in the degree row witness data. -/
noncomputable def m893 : CheckedMaskMove where
  level := 4
  source := 9167
  destination := 1915
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 894 in the degree row witness data. -/
noncomputable def m894 : CheckedMaskMove where
  level := 4
  source := 9167
  destination := 1915
  witness := ⟨#[1, 2, 5, 0, 3, 4], #[3, 0, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 895 in the degree row witness data. -/
noncomputable def m895 : CheckedMaskMove where
  level := 4
  source := 13019
  destination := 1022
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 896 in the degree row witness data. -/
noncomputable def m896 : CheckedMaskMove where
  level := 4
  source := 13019
  destination := 1022
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 897 in the degree row witness data. -/
noncomputable def m897 : CheckedMaskMove where
  level := 4
  source := 13019
  destination := 1022
  witness := ⟨#[1, 2, 5, 0, 3, 4], #[3, 0, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 898 in the degree row witness data. -/
noncomputable def m898 : CheckedMaskMove where
  level := 4
  source := 13023
  destination := 1023
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 899 in the degree row witness data. -/
noncomputable def m899 : CheckedMaskMove where
  level := 4
  source := 13023
  destination := 1023
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 900 in the degree row witness data. -/
noncomputable def m900 : CheckedMaskMove where
  level := 4
  source := 13251
  destination := 957
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 901 in the degree row witness data. -/
noncomputable def m901 : CheckedMaskMove where
  level := 4
  source := 13251
  destination := 957
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 902 in the degree row witness data. -/
noncomputable def m902 : CheckedMaskMove where
  level := 4
  source := 13255
  destination := 959
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 903 in the degree row witness data. -/
noncomputable def m903 : CheckedMaskMove where
  level := 4
  source := 13259
  destination := 1917
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 904 in the degree row witness data. -/
noncomputable def m904 : CheckedMaskMove where
  level := 4
  source := 13263
  destination := 1919
  witness := ⟨#[1, 2, 5, 0, 3, 4], #[3, 0, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 905 in the degree row witness data. -/
noncomputable def m905 : CheckedMaskMove where
  level := 4
  source := 13263
  destination := 1919
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 906 in the degree row witness data. -/
noncomputable def m906 : CheckedMaskMove where
  level := 3
  source := 423
  destination := 187
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 907 in the degree row witness data. -/
noncomputable def m907 : CheckedMaskMove where
  level := 3
  source := 751
  destination := 255
  witness := ⟨#[1, 3, 4, 0, 2], #[3, 0, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 908 in the degree row witness data. -/
noncomputable def m908 : CheckedMaskMove where
  level := 3
  source := 935
  destination := 223
  witness := ⟨#[2, 3, 1, 0, 4], #[3, 2, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 909 in the degree row witness data. -/
noncomputable def m909 : CheckedMaskMove where
  level := 4
  source := 335
  destination := 123
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 910 in the degree row witness data. -/
noncomputable def m910 : CheckedMaskMove where
  level := 4
  source := 335
  destination := 123
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 911 in the degree row witness data. -/
noncomputable def m911 : CheckedMaskMove where
  level := 4
  source := 351
  destination := 127
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 912 in the degree row witness data. -/
noncomputable def m912 : CheckedMaskMove where
  level := 4
  source := 351
  destination := 127
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 913 in the degree row witness data. -/
noncomputable def m913 : CheckedMaskMove where
  level := 4
  source := 351
  destination := 127
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 914 in the degree row witness data. -/
noncomputable def m914 : CheckedMaskMove where
  level := 4
  source := 967
  destination := 635
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 915 in the degree row witness data. -/
noncomputable def m915 : CheckedMaskMove where
  level := 4
  source := 2127
  destination := 663
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 916 in the degree row witness data. -/
noncomputable def m916 : CheckedMaskMove where
  level := 4
  source := 5071
  destination := 1783
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 917 in the degree row witness data. -/
noncomputable def m917 : CheckedMaskMove where
  level := 4
  source := 8527
  destination := 635
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 918 in the degree row witness data. -/
noncomputable def m918 : CheckedMaskMove where
  level := 4
  source := 8527
  destination := 635
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 919 in the degree row witness data. -/
noncomputable def m919 : CheckedMaskMove where
  level := 4
  source := 8527
  destination := 635
  witness := ⟨#[0, 2, 4, 1, 5, 3], #[0, 3, 1, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 920 in the degree row witness data. -/
noncomputable def m920 : CheckedMaskMove where
  level := 4
  source := 8543
  destination := 639
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 921 in the degree row witness data. -/
noncomputable def m921 : CheckedMaskMove where
  level := 4
  source := 8543
  destination := 639
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 922 in the degree row witness data. -/
noncomputable def m922 : CheckedMaskMove where
  level := 4
  source := 8543
  destination := 639
  witness := ⟨#[0, 2, 4, 1, 5, 3], #[0, 3, 1, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 923 in the degree row witness data. -/
noncomputable def m923 : CheckedMaskMove where
  level := 4
  source := 8543
  destination := 639
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 924 in the degree row witness data. -/
noncomputable def m924 : CheckedMaskMove where
  level := 4
  source := 8543
  destination := 639
  witness := ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 925 in the degree row witness data. -/
noncomputable def m925 : CheckedMaskMove where
  level := 4
  source := 8543
  destination := 639
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 926 in the degree row witness data. -/
noncomputable def m926 : CheckedMaskMove where
  level := 4
  source := 8543
  destination := 639
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 927 in the degree row witness data. -/
noncomputable def m927 : CheckedMaskMove where
  level := 4
  source := 9167
  destination := 1915
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 928 in the degree row witness data. -/
noncomputable def m928 : CheckedMaskMove where
  level := 4
  source := 9167
  destination := 1915
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 929 in the degree row witness data. -/
noncomputable def m929 : CheckedMaskMove where
  level := 4
  source := 10319
  destination := 701
  witness := ⟨#[0, 4, 3, 1, 5, 2], #[0, 3, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 930 in the degree row witness data. -/
noncomputable def m930 : CheckedMaskMove where
  level := 4
  source := 13023
  destination := 1023
  witness := ⟨#[1, 2, 5, 0, 3, 4], #[3, 0, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 931 in the degree row witness data. -/
noncomputable def m931 : CheckedMaskMove where
  level := 4
  source := 16719
  destination := 701
  witness := ⟨#[0, 1, 5, 4, 3, 2], #[0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 932 in the degree row witness data. -/
noncomputable def m932 : CheckedMaskMove where
  level := 4
  source := 16735
  destination := 703
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 933 in the degree row witness data. -/
noncomputable def m933 : CheckedMaskMove where
  level := 4
  source := 18511
  destination := 926
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 934 in the degree row witness data. -/
noncomputable def m934 : CheckedMaskMove where
  level := 4
  source := 18511
  destination := 926
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 935 in the degree row witness data. -/
noncomputable def m935 : CheckedMaskMove where
  level := 4
  source := 24911
  destination := 766
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 936 in the degree row witness data. -/
noncomputable def m936 : CheckedMaskMove where
  level := 4
  source := 24911
  destination := 766
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 937 in the degree row witness data. -/
noncomputable def m937 : CheckedMaskMove where
  level := 4
  source := 24927
  destination := 767
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 938 in the degree row witness data. -/
noncomputable def m938 : CheckedMaskMove where
  level := 4
  source := 26703
  destination := 958
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 939 in the degree row witness data. -/
noncomputable def m939 : CheckedMaskMove where
  level := 4
  source := 26703
  destination := 958
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 940 in the degree row witness data. -/
noncomputable def m940 : CheckedMaskMove where
  level := 5
  source := 703
  destination := 255
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 941 in the degree row witness data. -/
noncomputable def m941 : CheckedMaskMove where
  level := 5
  source := 703
  destination := 255
  witness := ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 942 in the degree row witness data. -/
noncomputable def m942 : CheckedMaskMove where
  level := 5
  source := 703
  destination := 255
  witness := ⟨#[0, 1, 6, 2, 5, 3, 4], #[0, 1, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 943 in the degree row witness data. -/
noncomputable def m943 : CheckedMaskMove where
  level := 5
  source := 1679
  destination := 499
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 944 in the degree row witness data. -/
noncomputable def m944 : CheckedMaskMove where
  level := 5
  source := 1679
  destination := 499
  witness := ⟨#[0, 1, 6, 2, 5, 3, 4], #[0, 1, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 945 in the degree row witness data. -/
noncomputable def m945 : CheckedMaskMove where
  level := 5
  source := 1679
  destination := 499
  witness := ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 946 in the degree row witness data. -/
noncomputable def m946 : CheckedMaskMove where
  level := 5
  source := 1695
  destination := 503
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 947 in the degree row witness data. -/
noncomputable def m947 : CheckedMaskMove where
  level := 5
  source := 1695
  destination := 503
  witness := ⟨#[0, 1, 5, 3, 6, 2, 4], #[0, 1, 5, 3, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 948 in the degree row witness data. -/
noncomputable def m948 : CheckedMaskMove where
  level := 5
  source := 1695
  destination := 503
  witness := ⟨#[0, 1, 6, 2, 5, 3, 4], #[0, 1, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 949 in the degree row witness data. -/
noncomputable def m949 : CheckedMaskMove where
  level := 5
  source := 1695
  destination := 503
  witness := ⟨#[0, 1, 6, 3, 5, 2, 4], #[0, 1, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 950 in the degree row witness data. -/
noncomputable def m950 : CheckedMaskMove where
  level := 5
  source := 66239
  destination := 2303
  witness := ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 951 in the degree row witness data. -/
noncomputable def m951 : CheckedMaskMove where
  level := 5
  source := 66239
  destination := 2303
  witness := ⟨#[0, 1, 6, 2, 5, 3, 4], #[0, 1, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 952 in the degree row witness data. -/
noncomputable def m952 : CheckedMaskMove where
  level := 5
  source := 66239
  destination := 2303
  witness := ⟨#[0, 2, 4, 1, 5, 3, 6], #[0, 3, 1, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 953 in the degree row witness data. -/
noncomputable def m953 : CheckedMaskMove where
  level := 5
  source := 66239
  destination := 2303
  witness := ⟨#[0, 2, 5, 1, 6, 3, 4], #[0, 3, 1, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 954 in the degree row witness data. -/
noncomputable def m954 : CheckedMaskMove where
  level := 5
  source := 66239
  destination := 2303
  witness := ⟨#[0, 3, 4, 2, 5, 1, 6], #[0, 5, 3, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 955 in the degree row witness data. -/
noncomputable def m955 : CheckedMaskMove where
  level := 5
  source := 67215
  destination := 2547
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 956 in the degree row witness data. -/
noncomputable def m956 : CheckedMaskMove where
  level := 5
  source := 67215
  destination := 2547
  witness := ⟨#[0, 1, 6, 2, 5, 3, 4], #[0, 1, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 957 in the degree row witness data. -/
noncomputable def m957 : CheckedMaskMove where
  level := 5
  source := 67231
  destination := 2551
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 958 in the degree row witness data. -/
noncomputable def m958 : CheckedMaskMove where
  level := 5
  source := 67231
  destination := 2551
  witness := ⟨#[0, 1, 5, 3, 6, 2, 4], #[0, 1, 5, 3, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 959 in the degree row witness data. -/
noncomputable def m959 : CheckedMaskMove where
  level := 5
  source := 67231
  destination := 2551
  witness := ⟨#[0, 1, 6, 2, 5, 3, 4], #[0, 1, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 960 in the degree row witness data. -/
noncomputable def m960 : CheckedMaskMove where
  level := 5
  source := 67231
  destination := 2551
  witness := ⟨#[0, 1, 6, 3, 5, 2, 4], #[0, 1, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 961 in the degree row witness data. -/
noncomputable def m961 : CheckedMaskMove where
  level := 5
  source := 131775
  destination := 2431
  witness := ⟨#[0, 1, 6, 2, 5, 4, 3], #[0, 1, 3, 6, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 962 in the degree row witness data. -/
noncomputable def m962 : CheckedMaskMove where
  level := 5
  source := 131775
  destination := 2431
  witness := ⟨#[0, 2, 5, 1, 6, 3, 4], #[0, 3, 1, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 963 in the degree row witness data. -/
noncomputable def m963 : CheckedMaskMove where
  level := 5
  source := 132751
  destination := 2547
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 964 in the degree row witness data. -/
noncomputable def m964 : CheckedMaskMove where
  level := 5
  source := 132751
  destination := 2547
  witness := ⟨#[0, 1, 6, 2, 5, 4, 3], #[0, 1, 3, 6, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 965 in the degree row witness data. -/
noncomputable def m965 : CheckedMaskMove where
  level := 5
  source := 132767
  destination := 2555
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 966 in the degree row witness data. -/
noncomputable def m966 : CheckedMaskMove where
  level := 5
  source := 132767
  destination := 2555
  witness := ⟨#[0, 1, 6, 2, 5, 4, 3], #[0, 1, 3, 6, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 967 in the degree row witness data. -/
noncomputable def m967 : CheckedMaskMove where
  level := 5
  source := 197311
  destination := 2559
  witness := ⟨#[0, 2, 6, 1, 5, 3, 4], #[0, 3, 1, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 968 in the degree row witness data. -/
noncomputable def m968 : CheckedMaskMove where
  level := 5
  source := 197311
  destination := 2559
  witness := ⟨#[0, 3, 5, 1, 6, 2, 4], #[0, 3, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 969 in the degree row witness data. -/
noncomputable def m969 : CheckedMaskMove where
  level := 5
  source := 198287
  destination := 6643
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 970 in the degree row witness data. -/
noncomputable def m970 : CheckedMaskMove where
  level := 5
  source := 198287
  destination := 6643
  witness := ⟨#[0, 1, 6, 2, 5, 3, 4], #[0, 1, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 971 in the degree row witness data. -/
noncomputable def m971 : CheckedMaskMove where
  level := 5
  source := 198287
  destination := 6643
  witness := ⟨#[0, 2, 5, 1, 6, 3, 4], #[0, 3, 1, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 972 in the degree row witness data. -/
noncomputable def m972 : CheckedMaskMove where
  level := 5
  source := 198303
  destination := 6647
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 973 in the degree row witness data. -/
noncomputable def m973 : CheckedMaskMove where
  level := 5
  source := 198303
  destination := 6647
  witness := ⟨#[0, 1, 6, 2, 5, 3, 4], #[0, 1, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 974 in the degree row witness data. -/
noncomputable def m974 : CheckedMaskMove where
  level := 5
  source := 198303
  destination := 6647
  witness := ⟨#[0, 2, 5, 1, 6, 3, 4], #[0, 3, 1, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 975 in the degree row witness data. -/
noncomputable def m975 : CheckedMaskMove where
  level := 5
  source := 262847
  destination := 2431
  witness := ⟨#[0, 1, 6, 4, 3, 2, 5], #[0, 1, 5, 4, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 976 in the degree row witness data. -/
noncomputable def m976 : CheckedMaskMove where
  level := 5
  source := 262847
  destination := 2431
  witness := ⟨#[0, 2, 5, 3, 4, 1, 6], #[0, 5, 1, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 977 in the degree row witness data. -/
noncomputable def m977 : CheckedMaskMove where
  level := 5
  source := 262847
  destination := 2431
  witness := ⟨#[0, 2, 6, 3, 4, 1, 5], #[0, 5, 1, 3, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 978 in the degree row witness data. -/
noncomputable def m978 : CheckedMaskMove where
  level := 5
  source := 263823
  destination := 2925
  witness := ⟨#[0, 1, 6, 4, 3, 2, 5], #[0, 1, 5, 4, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 979 in the degree row witness data. -/
noncomputable def m979 : CheckedMaskMove where
  level := 5
  source := 263823
  destination := 2925
  witness := ⟨#[1, 0, 5, 4, 2, 3, 6], #[1, 0, 4, 5, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 980 in the degree row witness data. -/
noncomputable def m980 : CheckedMaskMove where
  level := 5
  source := 263839
  destination := 2927
  witness := ⟨#[0, 1, 6, 4, 3, 2, 5], #[0, 1, 5, 4, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 981 in the degree row witness data. -/
noncomputable def m981 : CheckedMaskMove where
  level := 5
  source := 328383
  destination := 2559
  witness := ⟨#[0, 2, 6, 3, 4, 1, 5], #[0, 5, 1, 3, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 982 in the degree row witness data. -/
noncomputable def m982 : CheckedMaskMove where
  level := 5
  source := 328383
  destination := 2559
  witness := ⟨#[0, 3, 5, 2, 4, 1, 6], #[0, 5, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 983 in the degree row witness data. -/
noncomputable def m983 : CheckedMaskMove where
  level := 5
  source := 328383
  destination := 2559
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 984 in the degree row witness data. -/
noncomputable def m984 : CheckedMaskMove where
  level := 5
  source := 329359
  destination := 6893
  witness := ⟨#[0, 1, 6, 3, 4, 2, 5], #[0, 1, 5, 3, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 985 in the degree row witness data. -/
noncomputable def m985 : CheckedMaskMove where
  level := 5
  source := 329375
  destination := 6895
  witness := ⟨#[0, 1, 6, 3, 4, 2, 5], #[0, 1, 5, 3, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 986 in the degree row witness data. -/
noncomputable def m986 : CheckedMaskMove where
  level := 5
  source := 393919
  destination := 6847
  witness := ⟨#[0, 3, 6, 1, 4, 2, 5], #[0, 3, 5, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 987 in the degree row witness data. -/
noncomputable def m987 : CheckedMaskMove where
  level := 5
  source := 394895
  destination := 39542
  witness := ⟨#[0, 2, 6, 3, 5, 1, 4], #[0, 5, 1, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 988 in the degree row witness data. -/
noncomputable def m988 : CheckedMaskMove where
  level := 5
  source := 394911
  destination := 39543
  witness := ⟨#[0, 2, 6, 3, 5, 1, 4], #[0, 5, 1, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 989 in the degree row witness data. -/
noncomputable def m989 : CheckedMaskMove where
  level := 5
  source := 459455
  destination := 6911
  witness := ⟨#[0, 3, 6, 1, 4, 2, 5], #[0, 3, 5, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 990 in the degree row witness data. -/
noncomputable def m990 : CheckedMaskMove where
  level := 5
  source := 460431
  destination := 39670
  witness := ⟨#[0, 2, 6, 3, 5, 1, 4], #[0, 5, 1, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 991 in the degree row witness data. -/
noncomputable def m991 : CheckedMaskMove where
  level := 5
  source := 460431
  destination := 39670
  witness := ⟨#[0, 3, 6, 2, 5, 1, 4], #[0, 5, 3, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 992 in the degree row witness data. -/
noncomputable def m992 : CheckedMaskMove where
  level := 5
  source := 460447
  destination := 39671
  witness := ⟨#[0, 2, 6, 3, 5, 1, 4], #[0, 5, 1, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 993 in the degree row witness data. -/
noncomputable def m993 : CheckedMaskMove where
  level := 5
  source := 460447
  destination := 39671
  witness := ⟨#[0, 3, 6, 2, 5, 1, 4], #[0, 5, 3, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 994 in the degree row witness data. -/
noncomputable def m994 : CheckedMaskMove where
  level := 5
  source := 524991
  destination := 2879
  witness := ⟨#[0, 1, 6, 4, 3, 5, 2], #[0, 1, 6, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 995 in the degree row witness data. -/
noncomputable def m995 : CheckedMaskMove where
  level := 5
  source := 524991
  destination := 2879
  witness := ⟨#[0, 1, 6, 5, 2, 4, 3], #[0, 1, 4, 6, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 996 in the degree row witness data. -/
noncomputable def m996 : CheckedMaskMove where
  level := 5
  source := 525967
  destination := 2925
  witness := ⟨#[0, 1, 6, 4, 3, 5, 2], #[0, 1, 6, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 997 in the degree row witness data. -/
noncomputable def m997 : CheckedMaskMove where
  level := 5
  source := 525967
  destination := 2925
  witness := ⟨#[1, 0, 5, 4, 2, 6, 3], #[1, 0, 4, 6, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 998 in the degree row witness data. -/
noncomputable def m998 : CheckedMaskMove where
  level := 5
  source := 525983
  destination := 2941
  witness := ⟨#[0, 1, 6, 4, 3, 5, 2], #[0, 1, 6, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 999 in the degree row witness data. -/
noncomputable def m999 : CheckedMaskMove where
  level := 5
  source := 525983
  destination := 2941
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1000 in the degree row witness data. -/
noncomputable def m1000 : CheckedMaskMove where
  level := 5
  source := 590527
  destination := 39487
  witness := ⟨#[0, 2, 6, 4, 1, 3, 5], #[0, 4, 1, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1001 in the degree row witness data. -/
noncomputable def m1001 : CheckedMaskMove where
  level := 5
  source := 590527
  destination := 39487
  witness := ⟨#[0, 3, 6, 2, 1, 4, 5], #[0, 4, 3, 1, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1002 in the degree row witness data. -/
noncomputable def m1002 : CheckedMaskMove where
  level := 5
  source := 590527
  destination := 39487
  witness := ⟨#[0, 3, 6, 2, 5, 4, 1], #[0, 6, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1003 in the degree row witness data. -/
noncomputable def m1003 : CheckedMaskMove where
  level := 5
  source := 590527
  destination := 39487
  witness := ⟨#[0, 4, 6, 3, 1, 2, 5], #[0, 4, 5, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1004 in the degree row witness data. -/
noncomputable def m1004 : CheckedMaskMove where
  level := 5
  source := 591503
  destination := 39542
  witness := ⟨#[0, 2, 6, 3, 5, 4, 1], #[0, 6, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1005 in the degree row witness data. -/
noncomputable def m1005 : CheckedMaskMove where
  level := 5
  source := 591519
  destination := 39550
  witness := ⟨#[0, 2, 6, 3, 5, 4, 1], #[0, 6, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1006 in the degree row witness data. -/
noncomputable def m1006 : CheckedMaskMove where
  level := 5
  source := 591519
  destination := 39550
  witness := ⟨#[0, 2, 6, 4, 5, 3, 1], #[0, 6, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1007 in the degree row witness data. -/
noncomputable def m1007 : CheckedMaskMove where
  level := 5
  source := 656063
  destination := 6847
  witness := ⟨#[0, 2, 6, 3, 5, 4, 1], #[0, 6, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1008 in the degree row witness data. -/
noncomputable def m1008 : CheckedMaskMove where
  level := 5
  source := 657039
  destination := 6893
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1009 in the degree row witness data. -/
noncomputable def m1009 : CheckedMaskMove where
  level := 5
  source := 657055
  destination := 6909
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1010 in the degree row witness data. -/
noncomputable def m1010 : CheckedMaskMove where
  level := 5
  source := 721599
  destination := 39551
  witness := ⟨#[0, 4, 6, 2, 5, 3, 1], #[0, 6, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1011 in the degree row witness data. -/
noncomputable def m1011 : CheckedMaskMove where
  level := 5
  source := 722575
  destination := 39670
  witness := ⟨#[0, 2, 6, 3, 5, 4, 1], #[0, 6, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1012 in the degree row witness data. -/
noncomputable def m1012 : CheckedMaskMove where
  level := 5
  source := 722575
  destination := 39670
  witness := ⟨#[0, 3, 6, 2, 5, 4, 1], #[0, 6, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1013 in the degree row witness data. -/
noncomputable def m1013 : CheckedMaskMove where
  level := 5
  source := 722591
  destination := 39678
  witness := ⟨#[0, 2, 6, 3, 5, 4, 1], #[0, 6, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1014 in the degree row witness data. -/
noncomputable def m1014 : CheckedMaskMove where
  level := 5
  source := 722591
  destination := 39678
  witness := ⟨#[0, 3, 6, 2, 5, 4, 1], #[0, 6, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1015 in the degree row witness data. -/
noncomputable def m1015 : CheckedMaskMove where
  level := 5
  source := 787135
  destination := 6847
  witness := ⟨#[0, 2, 6, 4, 1, 3, 5], #[0, 4, 1, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1016 in the degree row witness data. -/
noncomputable def m1016 : CheckedMaskMove where
  level := 5
  source := 788111
  destination := 7091
  witness := ⟨#[0, 1, 6, 5, 2, 3, 4], #[0, 1, 4, 5, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1017 in the degree row witness data. -/
noncomputable def m1017 : CheckedMaskMove where
  level := 5
  source := 788127
  destination := 7095
  witness := ⟨#[0, 1, 6, 5, 2, 3, 4], #[0, 1, 4, 5, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1018 in the degree row witness data. -/
noncomputable def m1018 : CheckedMaskMove where
  level := 5
  source := 852671
  destination := 39551
  witness := ⟨#[0, 4, 6, 3, 1, 2, 5], #[0, 4, 5, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1019 in the degree row witness data. -/
noncomputable def m1019 : CheckedMaskMove where
  level := 5
  source := 853647
  destination := 43893
  witness := ⟨#[0, 1, 6, 5, 3, 2, 4], #[0, 1, 5, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1020 in the degree row witness data. -/
noncomputable def m1020 : CheckedMaskMove where
  level := 5
  source := 853663
  destination := 43895
  witness := ⟨#[0, 1, 6, 5, 3, 2, 4], #[0, 1, 5, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1021 in the degree row witness data. -/
noncomputable def m1021 : CheckedMaskMove where
  level := 5
  source := 918207
  destination := 43839
  witness := ⟨#[0, 2, 6, 3, 1, 5, 4], #[0, 4, 1, 3, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1022 in the degree row witness data. -/
noncomputable def m1022 : CheckedMaskMove where
  level := 5
  source := 918207
  destination := 43839
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1023 in the degree row witness data. -/
noncomputable def m1023 : CheckedMaskMove where
  level := 5
  source := 919183
  destination := 43893
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1024 in the degree row witness data. -/
noncomputable def m1024 : CheckedMaskMove where
  level := 5
  source := 919199
  destination := 43901
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1025 in the degree row witness data. -/
noncomputable def m1025 : CheckedMaskMove where
  level := 5
  source := 983743
  destination := 43903
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1026 in the degree row witness data. -/
noncomputable def m1026 : CheckedMaskMove where
  level := 5
  source := 984719
  destination := 48060
  witness := ⟨#[0, 3, 6, 4, 5, 1, 2], #[0, 5, 6, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1027 in the degree row witness data. -/
noncomputable def m1027 : CheckedMaskMove where
  level := 5
  source := 984719
  destination := 48060
  witness := ⟨#[0, 4, 6, 3, 5, 1, 2], #[0, 5, 6, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1028 in the degree row witness data. -/
noncomputable def m1028 : CheckedMaskMove where
  level := 5
  source := 984735
  destination := 48061
  witness := ⟨#[0, 3, 6, 4, 5, 1, 2], #[0, 5, 6, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1029 in the degree row witness data. -/
noncomputable def m1029 : CheckedMaskMove where
  level := 5
  source := 984735
  destination := 48061
  witness := ⟨#[0, 4, 6, 3, 5, 1, 2], #[0, 5, 6, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1030 in the degree row witness data. -/
noncomputable def m1030 : CheckedMaskMove where
  level := 4
  source := 451
  destination := 61
  witness := ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1031 in the degree row witness data. -/
noncomputable def m1031 : CheckedMaskMove where
  level := 4
  source := 467
  destination := 123
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1032 in the degree row witness data. -/
noncomputable def m1032 : CheckedMaskMove where
  level := 4
  source := 2243
  destination := 122
  witness := ⟨#[2, 0, 1, 4, 5, 3], #[1, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1033 in the degree row witness data. -/
noncomputable def m1033 : CheckedMaskMove where
  level := 4
  source := 8643
  destination := 663
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1034 in the degree row witness data. -/
noncomputable def m1034 : CheckedMaskMove where
  level := 4
  source := 8659
  destination := 695
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1035 in the degree row witness data. -/
noncomputable def m1035 : CheckedMaskMove where
  level := 4
  source := 10435
  destination := 700
  witness := ⟨#[3, 0, 2, 4, 5, 1], #[1, 5, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1036 in the degree row witness data. -/
noncomputable def m1036 : CheckedMaskMove where
  level := 4
  source := 10435
  destination := 700
  witness := ⟨#[4, 0, 1, 3, 5, 2], #[1, 2, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1037 in the degree row witness data. -/
noncomputable def m1037 : CheckedMaskMove where
  level := 4
  source := 16835
  destination := 663
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1038 in the degree row witness data. -/
noncomputable def m1038 : CheckedMaskMove where
  level := 4
  source := 16835
  destination := 663
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1039 in the degree row witness data. -/
noncomputable def m1039 : CheckedMaskMove where
  level := 4
  source := 16851
  destination := 695
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1040 in the degree row witness data. -/
noncomputable def m1040 : CheckedMaskMove where
  level := 4
  source := 18627
  destination := 700
  witness := ⟨#[3, 0, 2, 5, 4, 1], #[1, 5, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1041 in the degree row witness data. -/
noncomputable def m1041 : CheckedMaskMove where
  level := 4
  source := 25027
  destination := 923
  witness := ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1042 in the degree row witness data. -/
noncomputable def m1042 : CheckedMaskMove where
  level := 4
  source := 25043
  destination := 955
  witness := ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1043 in the degree row witness data. -/
noncomputable def m1043 : CheckedMaskMove where
  level := 4
  source := 25043
  destination := 955
  witness := ⟨#[2, 1, 3, 4, 5, 0], #[5, 1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1044 in the degree row witness data. -/
noncomputable def m1044 : CheckedMaskMove where
  level := 4
  source := 26819
  destination := 956
  witness := ⟨#[3, 0, 2, 4, 5, 1], #[1, 5, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1045 in the degree row witness data. -/
noncomputable def m1045 : CheckedMaskMove where
  level := 5
  source := 1923
  destination := 125
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1046 in the degree row witness data. -/
noncomputable def m1046 : CheckedMaskMove where
  level := 5
  source := 1923
  destination := 125
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1047 in the degree row witness data. -/
noncomputable def m1047 : CheckedMaskMove where
  level := 5
  source := 1923
  destination := 125
  witness := ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1048 in the degree row witness data. -/
noncomputable def m1048 : CheckedMaskMove where
  level := 5
  source := 1939
  destination := 251
  witness := ⟨#[1, 0, 3, 4, 5, 2, 6], #[1, 0, 5, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1049 in the degree row witness data. -/
noncomputable def m1049 : CheckedMaskMove where
  level := 5
  source := 1939
  destination := 251
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1050 in the degree row witness data. -/
noncomputable def m1050 : CheckedMaskMove where
  level := 5
  source := 1939
  destination := 251
  witness := ⟨#[1, 0, 3, 5, 6, 2, 4], #[1, 0, 5, 2, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1051 in the degree row witness data. -/
noncomputable def m1051 : CheckedMaskMove where
  level := 5
  source := 67459
  destination := 2359
  witness := ⟨#[1, 0, 4, 2, 5, 3, 6], #[1, 0, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1052 in the degree row witness data. -/
noncomputable def m1052 : CheckedMaskMove where
  level := 5
  source := 67459
  destination := 2359
  witness := ⟨#[1, 0, 4, 3, 5, 2, 6], #[1, 0, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1053 in the degree row witness data. -/
noncomputable def m1053 : CheckedMaskMove where
  level := 5
  source := 67475
  destination := 2423
  witness := ⟨#[1, 0, 4, 3, 5, 2, 6], #[1, 0, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1054 in the degree row witness data. -/
noncomputable def m1054 : CheckedMaskMove where
  level := 5
  source := 67475
  destination := 2423
  witness := ⟨#[1, 0, 4, 3, 6, 2, 5], #[1, 0, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1055 in the degree row witness data. -/
noncomputable def m1055 : CheckedMaskMove where
  level := 5
  source := 132995
  destination := 2359
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1056 in the degree row witness data. -/
noncomputable def m1056 : CheckedMaskMove where
  level := 5
  source := 132995
  destination := 2359
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1057 in the degree row witness data. -/
noncomputable def m1057 : CheckedMaskMove where
  level := 5
  source := 133011
  destination := 2863
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1058 in the degree row witness data. -/
noncomputable def m1058 : CheckedMaskMove where
  level := 5
  source := 133011
  destination := 2863
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1059 in the degree row witness data. -/
noncomputable def m1059 : CheckedMaskMove where
  level := 5
  source := 198531
  destination := 2875
  witness := ⟨#[2, 0, 3, 1, 6, 4, 5], #[1, 3, 0, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1060 in the degree row witness data. -/
noncomputable def m1060 : CheckedMaskMove where
  level := 5
  source := 198547
  destination := 6831
  witness := ⟨#[1, 0, 5, 2, 6, 3, 4], #[1, 0, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1061 in the degree row witness data. -/
noncomputable def m1061 : CheckedMaskMove where
  level := 5
  source := 264067
  destination := 2359
  witness := ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1062 in the degree row witness data. -/
noncomputable def m1062 : CheckedMaskMove where
  level := 5
  source := 264067
  destination := 2359
  witness := ⟨#[1, 0, 4, 5, 3, 2, 6], #[1, 0, 5, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1063 in the degree row witness data. -/
noncomputable def m1063 : CheckedMaskMove where
  level := 5
  source := 264083
  destination := 2423
  witness := ⟨#[1, 0, 4, 5, 3, 2, 6], #[1, 0, 5, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1064 in the degree row witness data. -/
noncomputable def m1064 : CheckedMaskMove where
  level := 5
  source := 264083
  destination := 2423
  witness := ⟨#[1, 0, 4, 6, 3, 2, 5], #[1, 0, 5, 4, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1065 in the degree row witness data. -/
noncomputable def m1065 : CheckedMaskMove where
  level := 5
  source := 329603
  destination := 2875
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1066 in the degree row witness data. -/
noncomputable def m1066 : CheckedMaskMove where
  level := 5
  source := 329619
  destination := 2939
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1067 in the degree row witness data. -/
noncomputable def m1067 : CheckedMaskMove where
  level := 5
  source := 395139
  destination := 41953
  witness := ⟨#[0, 1, 6, 2, 3, 4, 5], #[0, 1, 3, 4, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1068 in the degree row witness data. -/
noncomputable def m1068 : CheckedMaskMove where
  level := 5
  source := 395139
  destination := 41953
  witness := ⟨#[0, 1, 6, 2, 4, 3, 5], #[0, 1, 3, 5, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1069 in the degree row witness data. -/
noncomputable def m1069 : CheckedMaskMove where
  level := 5
  source := 395139
  destination := 41953
  witness := ⟨#[0, 1, 6, 3, 5, 2, 4], #[0, 1, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1070 in the degree row witness data. -/
noncomputable def m1070 : CheckedMaskMove where
  level := 5
  source := 395155
  destination := 41955
  witness := ⟨#[0, 1, 6, 3, 5, 2, 4], #[0, 1, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1071 in the degree row witness data. -/
noncomputable def m1071 : CheckedMaskMove where
  level := 5
  source := 395155
  destination := 41955
  witness := ⟨#[0, 1, 6, 4, 5, 2, 3], #[0, 1, 5, 6, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1072 in the degree row witness data. -/
noncomputable def m1072 : CheckedMaskMove where
  level := 5
  source := 460675
  destination := 42103
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1073 in the degree row witness data. -/
noncomputable def m1073 : CheckedMaskMove where
  level := 5
  source := 460691
  destination := 42223
  witness := ⟨#[2, 0, 5, 3, 6, 1, 4], #[1, 5, 0, 3, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1074 in the degree row witness data. -/
noncomputable def m1074 : CheckedMaskMove where
  level := 5
  source := 526211
  destination := 2359
  witness := ⟨#[1, 0, 4, 5, 2, 6, 3], #[1, 0, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1075 in the degree row witness data. -/
noncomputable def m1075 : CheckedMaskMove where
  level := 5
  source := 526211
  destination := 2359
  witness := ⟨#[1, 0, 4, 6, 2, 5, 3], #[1, 0, 4, 6, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1076 in the degree row witness data. -/
noncomputable def m1076 : CheckedMaskMove where
  level := 5
  source := 526227
  destination := 2863
  witness := ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1077 in the degree row witness data. -/
noncomputable def m1077 : CheckedMaskMove where
  level := 5
  source := 526227
  destination := 2863
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1078 in the degree row witness data. -/
noncomputable def m1078 : CheckedMaskMove where
  level := 5
  source := 591747
  destination := 41953
  witness := ⟨#[0, 1, 6, 2, 3, 5, 4], #[0, 1, 3, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1079 in the degree row witness data. -/
noncomputable def m1079 : CheckedMaskMove where
  level := 5
  source := 591747
  destination := 41953
  witness := ⟨#[0, 1, 6, 3, 2, 4, 5], #[0, 1, 4, 3, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1080 in the degree row witness data. -/
noncomputable def m1080 : CheckedMaskMove where
  level := 5
  source := 591747
  destination := 41953
  witness := ⟨#[0, 1, 6, 5, 3, 2, 4], #[0, 1, 5, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1081 in the degree row witness data. -/
noncomputable def m1081 : CheckedMaskMove where
  level := 5
  source := 591763
  destination := 41955
  witness := ⟨#[0, 1, 6, 5, 3, 2, 4], #[0, 1, 5, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1082 in the degree row witness data. -/
noncomputable def m1082 : CheckedMaskMove where
  level := 5
  source := 591763
  destination := 41955
  witness := ⟨#[0, 1, 6, 5, 4, 2, 3], #[0, 1, 5, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1083 in the degree row witness data. -/
noncomputable def m1083 : CheckedMaskMove where
  level := 5
  source := 657283
  destination := 2875
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1084 in the degree row witness data. -/
noncomputable def m1084 : CheckedMaskMove where
  level := 5
  source := 657299
  destination := 7153
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1085 in the degree row witness data. -/
noncomputable def m1085 : CheckedMaskMove where
  level := 5
  source := 722819
  destination := 42103
  witness := ⟨#[3, 0, 4, 1, 5, 6, 2], #[1, 3, 6, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1086 in the degree row witness data. -/
noncomputable def m1086 : CheckedMaskMove where
  level := 5
  source := 722819
  destination := 42103
  witness := ⟨#[3, 0, 4, 2, 6, 5, 1], #[1, 6, 3, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1087 in the degree row witness data. -/
noncomputable def m1087 : CheckedMaskMove where
  level := 5
  source := 722835
  destination := 44009
  witness := ⟨#[0, 1, 6, 3, 5, 4, 2], #[0, 1, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1088 in the degree row witness data. -/
noncomputable def m1088 : CheckedMaskMove where
  level := 5
  source := 788355
  destination := 2875
  witness := ⟨#[2, 0, 3, 6, 1, 4, 5], #[1, 4, 0, 2, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1089 in the degree row witness data. -/
noncomputable def m1089 : CheckedMaskMove where
  level := 5
  source := 788371
  destination := 6831
  witness := ⟨#[1, 0, 5, 6, 2, 3, 4], #[1, 0, 4, 5, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1090 in the degree row witness data. -/
noncomputable def m1090 : CheckedMaskMove where
  level := 5
  source := 853891
  destination := 42103
  witness := ⟨#[3, 0, 4, 6, 2, 1, 5], #[1, 5, 4, 0, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1091 in the degree row witness data. -/
noncomputable def m1091 : CheckedMaskMove where
  level := 5
  source := 853907
  destination := 42223
  witness := ⟨#[2, 0, 5, 6, 3, 1, 4], #[1, 5, 0, 4, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1092 in the degree row witness data. -/
noncomputable def m1092 : CheckedMaskMove where
  level := 5
  source := 919427
  destination := 42103
  witness := ⟨#[3, 0, 4, 5, 1, 6, 2], #[1, 4, 6, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1093 in the degree row witness data. -/
noncomputable def m1093 : CheckedMaskMove where
  level := 5
  source := 919427
  destination := 42103
  witness := ⟨#[3, 0, 4, 6, 2, 5, 1], #[1, 6, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1094 in the degree row witness data. -/
noncomputable def m1094 : CheckedMaskMove where
  level := 5
  source := 919443
  destination := 44009
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1095 in the degree row witness data. -/
noncomputable def m1095 : CheckedMaskMove where
  level := 5
  source := 984963
  destination := 58935
  witness := ⟨#[3, 0, 4, 1, 2, 5, 6], #[1, 3, 4, 0, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1096 in the degree row witness data. -/
noncomputable def m1096 : CheckedMaskMove where
  level := 5
  source := 984963
  destination := 58935
  witness := ⟨#[3, 0, 4, 5, 6, 1, 2], #[1, 5, 6, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1097 in the degree row witness data. -/
noncomputable def m1097 : CheckedMaskMove where
  level := 5
  source := 984979
  destination := 59063
  witness := ⟨#[3, 0, 4, 5, 6, 1, 2], #[1, 5, 6, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1098 in the degree row witness data. -/
noncomputable def m1098 : CheckedMaskMove where
  level := 4
  source := 471
  destination := 247
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1099 in the degree row witness data. -/
noncomputable def m1099 : CheckedMaskMove where
  level := 4
  source := 471
  destination := 247
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1100 in the degree row witness data. -/
noncomputable def m1100 : CheckedMaskMove where
  level := 4
  source := 471
  destination := 247
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1101 in the degree row witness data. -/
noncomputable def m1101 : CheckedMaskMove where
  level := 4
  source := 2247
  destination := 694
  witness := ⟨#[2, 0, 1, 3, 5, 4], #[1, 2, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1102 in the degree row witness data. -/
noncomputable def m1102 : CheckedMaskMove where
  level := 4
  source := 8663
  destination := 759
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1103 in the degree row witness data. -/
noncomputable def m1103 : CheckedMaskMove where
  level := 4
  source := 8663
  destination := 759
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1104 in the degree row witness data. -/
noncomputable def m1104 : CheckedMaskMove where
  level := 4
  source := 8663
  destination := 759
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1105 in the degree row witness data. -/
noncomputable def m1105 : CheckedMaskMove where
  level := 4
  source := 10439
  destination := 1749
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1106 in the degree row witness data. -/
noncomputable def m1106 : CheckedMaskMove where
  level := 4
  source := 10439
  destination := 1749
  witness := ⟨#[3, 0, 2, 1, 5, 4], #[1, 3, 2, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1107 in the degree row witness data. -/
noncomputable def m1107 : CheckedMaskMove where
  level := 4
  source := 16855
  destination := 763
  witness := ⟨#[0, 1, 5, 4, 3, 2], #[0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1108 in the degree row witness data. -/
noncomputable def m1108 : CheckedMaskMove where
  level := 4
  source := 18631
  destination := 1881
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1109 in the degree row witness data. -/
noncomputable def m1109 : CheckedMaskMove where
  level := 4
  source := 18631
  destination := 1881
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1110 in the degree row witness data. -/
noncomputable def m1110 : CheckedMaskMove where
  level := 4
  source := 25047
  destination := 1783
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1111 in the degree row witness data. -/
noncomputable def m1111 : CheckedMaskMove where
  level := 4
  source := 25047
  destination := 1783
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1112 in the degree row witness data. -/
noncomputable def m1112 : CheckedMaskMove where
  level := 4
  source := 26823
  destination := 1916
  witness := ⟨#[1, 2, 5, 3, 4, 0], #[5, 0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1113 in the degree row witness data. -/
noncomputable def m1113 : CheckedMaskMove where
  level := 4
  source := 26823
  destination := 1916
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1114 in the degree row witness data. -/
noncomputable def m1114 : CheckedMaskMove where
  level := 5
  source := 1943
  destination := 503
  witness := ⟨#[1, 0, 4, 2, 5, 3, 6], #[1, 0, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1115 in the degree row witness data. -/
noncomputable def m1115 : CheckedMaskMove where
  level := 5
  source := 1943
  destination := 503
  witness := ⟨#[1, 0, 4, 2, 6, 3, 5], #[1, 0, 3, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1116 in the degree row witness data. -/
noncomputable def m1116 : CheckedMaskMove where
  level := 5
  source := 1943
  destination := 503
  witness := ⟨#[1, 0, 4, 3, 5, 2, 6], #[1, 0, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1117 in the degree row witness data. -/
noncomputable def m1117 : CheckedMaskMove where
  level := 5
  source := 67479
  destination := 2551
  witness := ⟨#[1, 0, 4, 2, 5, 3, 6], #[1, 0, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1118 in the degree row witness data. -/
noncomputable def m1118 : CheckedMaskMove where
  level := 5
  source := 67479
  destination := 2551
  witness := ⟨#[1, 0, 4, 2, 6, 3, 5], #[1, 0, 3, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1119 in the degree row witness data. -/
noncomputable def m1119 : CheckedMaskMove where
  level := 5
  source := 67479
  destination := 2551
  witness := ⟨#[1, 0, 4, 3, 5, 2, 6], #[1, 0, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1120 in the degree row witness data. -/
noncomputable def m1120 : CheckedMaskMove where
  level := 5
  source := 133015
  destination := 2927
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1121 in the degree row witness data. -/
noncomputable def m1121 : CheckedMaskMove where
  level := 5
  source := 198551
  destination := 6895
  witness := ⟨#[1, 0, 5, 2, 6, 3, 4], #[1, 0, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1122 in the degree row witness data. -/
noncomputable def m1122 : CheckedMaskMove where
  level := 5
  source := 264087
  destination := 2927
  witness := ⟨#[1, 0, 5, 4, 3, 2, 6], #[1, 0, 5, 4, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1123 in the degree row witness data. -/
noncomputable def m1123 : CheckedMaskMove where
  level := 5
  source := 329623
  destination := 6895
  witness := ⟨#[1, 0, 5, 3, 4, 2, 6], #[1, 0, 5, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1124 in the degree row witness data. -/
noncomputable def m1124 : CheckedMaskMove where
  level := 5
  source := 395159
  destination := 41959
  witness := ⟨#[0, 1, 6, 2, 4, 3, 5], #[0, 1, 3, 5, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1125 in the degree row witness data. -/
noncomputable def m1125 : CheckedMaskMove where
  level := 5
  source := 395159
  destination := 41959
  witness := ⟨#[0, 1, 6, 3, 5, 2, 4], #[0, 1, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1126 in the degree row witness data. -/
noncomputable def m1126 : CheckedMaskMove where
  level := 5
  source := 460695
  destination := 44007
  witness := ⟨#[0, 1, 6, 2, 4, 3, 5], #[0, 1, 3, 5, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1127 in the degree row witness data. -/
noncomputable def m1127 : CheckedMaskMove where
  level := 5
  source := 460695
  destination := 44007
  witness := ⟨#[0, 1, 6, 3, 5, 2, 4], #[0, 1, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1128 in the degree row witness data. -/
noncomputable def m1128 : CheckedMaskMove where
  level := 5
  source := 526231
  destination := 3065
  witness := ⟨#[0, 1, 6, 4, 2, 5, 3], #[0, 1, 4, 6, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1129 in the degree row witness data. -/
noncomputable def m1129 : CheckedMaskMove where
  level := 5
  source := 526231
  destination := 3065
  witness := ⟨#[0, 1, 6, 4, 3, 5, 2], #[0, 1, 6, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1130 in the degree row witness data. -/
noncomputable def m1130 : CheckedMaskMove where
  level := 5
  source := 526231
  destination := 3065
  witness := ⟨#[0, 1, 6, 5, 2, 4, 3], #[0, 1, 4, 6, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1131 in the degree row witness data. -/
noncomputable def m1131 : CheckedMaskMove where
  level := 5
  source := 591767
  destination := 41965
  witness := ⟨#[0, 1, 6, 3, 2, 4, 5], #[0, 1, 4, 3, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1132 in the degree row witness data. -/
noncomputable def m1132 : CheckedMaskMove where
  level := 5
  source := 591767
  destination := 41965
  witness := ⟨#[0, 1, 6, 3, 5, 4, 2], #[0, 1, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1133 in the degree row witness data. -/
noncomputable def m1133 : CheckedMaskMove where
  level := 5
  source := 591767
  destination := 41965
  witness := ⟨#[0, 1, 6, 4, 2, 3, 5], #[0, 1, 4, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1134 in the degree row witness data. -/
noncomputable def m1134 : CheckedMaskMove where
  level := 5
  source := 657303
  destination := 7157
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1135 in the degree row witness data. -/
noncomputable def m1135 : CheckedMaskMove where
  level := 5
  source := 722839
  destination := 44013
  witness := ⟨#[0, 1, 6, 3, 5, 4, 2], #[0, 1, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1136 in the degree row witness data. -/
noncomputable def m1136 : CheckedMaskMove where
  level := 5
  source := 788375
  destination := 7157
  witness := ⟨#[0, 1, 6, 5, 2, 3, 4], #[0, 1, 4, 5, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1137 in the degree row witness data. -/
noncomputable def m1137 : CheckedMaskMove where
  level := 5
  source := 853911
  destination := 44013
  witness := ⟨#[0, 1, 6, 4, 2, 3, 5], #[0, 1, 4, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1138 in the degree row witness data. -/
noncomputable def m1138 : CheckedMaskMove where
  level := 5
  source := 919447
  destination := 44025
  witness := ⟨#[0, 1, 6, 4, 2, 5, 3], #[0, 1, 4, 6, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1139 in the degree row witness data. -/
noncomputable def m1139 : CheckedMaskMove where
  level := 5
  source := 919447
  destination := 44025
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1140 in the degree row witness data. -/
noncomputable def m1140 : CheckedMaskMove where
  level := 5
  source := 984983
  destination := 111595
  witness := ⟨#[0, 1, 6, 2, 3, 4, 5], #[0, 1, 3, 4, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1141 in the degree row witness data. -/
noncomputable def m1141 : CheckedMaskMove where
  level := 5
  source := 984983
  destination := 111595
  witness := ⟨#[0, 1, 6, 4, 5, 2, 3], #[0, 1, 5, 6, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1142 in the degree row witness data. -/
noncomputable def m1142 : CheckedMaskMove where
  level := 4
  source := 1047
  destination := 61
  witness := ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1143 in the degree row witness data. -/
noncomputable def m1143 : CheckedMaskMove where
  level := 4
  source := 1047
  destination := 61
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1144 in the degree row witness data. -/
noncomputable def m1144 : CheckedMaskMove where
  level := 4
  source := 1047
  destination := 61
  witness := ⟨#[0, 4, 1, 3, 2, 5], #[0, 2, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1145 in the degree row witness data. -/
noncomputable def m1145 : CheckedMaskMove where
  level := 4
  source := 1047
  destination := 61
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1146 in the degree row witness data. -/
noncomputable def m1146 : CheckedMaskMove where
  level := 4
  source := 1047
  destination := 61
  witness := ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1147 in the degree row witness data. -/
noncomputable def m1147 : CheckedMaskMove where
  level := 4
  source := 1055
  destination := 63
  witness := ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1148 in the degree row witness data. -/
noncomputable def m1148 : CheckedMaskMove where
  level := 4
  source := 1055
  destination := 63
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1149 in the degree row witness data. -/
noncomputable def m1149 : CheckedMaskMove where
  level := 4
  source := 1055
  destination := 63
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1150 in the degree row witness data. -/
noncomputable def m1150 : CheckedMaskMove where
  level := 4
  source := 1055
  destination := 63
  witness := ⟨#[0, 4, 1, 3, 2, 5], #[0, 2, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1151 in the degree row witness data. -/
noncomputable def m1151 : CheckedMaskMove where
  level := 4
  source := 1055
  destination := 63
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1152 in the degree row witness data. -/
noncomputable def m1152 : CheckedMaskMove where
  level := 4
  source := 1055
  destination := 63
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1153 in the degree row witness data. -/
noncomputable def m1153 : CheckedMaskMove where
  level := 4
  source := 1055
  destination := 63
  witness := ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1154 in the degree row witness data. -/
noncomputable def m1154 : CheckedMaskMove where
  level := 4
  source := 1175
  destination := 126
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1155 in the degree row witness data. -/
noncomputable def m1155 : CheckedMaskMove where
  level := 4
  source := 1175
  destination := 126
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1156 in the degree row witness data. -/
noncomputable def m1156 : CheckedMaskMove where
  level := 4
  source := 1175
  destination := 126
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1157 in the degree row witness data. -/
noncomputable def m1157 : CheckedMaskMove where
  level := 4
  source := 1175
  destination := 126
  witness := ⟨#[0, 3, 2, 5, 1, 4], #[0, 4, 2, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1158 in the degree row witness data. -/
noncomputable def m1158 : CheckedMaskMove where
  level := 4
  source := 5143
  destination := 126
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1159 in the degree row witness data. -/
noncomputable def m1159 : CheckedMaskMove where
  level := 4
  source := 5143
  destination := 126
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1160 in the degree row witness data. -/
noncomputable def m1160 : CheckedMaskMove where
  level := 4
  source := 5143
  destination := 126
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1161 in the degree row witness data. -/
noncomputable def m1161 : CheckedMaskMove where
  level := 4
  source := 5143
  destination := 126
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1162 in the degree row witness data. -/
noncomputable def m1162 : CheckedMaskMove where
  level := 4
  source := 5151
  destination := 127
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1163 in the degree row witness data. -/
noncomputable def m1163 : CheckedMaskMove where
  level := 4
  source := 5151
  destination := 127
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1164 in the degree row witness data. -/
noncomputable def m1164 : CheckedMaskMove where
  level := 4
  source := 5151
  destination := 127
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1165 in the degree row witness data. -/
noncomputable def m1165 : CheckedMaskMove where
  level := 4
  source := 5151
  destination := 127
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1166 in the degree row witness data. -/
noncomputable def m1166 : CheckedMaskMove where
  level := 4
  source := 5271
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1167 in the degree row witness data. -/
noncomputable def m1167 : CheckedMaskMove where
  level := 4
  source := 5271
  destination := 254
  witness := ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1168 in the degree row witness data. -/
noncomputable def m1168 : CheckedMaskMove where
  level := 4
  source := 5271
  destination := 254
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1169 in the degree row witness data. -/
noncomputable def m1169 : CheckedMaskMove where
  level := 4
  source := 5271
  destination := 254
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1170 in the degree row witness data. -/
noncomputable def m1170 : CheckedMaskMove where
  level := 4
  source := 5271
  destination := 254
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1171 in the degree row witness data. -/
noncomputable def m1171 : CheckedMaskMove where
  level := 4
  source := 9239
  destination := 663
  witness := ⟨#[0, 5, 1, 2, 4, 3], #[0, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1172 in the degree row witness data. -/
noncomputable def m1172 : CheckedMaskMove where
  level := 4
  source := 9239
  destination := 663
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1173 in the degree row witness data. -/
noncomputable def m1173 : CheckedMaskMove where
  level := 4
  source := 9247
  destination := 671
  witness := ⟨#[0, 5, 1, 2, 4, 3], #[0, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1174 in the degree row witness data. -/
noncomputable def m1174 : CheckedMaskMove where
  level := 4
  source := 9247
  destination := 671
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1175 in the degree row witness data. -/
noncomputable def m1175 : CheckedMaskMove where
  level := 4
  source := 9247
  destination := 671
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1176 in the degree row witness data. -/
noncomputable def m1176 : CheckedMaskMove where
  level := 4
  source := 9247
  destination := 671
  witness := ⟨#[0, 5, 2, 4, 3, 1], #[0, 5, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1177 in the degree row witness data. -/
noncomputable def m1177 : CheckedMaskMove where
  level := 4
  source := 9247
  destination := 671
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1178 in the degree row witness data. -/
noncomputable def m1178 : CheckedMaskMove where
  level := 4
  source := 9247
  destination := 671
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1179 in the degree row witness data. -/
noncomputable def m1179 : CheckedMaskMove where
  level := 4
  source := 9367
  destination := 926
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1180 in the degree row witness data. -/
noncomputable def m1180 : CheckedMaskMove where
  level := 4
  source := 9367
  destination := 926
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1181 in the degree row witness data. -/
noncomputable def m1181 : CheckedMaskMove where
  level := 4
  source := 9367
  destination := 926
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1182 in the degree row witness data. -/
noncomputable def m1182 : CheckedMaskMove where
  level := 4
  source := 9367
  destination := 926
  witness := ⟨#[0, 5, 4, 3, 1, 2], #[0, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1183 in the degree row witness data. -/
noncomputable def m1183 : CheckedMaskMove where
  level := 4
  source := 13335
  destination := 701
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1184 in the degree row witness data. -/
noncomputable def m1184 : CheckedMaskMove where
  level := 4
  source := 13343
  destination := 703
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1185 in the degree row witness data. -/
noncomputable def m1185 : CheckedMaskMove where
  level := 4
  source := 13343
  destination := 703
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1186 in the degree row witness data. -/
noncomputable def m1186 : CheckedMaskMove where
  level := 4
  source := 13463
  destination := 958
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1187 in the degree row witness data. -/
noncomputable def m1187 : CheckedMaskMove where
  level := 4
  source := 13463
  destination := 958
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1188 in the degree row witness data. -/
noncomputable def m1188 : CheckedMaskMove where
  level := 4
  source := 1107
  destination := 659
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1189 in the degree row witness data. -/
noncomputable def m1189 : CheckedMaskMove where
  level := 4
  source := 1107
  destination := 659
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1190 in the degree row witness data. -/
noncomputable def m1190 : CheckedMaskMove where
  level := 4
  source := 1111
  destination := 663
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1191 in the degree row witness data. -/
noncomputable def m1191 : CheckedMaskMove where
  level := 4
  source := 1111
  destination := 663
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1192 in the degree row witness data. -/
noncomputable def m1192 : CheckedMaskMove where
  level := 4
  source := 1115
  destination := 663
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1193 in the degree row witness data. -/
noncomputable def m1193 : CheckedMaskMove where
  level := 4
  source := 1115
  destination := 663
  witness := ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1194 in the degree row witness data. -/
noncomputable def m1194 : CheckedMaskMove where
  level := 4
  source := 1119
  destination := 671
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1195 in the degree row witness data. -/
noncomputable def m1195 : CheckedMaskMove where
  level := 4
  source := 1119
  destination := 671
  witness := ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1196 in the degree row witness data. -/
noncomputable def m1196 : CheckedMaskMove where
  level := 4
  source := 1119
  destination := 671
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1197 in the degree row witness data. -/
noncomputable def m1197 : CheckedMaskMove where
  level := 4
  source := 1119
  destination := 671
  witness := ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1198 in the degree row witness data. -/
noncomputable def m1198 : CheckedMaskMove where
  level := 4
  source := 1119
  destination := 671
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1199 in the degree row witness data. -/
noncomputable def m1199 : CheckedMaskMove where
  level := 4
  source := 1119
  destination := 671
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end

/- ENReplay.RowMoves000325.P003 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 1200 in the degree row witness data. -/
noncomputable def m1200 : CheckedMaskMove where
  level := 4
  source := 1119
  destination := 671
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1201 in the degree row witness data. -/
noncomputable def m1201 : CheckedMaskMove where
  level := 4
  source := 1235
  destination := 693
  witness := ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1202 in the degree row witness data. -/
noncomputable def m1202 : CheckedMaskMove where
  level := 4
  source := 1235
  destination := 693
  witness := ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1203 in the degree row witness data. -/
noncomputable def m1203 : CheckedMaskMove where
  level := 4
  source := 1239
  destination := 701
  witness := ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1204 in the degree row witness data. -/
noncomputable def m1204 : CheckedMaskMove where
  level := 4
  source := 5203
  destination := 700
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1205 in the degree row witness data. -/
noncomputable def m1205 : CheckedMaskMove where
  level := 4
  source := 5203
  destination := 700
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1206 in the degree row witness data. -/
noncomputable def m1206 : CheckedMaskMove where
  level := 4
  source := 5207
  destination := 701
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1207 in the degree row witness data. -/
noncomputable def m1207 : CheckedMaskMove where
  level := 4
  source := 5211
  destination := 701
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1208 in the degree row witness data. -/
noncomputable def m1208 : CheckedMaskMove where
  level := 4
  source := 5215
  destination := 703
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1209 in the degree row witness data. -/
noncomputable def m1209 : CheckedMaskMove where
  level := 4
  source := 5215
  destination := 703
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1210 in the degree row witness data. -/
noncomputable def m1210 : CheckedMaskMove where
  level := 4
  source := 5331
  destination := 762
  witness := ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1211 in the degree row witness data. -/
noncomputable def m1211 : CheckedMaskMove where
  level := 4
  source := 5335
  destination := 766
  witness := ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1212 in the degree row witness data. -/
noncomputable def m1212 : CheckedMaskMove where
  level := 4
  source := 5335
  destination := 766
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1213 in the degree row witness data. -/
noncomputable def m1213 : CheckedMaskMove where
  level := 4
  source := 9299
  destination := 922
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1214 in the degree row witness data. -/
noncomputable def m1214 : CheckedMaskMove where
  level := 4
  source := 9299
  destination := 922
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1215 in the degree row witness data. -/
noncomputable def m1215 : CheckedMaskMove where
  level := 4
  source := 9303
  destination := 923
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1216 in the degree row witness data. -/
noncomputable def m1216 : CheckedMaskMove where
  level := 4
  source := 9303
  destination := 923
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1217 in the degree row witness data. -/
noncomputable def m1217 : CheckedMaskMove where
  level := 4
  source := 9307
  destination := 926
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1218 in the degree row witness data. -/
noncomputable def m1218 : CheckedMaskMove where
  level := 4
  source := 9307
  destination := 926
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1219 in the degree row witness data. -/
noncomputable def m1219 : CheckedMaskMove where
  level := 4
  source := 9307
  destination := 926
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1220 in the degree row witness data. -/
noncomputable def m1220 : CheckedMaskMove where
  level := 4
  source := 9311
  destination := 927
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1221 in the degree row witness data. -/
noncomputable def m1221 : CheckedMaskMove where
  level := 4
  source := 9311
  destination := 927
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1222 in the degree row witness data. -/
noncomputable def m1222 : CheckedMaskMove where
  level := 4
  source := 9311
  destination := 927
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1223 in the degree row witness data. -/
noncomputable def m1223 : CheckedMaskMove where
  level := 4
  source := 9427
  destination := 1884
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1224 in the degree row witness data. -/
noncomputable def m1224 : CheckedMaskMove where
  level := 4
  source := 9427
  destination := 1884
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1225 in the degree row witness data. -/
noncomputable def m1225 : CheckedMaskMove where
  level := 4
  source := 9427
  destination := 1884
  witness := ⟨#[3, 0, 1, 4, 5, 2], #[1, 2, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1226 in the degree row witness data. -/
noncomputable def m1226 : CheckedMaskMove where
  level := 4
  source := 9431
  destination := 1885
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1227 in the degree row witness data. -/
noncomputable def m1227 : CheckedMaskMove where
  level := 4
  source := 13395
  destination := 956
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1228 in the degree row witness data. -/
noncomputable def m1228 : CheckedMaskMove where
  level := 4
  source := 13395
  destination := 956
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1229 in the degree row witness data. -/
noncomputable def m1229 : CheckedMaskMove where
  level := 4
  source := 13395
  destination := 956
  witness := ⟨#[1, 4, 2, 0, 3, 5], #[3, 0, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1230 in the degree row witness data. -/
noncomputable def m1230 : CheckedMaskMove where
  level := 4
  source := 13399
  destination := 957
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1231 in the degree row witness data. -/
noncomputable def m1231 : CheckedMaskMove where
  level := 4
  source := 13399
  destination := 957
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1232 in the degree row witness data. -/
noncomputable def m1232 : CheckedMaskMove where
  level := 4
  source := 13399
  destination := 957
  witness := ⟨#[1, 4, 2, 0, 3, 5], #[3, 0, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1233 in the degree row witness data. -/
noncomputable def m1233 : CheckedMaskMove where
  level := 4
  source := 13403
  destination := 958
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1234 in the degree row witness data. -/
noncomputable def m1234 : CheckedMaskMove where
  level := 4
  source := 13403
  destination := 958
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1235 in the degree row witness data. -/
noncomputable def m1235 : CheckedMaskMove where
  level := 4
  source := 13407
  destination := 959
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1236 in the degree row witness data. -/
noncomputable def m1236 : CheckedMaskMove where
  level := 4
  source := 13407
  destination := 959
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1237 in the degree row witness data. -/
noncomputable def m1237 : CheckedMaskMove where
  level := 4
  source := 13523
  destination := 1916
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1238 in the degree row witness data. -/
noncomputable def m1238 : CheckedMaskMove where
  level := 4
  source := 13523
  destination := 1916
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1239 in the degree row witness data. -/
noncomputable def m1239 : CheckedMaskMove where
  level := 4
  source := 13527
  destination := 1917
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1240 in the degree row witness data. -/
noncomputable def m1240 : CheckedMaskMove where
  level := 4
  source := 1555
  destination := 121
  witness := ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1241 in the degree row witness data. -/
noncomputable def m1241 : CheckedMaskMove where
  level := 4
  source := 1555
  destination := 121
  witness := ⟨#[0, 5, 1, 3, 2, 4], #[0, 2, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1242 in the degree row witness data. -/
noncomputable def m1242 : CheckedMaskMove where
  level := 4
  source := 1555
  destination := 121
  witness := ⟨#[1, 2, 0, 4, 5, 3], #[2, 0, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1243 in the degree row witness data. -/
noncomputable def m1243 : CheckedMaskMove where
  level := 4
  source := 1555
  destination := 121
  witness := ⟨#[1, 2, 0, 5, 4, 3], #[2, 0, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1244 in the degree row witness data. -/
noncomputable def m1244 : CheckedMaskMove where
  level := 4
  source := 1555
  destination := 121
  witness := ⟨#[1, 3, 0, 4, 5, 2], #[2, 0, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1245 in the degree row witness data. -/
noncomputable def m1245 : CheckedMaskMove where
  level := 4
  source := 1559
  destination := 123
  witness := ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1246 in the degree row witness data. -/
noncomputable def m1246 : CheckedMaskMove where
  level := 4
  source := 1559
  destination := 123
  witness := ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1247 in the degree row witness data. -/
noncomputable def m1247 : CheckedMaskMove where
  level := 4
  source := 1563
  destination := 123
  witness := ⟨#[0, 4, 1, 3, 2, 5], #[0, 2, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1248 in the degree row witness data. -/
noncomputable def m1248 : CheckedMaskMove where
  level := 4
  source := 1563
  destination := 123
  witness := ⟨#[0, 5, 1, 3, 2, 4], #[0, 2, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1249 in the degree row witness data. -/
noncomputable def m1249 : CheckedMaskMove where
  level := 4
  source := 1567
  destination := 127
  witness := ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1250 in the degree row witness data. -/
noncomputable def m1250 : CheckedMaskMove where
  level := 4
  source := 1567
  destination := 127
  witness := ⟨#[0, 4, 1, 3, 2, 5], #[0, 2, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1251 in the degree row witness data. -/
noncomputable def m1251 : CheckedMaskMove where
  level := 4
  source := 1567
  destination := 127
  witness := ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1252 in the degree row witness data. -/
noncomputable def m1252 : CheckedMaskMove where
  level := 4
  source := 1683
  destination := 693
  witness := ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1253 in the degree row witness data. -/
noncomputable def m1253 : CheckedMaskMove where
  level := 4
  source := 1683
  destination := 693
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1254 in the degree row witness data. -/
noncomputable def m1254 : CheckedMaskMove where
  level := 4
  source := 1687
  destination := 701
  witness := ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1255 in the degree row witness data. -/
noncomputable def m1255 : CheckedMaskMove where
  level := 4
  source := 5651
  destination := 633
  witness := ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1256 in the degree row witness data. -/
noncomputable def m1256 : CheckedMaskMove where
  level := 4
  source := 5651
  destination := 633
  witness := ⟨#[0, 4, 1, 3, 2, 5], #[0, 2, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1257 in the degree row witness data. -/
noncomputable def m1257 : CheckedMaskMove where
  level := 4
  source := 5651
  destination := 633
  witness := ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1258 in the degree row witness data. -/
noncomputable def m1258 : CheckedMaskMove where
  level := 4
  source := 5655
  destination := 635
  witness := ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1259 in the degree row witness data. -/
noncomputable def m1259 : CheckedMaskMove where
  level := 4
  source := 5655
  destination := 635
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1260 in the degree row witness data. -/
noncomputable def m1260 : CheckedMaskMove where
  level := 4
  source := 5655
  destination := 635
  witness := ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1261 in the degree row witness data. -/
noncomputable def m1261 : CheckedMaskMove where
  level := 4
  source := 5655
  destination := 635
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1262 in the degree row witness data. -/
noncomputable def m1262 : CheckedMaskMove where
  level := 4
  source := 5659
  destination := 635
  witness := ⟨#[0, 4, 1, 3, 2, 5], #[0, 2, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1263 in the degree row witness data. -/
noncomputable def m1263 : CheckedMaskMove where
  level := 4
  source := 5659
  destination := 635
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1264 in the degree row witness data. -/
noncomputable def m1264 : CheckedMaskMove where
  level := 4
  source := 5659
  destination := 635
  witness := ⟨#[0, 5, 1, 3, 2, 4], #[0, 2, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1265 in the degree row witness data. -/
noncomputable def m1265 : CheckedMaskMove where
  level := 4
  source := 5663
  destination := 639
  witness := ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1266 in the degree row witness data. -/
noncomputable def m1266 : CheckedMaskMove where
  level := 4
  source := 5663
  destination := 639
  witness := ⟨#[0, 4, 1, 3, 2, 5], #[0, 2, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1267 in the degree row witness data. -/
noncomputable def m1267 : CheckedMaskMove where
  level := 4
  source := 5663
  destination := 639
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1268 in the degree row witness data. -/
noncomputable def m1268 : CheckedMaskMove where
  level := 4
  source := 5663
  destination := 639
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1269 in the degree row witness data. -/
noncomputable def m1269 : CheckedMaskMove where
  level := 4
  source := 5663
  destination := 639
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1270 in the degree row witness data. -/
noncomputable def m1270 : CheckedMaskMove where
  level := 4
  source := 5663
  destination := 639
  witness := ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1271 in the degree row witness data. -/
noncomputable def m1271 : CheckedMaskMove where
  level := 4
  source := 5663
  destination := 639
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1272 in the degree row witness data. -/
noncomputable def m1272 : CheckedMaskMove where
  level := 4
  source := 5779
  destination := 762
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1273 in the degree row witness data. -/
noncomputable def m1273 : CheckedMaskMove where
  level := 4
  source := 5783
  destination := 766
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1274 in the degree row witness data. -/
noncomputable def m1274 : CheckedMaskMove where
  level := 4
  source := 5783
  destination := 766
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1275 in the degree row witness data. -/
noncomputable def m1275 : CheckedMaskMove where
  level := 4
  source := 9747
  destination := 693
  witness := ⟨#[0, 5, 1, 2, 4, 3], #[0, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1276 in the degree row witness data. -/
noncomputable def m1276 : CheckedMaskMove where
  level := 4
  source := 9747
  destination := 693
  witness := ⟨#[1, 4, 0, 3, 5, 2], #[2, 0, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1277 in the degree row witness data. -/
noncomputable def m1277 : CheckedMaskMove where
  level := 4
  source := 9751
  destination := 695
  witness := ⟨#[0, 5, 1, 2, 4, 3], #[0, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1278 in the degree row witness data. -/
noncomputable def m1278 : CheckedMaskMove where
  level := 4
  source := 9755
  destination := 701
  witness := ⟨#[0, 5, 1, 2, 4, 3], #[0, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1279 in the degree row witness data. -/
noncomputable def m1279 : CheckedMaskMove where
  level := 4
  source := 9759
  destination := 703
  witness := ⟨#[0, 5, 1, 2, 4, 3], #[0, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1280 in the degree row witness data. -/
noncomputable def m1280 : CheckedMaskMove where
  level := 4
  source := 9759
  destination := 703
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1281 in the degree row witness data. -/
noncomputable def m1281 : CheckedMaskMove where
  level := 4
  source := 9875
  destination := 1884
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1282 in the degree row witness data. -/
noncomputable def m1282 : CheckedMaskMove where
  level := 4
  source := 9875
  destination := 1884
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1283 in the degree row witness data. -/
noncomputable def m1283 : CheckedMaskMove where
  level := 4
  source := 9875
  destination := 1884
  witness := ⟨#[3, 1, 0, 4, 5, 2], #[2, 1, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1284 in the degree row witness data. -/
noncomputable def m1284 : CheckedMaskMove where
  level := 4
  source := 9879
  destination := 1885
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1285 in the degree row witness data. -/
noncomputable def m1285 : CheckedMaskMove where
  level := 4
  source := 13843
  destination := 762
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1286 in the degree row witness data. -/
noncomputable def m1286 : CheckedMaskMove where
  level := 4
  source := 13847
  destination := 763
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1287 in the degree row witness data. -/
noncomputable def m1287 : CheckedMaskMove where
  level := 4
  source := 13851
  destination := 766
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1288 in the degree row witness data. -/
noncomputable def m1288 : CheckedMaskMove where
  level := 4
  source := 13851
  destination := 766
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1289 in the degree row witness data. -/
noncomputable def m1289 : CheckedMaskMove where
  level := 4
  source := 13855
  destination := 767
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1290 in the degree row witness data. -/
noncomputable def m1290 : CheckedMaskMove where
  level := 4
  source := 13855
  destination := 767
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1291 in the degree row witness data. -/
noncomputable def m1291 : CheckedMaskMove where
  level := 4
  source := 13971
  destination := 1916
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1292 in the degree row witness data. -/
noncomputable def m1292 : CheckedMaskMove where
  level := 4
  source := 13971
  destination := 1916
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1293 in the degree row witness data. -/
noncomputable def m1293 : CheckedMaskMove where
  level := 4
  source := 13975
  destination := 1917
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1294 in the degree row witness data. -/
noncomputable def m1294 : CheckedMaskMove where
  level := 3
  source := 427
  destination := 221
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1295 in the degree row witness data. -/
noncomputable def m1295 : CheckedMaskMove where
  level := 3
  source := 427
  destination := 221
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1296 in the degree row witness data. -/
noncomputable def m1296 : CheckedMaskMove where
  level := 3
  source := 431
  destination := 223
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1297 in the degree row witness data. -/
noncomputable def m1297 : CheckedMaskMove where
  level := 3
  source := 431
  destination := 223
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1298 in the degree row witness data. -/
noncomputable def m1298 : CheckedMaskMove where
  level := 3
  source := 483
  destination := 126
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1299 in the degree row witness data. -/
noncomputable def m1299 : CheckedMaskMove where
  level := 3
  source := 483
  destination := 126
  witness := ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1300 in the degree row witness data. -/
noncomputable def m1300 : CheckedMaskMove where
  level := 3
  source := 487
  destination := 254
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1301 in the degree row witness data. -/
noncomputable def m1301 : CheckedMaskMove where
  level := 3
  source := 487
  destination := 254
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1302 in the degree row witness data. -/
noncomputable def m1302 : CheckedMaskMove where
  level := 3
  source := 939
  destination := 254
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1303 in the degree row witness data. -/
noncomputable def m1303 : CheckedMaskMove where
  level := 3
  source := 939
  destination := 254
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1304 in the degree row witness data. -/
noncomputable def m1304 : CheckedMaskMove where
  level := 3
  source := 939
  destination := 254
  witness := ⟨#[1, 4, 2, 0, 3], #[3, 0, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1305 in the degree row witness data. -/
noncomputable def m1305 : CheckedMaskMove where
  level := 3
  source := 943
  destination := 255
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1306 in the degree row witness data. -/
noncomputable def m1306 : CheckedMaskMove where
  level := 3
  source := 943
  destination := 255
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1307 in the degree row witness data. -/
noncomputable def m1307 : CheckedMaskMove where
  level := 3
  source := 943
  destination := 255
  witness := ⟨#[1, 4, 2, 0, 3], #[3, 0, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1308 in the degree row witness data. -/
noncomputable def m1308 : CheckedMaskMove where
  level := 3
  source := 999
  destination := 495
  witness := ⟨#[1, 3, 4, 0, 2], #[3, 0, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1309 in the degree row witness data. -/
noncomputable def m1309 : CheckedMaskMove where
  level := 3
  source := 999
  destination := 495
  witness := ⟨#[1, 4, 3, 0, 2], #[3, 0, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1310 in the degree row witness data. -/
noncomputable def m1310 : CheckedMaskMove where
  level := 3
  source := 999
  destination := 495
  witness := ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1311 in the degree row witness data. -/
noncomputable def m1311 : CheckedMaskMove where
  level := 3
  source := 999
  destination := 495
  witness := ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1312 in the degree row witness data. -/
noncomputable def m1312 : CheckedMaskMove where
  level := 4
  source := 1619
  destination := 693
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1313 in the degree row witness data. -/
noncomputable def m1313 : CheckedMaskMove where
  level := 4
  source := 1619
  destination := 693
  witness := ⟨#[1, 2, 0, 3, 5, 4], #[2, 0, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1314 in the degree row witness data. -/
noncomputable def m1314 : CheckedMaskMove where
  level := 4
  source := 1623
  destination := 695
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1315 in the degree row witness data. -/
noncomputable def m1315 : CheckedMaskMove where
  level := 4
  source := 1627
  destination := 701
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1316 in the degree row witness data. -/
noncomputable def m1316 : CheckedMaskMove where
  level := 4
  source := 1631
  destination := 703
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1317 in the degree row witness data. -/
noncomputable def m1317 : CheckedMaskMove where
  level := 4
  source := 1631
  destination := 703
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1318 in the degree row witness data. -/
noncomputable def m1318 : CheckedMaskMove where
  level := 4
  source := 1747
  destination := 954
  witness := ⟨#[2, 0, 1, 4, 5, 3], #[1, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1319 in the degree row witness data. -/
noncomputable def m1319 : CheckedMaskMove where
  level := 4
  source := 1747
  destination := 954
  witness := ⟨#[2, 1, 0, 4, 5, 3], #[2, 1, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1320 in the degree row witness data. -/
noncomputable def m1320 : CheckedMaskMove where
  level := 4
  source := 1751
  destination := 1751
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1321 in the degree row witness data. -/
noncomputable def m1321 : CheckedMaskMove where
  level := 4
  source := 1751
  destination := 1751
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1322 in the degree row witness data. -/
noncomputable def m1322 : CheckedMaskMove where
  level := 4
  source := 5715
  destination := 762
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1323 in the degree row witness data. -/
noncomputable def m1323 : CheckedMaskMove where
  level := 4
  source := 5719
  destination := 763
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1324 in the degree row witness data. -/
noncomputable def m1324 : CheckedMaskMove where
  level := 4
  source := 5723
  destination := 766
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1325 in the degree row witness data. -/
noncomputable def m1325 : CheckedMaskMove where
  level := 4
  source := 5723
  destination := 766
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1326 in the degree row witness data. -/
noncomputable def m1326 : CheckedMaskMove where
  level := 4
  source := 5727
  destination := 767
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1327 in the degree row witness data. -/
noncomputable def m1327 : CheckedMaskMove where
  level := 4
  source := 5727
  destination := 767
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1328 in the degree row witness data. -/
noncomputable def m1328 : CheckedMaskMove where
  level := 4
  source := 5843
  destination := 1788
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1329 in the degree row witness data. -/
noncomputable def m1329 : CheckedMaskMove where
  level := 4
  source := 5843
  destination := 1788
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1330 in the degree row witness data. -/
noncomputable def m1330 : CheckedMaskMove where
  level := 4
  source := 5847
  destination := 1789
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1331 in the degree row witness data. -/
noncomputable def m1331 : CheckedMaskMove where
  level := 4
  source := 5847
  destination := 1789
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1332 in the degree row witness data. -/
noncomputable def m1332 : CheckedMaskMove where
  level := 4
  source := 9811
  destination := 954
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1333 in the degree row witness data. -/
noncomputable def m1333 : CheckedMaskMove where
  level := 4
  source := 9811
  destination := 954
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1334 in the degree row witness data. -/
noncomputable def m1334 : CheckedMaskMove where
  level := 4
  source := 9811
  destination := 954
  witness := ⟨#[1, 4, 2, 0, 3, 5], #[3, 0, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1335 in the degree row witness data. -/
noncomputable def m1335 : CheckedMaskMove where
  level := 4
  source := 9811
  destination := 954
  witness := ⟨#[1, 5, 2, 0, 3, 4], #[3, 0, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1336 in the degree row witness data. -/
noncomputable def m1336 : CheckedMaskMove where
  level := 4
  source := 9815
  destination := 955
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1337 in the degree row witness data. -/
noncomputable def m1337 : CheckedMaskMove where
  level := 4
  source := 9815
  destination := 955
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1338 in the degree row witness data. -/
noncomputable def m1338 : CheckedMaskMove where
  level := 4
  source := 9819
  destination := 958
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1339 in the degree row witness data. -/
noncomputable def m1339 : CheckedMaskMove where
  level := 4
  source := 9819
  destination := 958
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1340 in the degree row witness data. -/
noncomputable def m1340 : CheckedMaskMove where
  level := 4
  source := 9823
  destination := 959
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1341 in the degree row witness data. -/
noncomputable def m1341 : CheckedMaskMove where
  level := 4
  source := 9823
  destination := 959
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1342 in the degree row witness data. -/
noncomputable def m1342 : CheckedMaskMove where
  level := 4
  source := 9939
  destination := 2012
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1343 in the degree row witness data. -/
noncomputable def m1343 : CheckedMaskMove where
  level := 4
  source := 9939
  destination := 2012
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1344 in the degree row witness data. -/
noncomputable def m1344 : CheckedMaskMove where
  level := 4
  source := 9939
  destination := 2012
  witness := ⟨#[1, 3, 4, 0, 2, 5], #[3, 0, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1345 in the degree row witness data. -/
noncomputable def m1345 : CheckedMaskMove where
  level := 4
  source := 9939
  destination := 2012
  witness := ⟨#[1, 4, 3, 0, 2, 5], #[3, 0, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1346 in the degree row witness data. -/
noncomputable def m1346 : CheckedMaskMove where
  level := 4
  source := 9939
  destination := 2012
  witness := ⟨#[3, 0, 1, 4, 5, 2], #[1, 2, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1347 in the degree row witness data. -/
noncomputable def m1347 : CheckedMaskMove where
  level := 4
  source := 9939
  destination := 2012
  witness := ⟨#[3, 1, 0, 4, 5, 2], #[2, 1, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1348 in the degree row witness data. -/
noncomputable def m1348 : CheckedMaskMove where
  level := 4
  source := 9939
  destination := 2012
  witness := ⟨#[4, 0, 1, 3, 5, 2], #[1, 2, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1349 in the degree row witness data. -/
noncomputable def m1349 : CheckedMaskMove where
  level := 4
  source := 9943
  destination := 2013
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1350 in the degree row witness data. -/
noncomputable def m1350 : CheckedMaskMove where
  level := 4
  source := 9943
  destination := 2013
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1351 in the degree row witness data. -/
noncomputable def m1351 : CheckedMaskMove where
  level := 4
  source := 13907
  destination := 958
  witness := ⟨#[1, 4, 2, 0, 3, 5], #[3, 0, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1352 in the degree row witness data. -/
noncomputable def m1352 : CheckedMaskMove where
  level := 4
  source := 13907
  destination := 958
  witness := ⟨#[1, 5, 2, 0, 3, 4], #[3, 0, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1353 in the degree row witness data. -/
noncomputable def m1353 : CheckedMaskMove where
  level := 4
  source := 13911
  destination := 959
  witness := ⟨#[1, 4, 2, 0, 3, 5], #[3, 0, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1354 in the degree row witness data. -/
noncomputable def m1354 : CheckedMaskMove where
  level := 4
  source := 13911
  destination := 959
  witness := ⟨#[1, 5, 2, 0, 3, 4], #[3, 0, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1355 in the degree row witness data. -/
noncomputable def m1355 : CheckedMaskMove where
  level := 4
  source := 13915
  destination := 1022
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1356 in the degree row witness data. -/
noncomputable def m1356 : CheckedMaskMove where
  level := 4
  source := 13915
  destination := 1022
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1357 in the degree row witness data. -/
noncomputable def m1357 : CheckedMaskMove where
  level := 4
  source := 13915
  destination := 1022
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1358 in the degree row witness data. -/
noncomputable def m1358 : CheckedMaskMove where
  level := 4
  source := 13915
  destination := 1022
  witness := ⟨#[1, 4, 2, 0, 3, 5], #[3, 0, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1359 in the degree row witness data. -/
noncomputable def m1359 : CheckedMaskMove where
  level := 4
  source := 13915
  destination := 1022
  witness := ⟨#[1, 5, 2, 0, 3, 4], #[3, 0, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1360 in the degree row witness data. -/
noncomputable def m1360 : CheckedMaskMove where
  level := 4
  source := 13919
  destination := 1023
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1361 in the degree row witness data. -/
noncomputable def m1361 : CheckedMaskMove where
  level := 4
  source := 13919
  destination := 1023
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1362 in the degree row witness data. -/
noncomputable def m1362 : CheckedMaskMove where
  level := 4
  source := 13919
  destination := 1023
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1363 in the degree row witness data. -/
noncomputable def m1363 : CheckedMaskMove where
  level := 4
  source := 14035
  destination := 2014
  witness := ⟨#[1, 3, 4, 0, 2, 5], #[3, 0, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1364 in the degree row witness data. -/
noncomputable def m1364 : CheckedMaskMove where
  level := 4
  source := 14035
  destination := 2014
  witness := ⟨#[1, 4, 3, 0, 2, 5], #[3, 0, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1365 in the degree row witness data. -/
noncomputable def m1365 : CheckedMaskMove where
  level := 4
  source := 14039
  destination := 2015
  witness := ⟨#[1, 3, 4, 0, 2, 5], #[3, 0, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1366 in the degree row witness data. -/
noncomputable def m1366 : CheckedMaskMove where
  level := 4
  source := 14039
  destination := 2015
  witness := ⟨#[1, 4, 3, 0, 2, 5], #[3, 0, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1367 in the degree row witness data. -/
noncomputable def m1367 : CheckedMaskMove where
  level := 3
  source := 487
  destination := 254
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1368 in the degree row witness data. -/
noncomputable def m1368 : CheckedMaskMove where
  level := 3
  source := 487
  destination := 254
  witness := ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1369 in the degree row witness data. -/
noncomputable def m1369 : CheckedMaskMove where
  level := 4
  source := 539
  destination := 61
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1370 in the degree row witness data. -/
noncomputable def m1370 : CheckedMaskMove where
  level := 4
  source := 539
  destination := 61
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1371 in the degree row witness data. -/
noncomputable def m1371 : CheckedMaskMove where
  level := 4
  source := 1055
  destination := 63
  witness := ⟨#[0, 3, 2, 5, 1, 4], #[0, 4, 2, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1372 in the degree row witness data. -/
noncomputable def m1372 : CheckedMaskMove where
  level := 4
  source := 2571
  destination := 121
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1373 in the degree row witness data. -/
noncomputable def m1373 : CheckedMaskMove where
  level := 4
  source := 2571
  destination := 121
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1374 in the degree row witness data. -/
noncomputable def m1374 : CheckedMaskMove where
  level := 4
  source := 2571
  destination := 121
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1375 in the degree row witness data. -/
noncomputable def m1375 : CheckedMaskMove where
  level := 4
  source := 2587
  destination := 123
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1376 in the degree row witness data. -/
noncomputable def m1376 : CheckedMaskMove where
  level := 4
  source := 2827
  destination := 693
  witness := ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1377 in the degree row witness data. -/
noncomputable def m1377 : CheckedMaskMove where
  level := 4
  source := 2827
  destination := 693
  witness := ⟨#[1, 2, 0, 5, 4, 3], #[2, 0, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1378 in the degree row witness data. -/
noncomputable def m1378 : CheckedMaskMove where
  level := 4
  source := 8731
  destination := 126
  witness := ⟨#[0, 4, 3, 1, 5, 2], #[0, 3, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1379 in the degree row witness data. -/
noncomputable def m1379 : CheckedMaskMove where
  level := 4
  source := 9247
  destination := 671
  witness := ⟨#[0, 5, 3, 4, 2, 1], #[0, 5, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1380 in the degree row witness data. -/
noncomputable def m1380 : CheckedMaskMove where
  level := 4
  source := 9815
  destination := 955
  witness := ⟨#[1, 4, 2, 0, 3, 5], #[3, 0, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1381 in the degree row witness data. -/
noncomputable def m1381 : CheckedMaskMove where
  level := 4
  source := 9815
  destination := 955
  witness := ⟨#[1, 5, 2, 0, 3, 4], #[3, 0, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1382 in the degree row witness data. -/
noncomputable def m1382 : CheckedMaskMove where
  level := 4
  source := 9943
  destination := 2013
  witness := ⟨#[1, 3, 4, 0, 2, 5], #[3, 0, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1383 in the degree row witness data. -/
noncomputable def m1383 : CheckedMaskMove where
  level := 4
  source := 9943
  destination := 2013
  witness := ⟨#[1, 4, 3, 0, 2, 5], #[3, 0, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1384 in the degree row witness data. -/
noncomputable def m1384 : CheckedMaskMove where
  level := 4
  source := 10763
  destination := 633
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1385 in the degree row witness data. -/
noncomputable def m1385 : CheckedMaskMove where
  level := 4
  source := 10763
  destination := 633
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1386 in the degree row witness data. -/
noncomputable def m1386 : CheckedMaskMove where
  level := 4
  source := 10779
  destination := 635
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1387 in the degree row witness data. -/
noncomputable def m1387 : CheckedMaskMove where
  level := 4
  source := 10779
  destination := 635
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1388 in the degree row witness data. -/
noncomputable def m1388 : CheckedMaskMove where
  level := 4
  source := 11019
  destination := 762
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1389 in the degree row witness data. -/
noncomputable def m1389 : CheckedMaskMove where
  level := 4
  source := 13919
  destination := 1023
  witness := ⟨#[1, 4, 2, 0, 3, 5], #[3, 0, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1390 in the degree row witness data. -/
noncomputable def m1390 : CheckedMaskMove where
  level := 4
  source := 13919
  destination := 1023
  witness := ⟨#[1, 5, 2, 0, 3, 4], #[3, 0, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1391 in the degree row witness data. -/
noncomputable def m1391 : CheckedMaskMove where
  level := 4
  source := 16923
  destination := 663
  witness := ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1392 in the degree row witness data. -/
noncomputable def m1392 : CheckedMaskMove where
  level := 4
  source := 16923
  destination := 663
  witness := ⟨#[0, 5, 1, 4, 3, 2], #[0, 2, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1393 in the degree row witness data. -/
noncomputable def m1393 : CheckedMaskMove where
  level := 4
  source := 18955
  destination := 693
  witness := ⟨#[0, 5, 1, 4, 3, 2], #[0, 2, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1394 in the degree row witness data. -/
noncomputable def m1394 : CheckedMaskMove where
  level := 4
  source := 18955
  destination := 693
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1395 in the degree row witness data. -/
noncomputable def m1395 : CheckedMaskMove where
  level := 4
  source := 18971
  destination := 695
  witness := ⟨#[0, 5, 1, 4, 3, 2], #[0, 2, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1396 in the degree row witness data. -/
noncomputable def m1396 : CheckedMaskMove where
  level := 4
  source := 19211
  destination := 954
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1397 in the degree row witness data. -/
noncomputable def m1397 : CheckedMaskMove where
  level := 4
  source := 25115
  destination := 701
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1398 in the degree row witness data. -/
noncomputable def m1398 : CheckedMaskMove where
  level := 4
  source := 27147
  destination := 762
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1399 in the degree row witness data. -/
noncomputable def m1399 : CheckedMaskMove where
  level := 4
  source := 27163
  destination := 763
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1400 in the degree row witness data. -/
noncomputable def m1400 : CheckedMaskMove where
  level := 4
  source := 27403
  destination := 958
  witness := ⟨#[1, 4, 2, 3, 5, 0], #[5, 0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1401 in the degree row witness data. -/
noncomputable def m1401 : CheckedMaskMove where
  level := 5
  source := 10283
  destination := 249
  witness := ⟨#[0, 4, 1, 2, 5, 3, 6], #[0, 2, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1402 in the degree row witness data. -/
noncomputable def m1402 : CheckedMaskMove where
  level := 5
  source := 10283
  destination := 249
  witness := ⟨#[0, 4, 1, 2, 6, 3, 5], #[0, 2, 3, 5, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1403 in the degree row witness data. -/
noncomputable def m1403 : CheckedMaskMove where
  level := 5
  source := 10283
  destination := 249
  witness := ⟨#[0, 4, 1, 3, 5, 2, 6], #[0, 2, 5, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1404 in the degree row witness data. -/
noncomputable def m1404 : CheckedMaskMove where
  level := 5
  source := 10283
  destination := 249
  witness := ⟨#[0, 5, 1, 2, 6, 3, 4], #[0, 2, 3, 5, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1405 in the degree row witness data. -/
noncomputable def m1405 : CheckedMaskMove where
  level := 5
  source := 10299
  destination := 251
  witness := ⟨#[0, 4, 1, 3, 5, 2, 6], #[0, 2, 5, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1406 in the degree row witness data. -/
noncomputable def m1406 : CheckedMaskMove where
  level := 5
  source := 10299
  destination := 251
  witness := ⟨#[0, 4, 1, 3, 6, 2, 5], #[0, 2, 5, 3, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1407 in the degree row witness data. -/
noncomputable def m1407 : CheckedMaskMove where
  level := 5
  source := 10299
  destination := 251
  witness := ⟨#[0, 5, 1, 3, 6, 2, 4], #[0, 2, 5, 3, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1408 in the degree row witness data. -/
noncomputable def m1408 : CheckedMaskMove where
  level := 5
  source := 10795
  destination := 2421
  witness := ⟨#[0, 3, 1, 4, 5, 2, 6], #[0, 2, 5, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1409 in the degree row witness data. -/
noncomputable def m1409 : CheckedMaskMove where
  level := 5
  source := 10795
  destination := 2421
  witness := ⟨#[0, 3, 1, 4, 6, 2, 5], #[0, 2, 5, 1, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1410 in the degree row witness data. -/
noncomputable def m1410 : CheckedMaskMove where
  level := 5
  source := 75819
  destination := 2297
  witness := ⟨#[0, 4, 1, 2, 5, 3, 6], #[0, 2, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1411 in the degree row witness data. -/
noncomputable def m1411 : CheckedMaskMove where
  level := 5
  source := 75819
  destination := 2297
  witness := ⟨#[0, 4, 1, 2, 6, 3, 5], #[0, 2, 3, 5, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1412 in the degree row witness data. -/
noncomputable def m1412 : CheckedMaskMove where
  level := 5
  source := 75819
  destination := 2297
  witness := ⟨#[0, 4, 1, 3, 5, 2, 6], #[0, 2, 5, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1413 in the degree row witness data. -/
noncomputable def m1413 : CheckedMaskMove where
  level := 5
  source := 75819
  destination := 2297
  witness := ⟨#[0, 5, 1, 2, 6, 3, 4], #[0, 2, 3, 5, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1414 in the degree row witness data. -/
noncomputable def m1414 : CheckedMaskMove where
  level := 5
  source := 75835
  destination := 2299
  witness := ⟨#[0, 4, 1, 3, 5, 2, 6], #[0, 2, 5, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1415 in the degree row witness data. -/
noncomputable def m1415 : CheckedMaskMove where
  level := 5
  source := 75835
  destination := 2299
  witness := ⟨#[0, 4, 1, 3, 6, 2, 5], #[0, 2, 5, 3, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1416 in the degree row witness data. -/
noncomputable def m1416 : CheckedMaskMove where
  level := 5
  source := 75835
  destination := 2299
  witness := ⟨#[0, 4, 2, 3, 5, 1, 6], #[0, 5, 2, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1417 in the degree row witness data. -/
noncomputable def m1417 : CheckedMaskMove where
  level := 5
  source := 75835
  destination := 2299
  witness := ⟨#[0, 5, 1, 3, 6, 2, 4], #[0, 2, 5, 3, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1418 in the degree row witness data. -/
noncomputable def m1418 : CheckedMaskMove where
  level := 5
  source := 76331
  destination := 2554
  witness := ⟨#[0, 4, 2, 3, 5, 1, 6], #[0, 5, 2, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1419 in the degree row witness data. -/
noncomputable def m1419 : CheckedMaskMove where
  level := 5
  source := 76331
  destination := 2554
  witness := ⟨#[0, 4, 2, 3, 6, 1, 5], #[0, 5, 2, 3, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1420 in the degree row witness data. -/
noncomputable def m1420 : CheckedMaskMove where
  level := 5
  source := 141355
  destination := 2421
  witness := ⟨#[0, 5, 1, 2, 6, 4, 3], #[0, 2, 3, 6, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1421 in the degree row witness data. -/
noncomputable def m1421 : CheckedMaskMove where
  level := 5
  source := 141371
  destination := 2429
  witness := ⟨#[0, 5, 1, 2, 6, 4, 3], #[0, 2, 3, 6, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1422 in the degree row witness data. -/
noncomputable def m1422 : CheckedMaskMove where
  level := 5
  source := 141867
  destination := 6844
  witness := ⟨#[0, 4, 3, 1, 6, 2, 5], #[0, 3, 5, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1423 in the degree row witness data. -/
noncomputable def m1423 : CheckedMaskMove where
  level := 5
  source := 141867
  destination := 6844
  witness := ⟨#[0, 5, 3, 2, 6, 1, 4], #[0, 5, 3, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1424 in the degree row witness data. -/
noncomputable def m1424 : CheckedMaskMove where
  level := 5
  source := 206891
  destination := 2554
  witness := ⟨#[0, 5, 2, 1, 6, 3, 4], #[0, 3, 2, 5, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1425 in the degree row witness data. -/
noncomputable def m1425 : CheckedMaskMove where
  level := 5
  source := 206907
  destination := 2558
  witness := ⟨#[0, 5, 2, 1, 6, 3, 4], #[0, 3, 2, 5, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1426 in the degree row witness data. -/
noncomputable def m1426 : CheckedMaskMove where
  level := 5
  source := 206907
  destination := 2558
  witness := ⟨#[0, 5, 3, 1, 6, 2, 4], #[0, 3, 5, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1427 in the degree row witness data. -/
noncomputable def m1427 : CheckedMaskMove where
  level := 5
  source := 207403
  destination := 6908
  witness := ⟨#[0, 4, 3, 1, 6, 2, 5], #[0, 3, 5, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1428 in the degree row witness data. -/
noncomputable def m1428 : CheckedMaskMove where
  level := 5
  source := 207403
  destination := 6908
  witness := ⟨#[0, 5, 3, 2, 6, 1, 4], #[0, 5, 3, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1429 in the degree row witness data. -/
noncomputable def m1429 : CheckedMaskMove where
  level := 5
  source := 272427
  destination := 2421
  witness := ⟨#[0, 5, 1, 4, 3, 2, 6], #[0, 2, 5, 4, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1430 in the degree row witness data. -/
noncomputable def m1430 : CheckedMaskMove where
  level := 5
  source := 272427
  destination := 2421
  witness := ⟨#[0, 6, 1, 4, 3, 2, 5], #[0, 2, 5, 4, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1431 in the degree row witness data. -/
noncomputable def m1431 : CheckedMaskMove where
  level := 5
  source := 272443
  destination := 2423
  witness := ⟨#[0, 5, 1, 4, 3, 2, 6], #[0, 2, 5, 4, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1432 in the degree row witness data. -/
noncomputable def m1432 : CheckedMaskMove where
  level := 5
  source := 272443
  destination := 2423
  witness := ⟨#[0, 6, 1, 4, 3, 2, 5], #[0, 2, 5, 4, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1433 in the degree row witness data. -/
noncomputable def m1433 : CheckedMaskMove where
  level := 5
  source := 272939
  destination := 2938
  witness := ⟨#[0, 4, 2, 3, 5, 1, 6], #[0, 5, 2, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1434 in the degree row witness data. -/
noncomputable def m1434 : CheckedMaskMove where
  level := 5
  source := 337963
  destination := 2554
  witness := ⟨#[0, 5, 2, 3, 4, 1, 6], #[0, 5, 2, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1435 in the degree row witness data. -/
noncomputable def m1435 : CheckedMaskMove where
  level := 5
  source := 337963
  destination := 2554
  witness := ⟨#[0, 6, 2, 3, 4, 1, 5], #[0, 5, 2, 3, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1436 in the degree row witness data. -/
noncomputable def m1436 : CheckedMaskMove where
  level := 5
  source := 337979
  destination := 2555
  witness := ⟨#[0, 5, 2, 3, 4, 1, 6], #[0, 5, 2, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1437 in the degree row witness data. -/
noncomputable def m1437 : CheckedMaskMove where
  level := 5
  source := 337979
  destination := 2555
  witness := ⟨#[0, 6, 2, 3, 4, 1, 5], #[0, 5, 2, 3, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1438 in the degree row witness data. -/
noncomputable def m1438 : CheckedMaskMove where
  level := 5
  source := 338475
  destination := 3066
  witness := ⟨#[0, 4, 2, 3, 5, 1, 6], #[0, 5, 2, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1439 in the degree row witness data. -/
noncomputable def m1439 : CheckedMaskMove where
  level := 5
  source := 403499
  destination := 6844
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1440 in the degree row witness data. -/
noncomputable def m1440 : CheckedMaskMove where
  level := 5
  source := 403515
  destination := 6845
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1441 in the degree row witness data. -/
noncomputable def m1441 : CheckedMaskMove where
  level := 5
  source := 404011
  destination := 7868
  witness := ⟨#[0, 5, 3, 2, 6, 1, 4], #[0, 5, 3, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1442 in the degree row witness data. -/
noncomputable def m1442 : CheckedMaskMove where
  level := 5
  source := 469035
  destination := 6908
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1443 in the degree row witness data. -/
noncomputable def m1443 : CheckedMaskMove where
  level := 5
  source := 469051
  destination := 6909
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1444 in the degree row witness data. -/
noncomputable def m1444 : CheckedMaskMove where
  level := 5
  source := 469547
  destination := 7932
  witness := ⟨#[0, 5, 3, 2, 6, 1, 4], #[0, 5, 3, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1445 in the degree row witness data. -/
noncomputable def m1445 : CheckedMaskMove where
  level := 5
  source := 534571
  destination := 2545
  witness := ⟨#[1, 4, 0, 5, 2, 6, 3], #[2, 0, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1446 in the degree row witness data. -/
noncomputable def m1446 : CheckedMaskMove where
  level := 5
  source := 534571
  destination := 2545
  witness := ⟨#[1, 4, 0, 5, 3, 6, 2], #[2, 0, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1447 in the degree row witness data. -/
noncomputable def m1447 : CheckedMaskMove where
  level := 5
  source := 534571
  destination := 2545
  witness := ⟨#[1, 4, 0, 6, 2, 5, 3], #[2, 0, 4, 6, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1448 in the degree row witness data. -/
noncomputable def m1448 : CheckedMaskMove where
  level := 5
  source := 534587
  destination := 2863
  witness := ⟨#[0, 6, 1, 5, 2, 4, 3], #[0, 2, 4, 6, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1449 in the degree row witness data. -/
noncomputable def m1449 : CheckedMaskMove where
  level := 5
  source := 534587
  destination := 2863
  witness := ⟨#[0, 6, 1, 5, 3, 4, 2], #[0, 2, 6, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1450 in the degree row witness data. -/
noncomputable def m1450 : CheckedMaskMove where
  level := 5
  source := 535083
  destination := 39538
  witness := ⟨#[2, 1, 0, 6, 3, 5, 4], #[2, 1, 0, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1451 in the degree row witness data. -/
noncomputable def m1451 : CheckedMaskMove where
  level := 5
  source := 535083
  destination := 39538
  witness := ⟨#[2, 1, 0, 6, 4, 5, 3], #[2, 1, 0, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1452 in the degree row witness data. -/
noncomputable def m1452 : CheckedMaskMove where
  level := 5
  source := 600107
  destination := 39475
  witness := ⟨#[0, 6, 2, 3, 1, 4, 5], #[0, 4, 2, 3, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1453 in the degree row witness data. -/
noncomputable def m1453 : CheckedMaskMove where
  level := 5
  source := 600107
  destination := 39475
  witness := ⟨#[0, 6, 2, 3, 5, 4, 1], #[0, 6, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1454 in the degree row witness data. -/
noncomputable def m1454 : CheckedMaskMove where
  level := 5
  source := 600107
  destination := 39475
  witness := ⟨#[0, 6, 2, 4, 1, 3, 5], #[0, 4, 2, 5, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1455 in the degree row witness data. -/
noncomputable def m1455 : CheckedMaskMove where
  level := 5
  source := 600123
  destination := 39479
  witness := ⟨#[0, 6, 2, 4, 1, 3, 5], #[0, 4, 2, 5, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1456 in the degree row witness data. -/
noncomputable def m1456 : CheckedMaskMove where
  level := 5
  source := 600123
  destination := 39479
  witness := ⟨#[0, 6, 2, 4, 5, 3, 1], #[0, 6, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1457 in the degree row witness data. -/
noncomputable def m1457 : CheckedMaskMove where
  level := 5
  source := 600123
  destination := 39479
  witness := ⟨#[0, 6, 3, 4, 1, 2, 5], #[0, 4, 5, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1458 in the degree row witness data. -/
noncomputable def m1458 : CheckedMaskMove where
  level := 5
  source := 600619
  destination := 42422
  witness := ⟨#[0, 6, 3, 4, 2, 1, 5], #[0, 5, 4, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1459 in the degree row witness data. -/
noncomputable def m1459 : CheckedMaskMove where
  level := 5
  source := 600619
  destination := 42422
  witness := ⟨#[0, 6, 3, 4, 5, 1, 2], #[0, 5, 6, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1460 in the degree row witness data. -/
noncomputable def m1460 : CheckedMaskMove where
  level := 5
  source := 665643
  destination := 6827
  witness := ⟨#[0, 6, 1, 3, 4, 5, 2], #[0, 2, 6, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1461 in the degree row witness data. -/
noncomputable def m1461 : CheckedMaskMove where
  level := 5
  source := 665659
  destination := 6843
  witness := ⟨#[0, 6, 1, 3, 4, 5, 2], #[0, 2, 6, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1462 in the degree row witness data. -/
noncomputable def m1462 : CheckedMaskMove where
  level := 5
  source := 665659
  destination := 6843
  witness := ⟨#[0, 6, 2, 3, 5, 4, 1], #[0, 6, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1463 in the degree row witness data. -/
noncomputable def m1463 : CheckedMaskMove where
  level := 5
  source := 666155
  destination := 44341
  witness := ⟨#[0, 5, 3, 4, 6, 2, 1], #[0, 6, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1464 in the degree row witness data. -/
noncomputable def m1464 : CheckedMaskMove where
  level := 5
  source := 731179
  destination := 39541
  witness := ⟨#[0, 6, 3, 2, 5, 4, 1], #[0, 6, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1465 in the degree row witness data. -/
noncomputable def m1465 : CheckedMaskMove where
  level := 5
  source := 731195
  destination := 39549
  witness := ⟨#[0, 6, 3, 2, 5, 4, 1], #[0, 6, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1466 in the degree row witness data. -/
noncomputable def m1466 : CheckedMaskMove where
  level := 5
  source := 731195
  destination := 39549
  witness := ⟨#[0, 6, 4, 2, 5, 3, 1], #[0, 6, 3, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1467 in the degree row witness data. -/
noncomputable def m1467 : CheckedMaskMove where
  level := 5
  source := 731691
  destination := 44474
  witness := ⟨#[0, 6, 4, 3, 5, 1, 2], #[0, 5, 6, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1468 in the degree row witness data. -/
noncomputable def m1468 : CheckedMaskMove where
  level := 5
  source := 796715
  destination := 6827
  witness := ⟨#[0, 6, 1, 5, 2, 3, 4], #[0, 2, 4, 5, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1469 in the degree row witness data. -/
noncomputable def m1469 : CheckedMaskMove where
  level := 5
  source := 796731
  destination := 6831
  witness := ⟨#[0, 6, 1, 5, 2, 3, 4], #[0, 2, 4, 5, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1470 in the degree row witness data. -/
noncomputable def m1470 : CheckedMaskMove where
  level := 5
  source := 797227
  destination := 42222
  witness := ⟨#[0, 6, 2, 5, 3, 1, 4], #[0, 5, 2, 4, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1471 in the degree row witness data. -/
noncomputable def m1471 : CheckedMaskMove where
  level := 5
  source := 862251
  destination := 39541
  witness := ⟨#[0, 6, 3, 4, 1, 2, 5], #[0, 4, 5, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1472 in the degree row witness data. -/
noncomputable def m1472 : CheckedMaskMove where
  level := 5
  source := 862267
  destination := 39543
  witness := ⟨#[0, 6, 3, 4, 1, 2, 5], #[0, 4, 5, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1473 in the degree row witness data. -/
noncomputable def m1473 : CheckedMaskMove where
  level := 5
  source := 862763
  destination := 42486
  witness := ⟨#[0, 6, 3, 4, 2, 1, 5], #[0, 5, 4, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1474 in the degree row witness data. -/
noncomputable def m1474 : CheckedMaskMove where
  level := 5
  source := 927787
  destination := 43815
  witness := ⟨#[0, 6, 1, 4, 2, 5, 3], #[0, 2, 4, 6, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1475 in the degree row witness data. -/
noncomputable def m1475 : CheckedMaskMove where
  level := 5
  source := 927787
  destination := 43815
  witness := ⟨#[0, 6, 1, 5, 3, 4, 2], #[0, 2, 6, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1476 in the degree row witness data. -/
noncomputable def m1476 : CheckedMaskMove where
  level := 5
  source := 927803
  destination := 43823
  witness := ⟨#[0, 6, 1, 5, 3, 4, 2], #[0, 2, 6, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1477 in the degree row witness data. -/
noncomputable def m1477 : CheckedMaskMove where
  level := 5
  source := 927803
  destination := 43823
  witness := ⟨#[0, 6, 2, 5, 4, 3, 1], #[0, 6, 2, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1478 in the degree row witness data. -/
noncomputable def m1478 : CheckedMaskMove where
  level := 5
  source := 928299
  destination := 44858
  witness := ⟨#[0, 6, 4, 3, 5, 1, 2], #[0, 5, 6, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1479 in the degree row witness data. -/
noncomputable def m1479 : CheckedMaskMove where
  level := 5
  source := 993323
  destination := 43900
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1480 in the degree row witness data. -/
noncomputable def m1480 : CheckedMaskMove where
  level := 5
  source := 993339
  destination := 43901
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1481 in the degree row witness data. -/
noncomputable def m1481 : CheckedMaskMove where
  level := 5
  source := 993835
  destination := 44924
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1482 in the degree row witness data. -/
noncomputable def m1482 : CheckedMaskMove where
  level := 4
  source := 1055
  destination := 63
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1483 in the degree row witness data. -/
noncomputable def m1483 : CheckedMaskMove where
  level := 4
  source := 2587
  destination := 123
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1484 in the degree row witness data. -/
noncomputable def m1484 : CheckedMaskMove where
  level := 4
  source := 2591
  destination := 127
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1485 in the degree row witness data. -/
noncomputable def m1485 : CheckedMaskMove where
  level := 4
  source := 2591
  destination := 127
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1486 in the degree row witness data. -/
noncomputable def m1486 : CheckedMaskMove where
  level := 4
  source := 2831
  destination := 701
  witness := ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1487 in the degree row witness data. -/
noncomputable def m1487 : CheckedMaskMove where
  level := 4
  source := 10763
  destination := 633
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1488 in the degree row witness data. -/
noncomputable def m1488 : CheckedMaskMove where
  level := 4
  source := 10779
  destination := 635
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1489 in the degree row witness data. -/
noncomputable def m1489 : CheckedMaskMove where
  level := 4
  source := 10779
  destination := 635
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1490 in the degree row witness data. -/
noncomputable def m1490 : CheckedMaskMove where
  level := 4
  source := 10783
  destination := 639
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1491 in the degree row witness data. -/
noncomputable def m1491 : CheckedMaskMove where
  level := 4
  source := 10783
  destination := 639
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1492 in the degree row witness data. -/
noncomputable def m1492 : CheckedMaskMove where
  level := 4
  source := 10783
  destination := 639
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1493 in the degree row witness data. -/
noncomputable def m1493 : CheckedMaskMove where
  level := 4
  source := 11023
  destination := 766
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1494 in the degree row witness data. -/
noncomputable def m1494 : CheckedMaskMove where
  level := 4
  source := 18975
  destination := 703
  witness := ⟨#[0, 5, 1, 4, 3, 2], #[0, 2, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1495 in the degree row witness data. -/
noncomputable def m1495 : CheckedMaskMove where
  level := 4
  source := 18975
  destination := 703
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1496 in the degree row witness data. -/
noncomputable def m1496 : CheckedMaskMove where
  level := 4
  source := 19211
  destination := 954
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1497 in the degree row witness data. -/
noncomputable def m1497 : CheckedMaskMove where
  level := 4
  source := 19215
  destination := 958
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1498 in the degree row witness data. -/
noncomputable def m1498 : CheckedMaskMove where
  level := 4
  source := 27167
  destination := 767
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1499 in the degree row witness data. -/
noncomputable def m1499 : CheckedMaskMove where
  level := 4
  source := 27403
  destination := 958
  witness := ⟨#[1, 5, 2, 3, 4, 0], #[5, 0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1500 in the degree row witness data. -/
noncomputable def m1500 : CheckedMaskMove where
  level := 4
  source := 27407
  destination := 1022
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1501 in the degree row witness data. -/
noncomputable def m1501 : CheckedMaskMove where
  level := 5
  source := 10283
  destination := 249
  witness := ⟨#[0, 5, 1, 3, 4, 2, 6], #[0, 2, 5, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1502 in the degree row witness data. -/
noncomputable def m1502 : CheckedMaskMove where
  level := 5
  source := 10283
  destination := 249
  witness := ⟨#[0, 6, 1, 2, 5, 3, 4], #[0, 2, 3, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1503 in the degree row witness data. -/
noncomputable def m1503 : CheckedMaskMove where
  level := 5
  source := 10299
  destination := 251
  witness := ⟨#[0, 5, 1, 3, 4, 2, 6], #[0, 2, 5, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1504 in the degree row witness data. -/
noncomputable def m1504 : CheckedMaskMove where
  level := 5
  source := 10299
  destination := 251
  witness := ⟨#[0, 6, 1, 3, 5, 2, 4], #[0, 2, 5, 3, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1505 in the degree row witness data. -/
noncomputable def m1505 : CheckedMaskMove where
  level := 5
  source := 10303
  destination := 255
  witness := ⟨#[0, 4, 1, 2, 5, 3, 6], #[0, 2, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1506 in the degree row witness data. -/
noncomputable def m1506 : CheckedMaskMove where
  level := 5
  source := 10303
  destination := 255
  witness := ⟨#[0, 4, 1, 2, 6, 3, 5], #[0, 2, 3, 5, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1507 in the degree row witness data. -/
noncomputable def m1507 : CheckedMaskMove where
  level := 5
  source := 10303
  destination := 255
  witness := ⟨#[0, 4, 1, 3, 5, 2, 6], #[0, 2, 5, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1508 in the degree row witness data. -/
noncomputable def m1508 : CheckedMaskMove where
  level := 5
  source := 10303
  destination := 255
  witness := ⟨#[0, 5, 1, 2, 6, 3, 4], #[0, 2, 3, 5, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1509 in the degree row witness data. -/
noncomputable def m1509 : CheckedMaskMove where
  level := 5
  source := 10799
  destination := 2429
  witness := ⟨#[0, 3, 1, 4, 5, 2, 6], #[0, 2, 5, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1510 in the degree row witness data. -/
noncomputable def m1510 : CheckedMaskMove where
  level := 5
  source := 10799
  destination := 2429
  witness := ⟨#[0, 3, 1, 4, 6, 2, 5], #[0, 2, 5, 1, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1511 in the degree row witness data. -/
noncomputable def m1511 : CheckedMaskMove where
  level := 5
  source := 75819
  destination := 2297
  witness := ⟨#[0, 5, 1, 3, 4, 2, 6], #[0, 2, 5, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1512 in the degree row witness data. -/
noncomputable def m1512 : CheckedMaskMove where
  level := 5
  source := 75819
  destination := 2297
  witness := ⟨#[0, 6, 1, 2, 5, 3, 4], #[0, 2, 3, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1513 in the degree row witness data. -/
noncomputable def m1513 : CheckedMaskMove where
  level := 5
  source := 75835
  destination := 2299
  witness := ⟨#[0, 5, 1, 3, 4, 2, 6], #[0, 2, 5, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1514 in the degree row witness data. -/
noncomputable def m1514 : CheckedMaskMove where
  level := 5
  source := 75835
  destination := 2299
  witness := ⟨#[0, 5, 2, 3, 4, 1, 6], #[0, 5, 2, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1515 in the degree row witness data. -/
noncomputable def m1515 : CheckedMaskMove where
  level := 5
  source := 75835
  destination := 2299
  witness := ⟨#[0, 6, 1, 3, 5, 2, 4], #[0, 2, 5, 3, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1516 in the degree row witness data. -/
noncomputable def m1516 : CheckedMaskMove where
  level := 5
  source := 75839
  destination := 2303
  witness := ⟨#[0, 4, 1, 2, 5, 3, 6], #[0, 2, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1517 in the degree row witness data. -/
noncomputable def m1517 : CheckedMaskMove where
  level := 5
  source := 75839
  destination := 2303
  witness := ⟨#[0, 4, 1, 2, 6, 3, 5], #[0, 2, 3, 5, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1518 in the degree row witness data. -/
noncomputable def m1518 : CheckedMaskMove where
  level := 5
  source := 75839
  destination := 2303
  witness := ⟨#[0, 4, 1, 3, 5, 2, 6], #[0, 2, 5, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1519 in the degree row witness data. -/
noncomputable def m1519 : CheckedMaskMove where
  level := 5
  source := 75839
  destination := 2303
  witness := ⟨#[0, 4, 2, 3, 5, 1, 6], #[0, 5, 2, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1520 in the degree row witness data. -/
noncomputable def m1520 : CheckedMaskMove where
  level := 5
  source := 75839
  destination := 2303
  witness := ⟨#[0, 5, 1, 2, 6, 3, 4], #[0, 2, 3, 5, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1521 in the degree row witness data. -/
noncomputable def m1521 : CheckedMaskMove where
  level := 5
  source := 76335
  destination := 2558
  witness := ⟨#[0, 4, 2, 3, 5, 1, 6], #[0, 5, 2, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1522 in the degree row witness data. -/
noncomputable def m1522 : CheckedMaskMove where
  level := 5
  source := 76335
  destination := 2558
  witness := ⟨#[0, 4, 2, 3, 6, 1, 5], #[0, 5, 2, 3, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1523 in the degree row witness data. -/
noncomputable def m1523 : CheckedMaskMove where
  level := 5
  source := 141355
  destination := 2421
  witness := ⟨#[0, 6, 1, 2, 5, 4, 3], #[0, 2, 3, 6, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1524 in the degree row witness data. -/
noncomputable def m1524 : CheckedMaskMove where
  level := 5
  source := 141371
  destination := 2429
  witness := ⟨#[0, 6, 1, 2, 5, 4, 3], #[0, 2, 3, 6, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1525 in the degree row witness data. -/
noncomputable def m1525 : CheckedMaskMove where
  level := 5
  source := 141375
  destination := 2431
  witness := ⟨#[0, 5, 1, 2, 6, 4, 3], #[0, 2, 3, 6, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1526 in the degree row witness data. -/
noncomputable def m1526 : CheckedMaskMove where
  level := 5
  source := 141375
  destination := 2431
  witness := ⟨#[0, 5, 2, 1, 6, 3, 4], #[0, 3, 2, 5, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1527 in the degree row witness data. -/
noncomputable def m1527 : CheckedMaskMove where
  level := 5
  source := 141871
  destination := 6845
  witness := ⟨#[0, 4, 3, 1, 6, 2, 5], #[0, 3, 5, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1528 in the degree row witness data. -/
noncomputable def m1528 : CheckedMaskMove where
  level := 5
  source := 206891
  destination := 2554
  witness := ⟨#[0, 6, 2, 1, 5, 3, 4], #[0, 3, 2, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1529 in the degree row witness data. -/
noncomputable def m1529 : CheckedMaskMove where
  level := 5
  source := 206907
  destination := 2558
  witness := ⟨#[0, 6, 2, 1, 5, 3, 4], #[0, 3, 2, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1530 in the degree row witness data. -/
noncomputable def m1530 : CheckedMaskMove where
  level := 5
  source := 206907
  destination := 2558
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1531 in the degree row witness data. -/
noncomputable def m1531 : CheckedMaskMove where
  level := 5
  source := 206911
  destination := 2559
  witness := ⟨#[0, 5, 2, 1, 6, 3, 4], #[0, 3, 2, 5, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1532 in the degree row witness data. -/
noncomputable def m1532 : CheckedMaskMove where
  level := 5
  source := 206911
  destination := 2559
  witness := ⟨#[0, 5, 3, 1, 6, 2, 4], #[0, 3, 5, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1533 in the degree row witness data. -/
noncomputable def m1533 : CheckedMaskMove where
  level := 5
  source := 207407
  destination := 6909
  witness := ⟨#[0, 4, 3, 1, 6, 2, 5], #[0, 3, 5, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1534 in the degree row witness data. -/
noncomputable def m1534 : CheckedMaskMove where
  level := 5
  source := 272447
  destination := 2431
  witness := ⟨#[0, 5, 1, 4, 3, 2, 6], #[0, 2, 5, 4, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1535 in the degree row witness data. -/
noncomputable def m1535 : CheckedMaskMove where
  level := 5
  source := 272447
  destination := 2431
  witness := ⟨#[0, 5, 2, 3, 4, 1, 6], #[0, 5, 2, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1536 in the degree row witness data. -/
noncomputable def m1536 : CheckedMaskMove where
  level := 5
  source := 272447
  destination := 2431
  witness := ⟨#[0, 6, 1, 4, 3, 2, 5], #[0, 2, 5, 4, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1537 in the degree row witness data. -/
noncomputable def m1537 : CheckedMaskMove where
  level := 5
  source := 272939
  destination := 2938
  witness := ⟨#[0, 5, 2, 3, 4, 1, 6], #[0, 5, 2, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1538 in the degree row witness data. -/
noncomputable def m1538 : CheckedMaskMove where
  level := 5
  source := 272943
  destination := 2942
  witness := ⟨#[0, 4, 2, 3, 5, 1, 6], #[0, 5, 2, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1539 in the degree row witness data. -/
noncomputable def m1539 : CheckedMaskMove where
  level := 5
  source := 337983
  destination := 2559
  witness := ⟨#[0, 5, 2, 3, 4, 1, 6], #[0, 5, 2, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1540 in the degree row witness data. -/
noncomputable def m1540 : CheckedMaskMove where
  level := 5
  source := 337983
  destination := 2559
  witness := ⟨#[0, 6, 2, 3, 4, 1, 5], #[0, 5, 2, 3, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1541 in the degree row witness data. -/
noncomputable def m1541 : CheckedMaskMove where
  level := 5
  source := 338475
  destination := 3066
  witness := ⟨#[0, 5, 2, 3, 4, 1, 6], #[0, 5, 2, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1542 in the degree row witness data. -/
noncomputable def m1542 : CheckedMaskMove where
  level := 5
  source := 338479
  destination := 3070
  witness := ⟨#[0, 4, 2, 3, 5, 1, 6], #[0, 5, 2, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1543 in the degree row witness data. -/
noncomputable def m1543 : CheckedMaskMove where
  level := 5
  source := 403499
  destination := 6844
  witness := ⟨#[0, 6, 3, 1, 4, 2, 5], #[0, 3, 5, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1544 in the degree row witness data. -/
noncomputable def m1544 : CheckedMaskMove where
  level := 5
  source := 403519
  destination := 6847
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1545 in the degree row witness data. -/
noncomputable def m1545 : CheckedMaskMove where
  level := 5
  source := 404011
  destination := 7868
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1546 in the degree row witness data. -/
noncomputable def m1546 : CheckedMaskMove where
  level := 5
  source := 404015
  destination := 7870
  witness := ⟨#[0, 5, 3, 2, 6, 1, 4], #[0, 5, 3, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1547 in the degree row witness data. -/
noncomputable def m1547 : CheckedMaskMove where
  level := 5
  source := 469035
  destination := 6908
  witness := ⟨#[0, 6, 3, 1, 4, 2, 5], #[0, 3, 5, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1548 in the degree row witness data. -/
noncomputable def m1548 : CheckedMaskMove where
  level := 5
  source := 469055
  destination := 6911
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1549 in the degree row witness data. -/
noncomputable def m1549 : CheckedMaskMove where
  level := 5
  source := 469547
  destination := 7932
  witness := ⟨#[0, 6, 3, 2, 5, 1, 4], #[0, 5, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1550 in the degree row witness data. -/
noncomputable def m1550 : CheckedMaskMove where
  level := 5
  source := 469551
  destination := 7934
  witness := ⟨#[0, 5, 3, 2, 6, 1, 4], #[0, 5, 3, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1551 in the degree row witness data. -/
noncomputable def m1551 : CheckedMaskMove where
  level := 5
  source := 534591
  destination := 2879
  witness := ⟨#[0, 6, 1, 4, 2, 5, 3], #[0, 2, 4, 6, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1552 in the degree row witness data. -/
noncomputable def m1552 : CheckedMaskMove where
  level := 5
  source := 534591
  destination := 2879
  witness := ⟨#[0, 6, 1, 4, 3, 5, 2], #[0, 2, 6, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1553 in the degree row witness data. -/
noncomputable def m1553 : CheckedMaskMove where
  level := 5
  source := 534591
  destination := 2879
  witness := ⟨#[0, 6, 1, 5, 2, 4, 3], #[0, 2, 4, 6, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1554 in the degree row witness data. -/
noncomputable def m1554 : CheckedMaskMove where
  level := 5
  source := 535087
  destination := 42109
  witness := ⟨#[0, 5, 1, 6, 3, 2, 4], #[0, 2, 5, 4, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1555 in the degree row witness data. -/
noncomputable def m1555 : CheckedMaskMove where
  level := 5
  source := 535087
  destination := 42109
  witness := ⟨#[0, 5, 1, 6, 4, 2, 3], #[0, 2, 5, 6, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1556 in the degree row witness data. -/
noncomputable def m1556 : CheckedMaskMove where
  level := 5
  source := 600127
  destination := 39487
  witness := ⟨#[0, 6, 2, 3, 1, 4, 5], #[0, 4, 2, 3, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1557 in the degree row witness data. -/
noncomputable def m1557 : CheckedMaskMove where
  level := 5
  source := 600127
  destination := 39487
  witness := ⟨#[0, 6, 2, 3, 5, 4, 1], #[0, 6, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1558 in the degree row witness data. -/
noncomputable def m1558 : CheckedMaskMove where
  level := 5
  source := 600127
  destination := 39487
  witness := ⟨#[0, 6, 2, 4, 1, 3, 5], #[0, 4, 2, 5, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1559 in the degree row witness data. -/
noncomputable def m1559 : CheckedMaskMove where
  level := 5
  source := 600127
  destination := 39487
  witness := ⟨#[0, 6, 3, 4, 1, 2, 5], #[0, 4, 5, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1560 in the degree row witness data. -/
noncomputable def m1560 : CheckedMaskMove where
  level := 5
  source := 600623
  destination := 42430
  witness := ⟨#[0, 6, 3, 4, 2, 1, 5], #[0, 5, 4, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1561 in the degree row witness data. -/
noncomputable def m1561 : CheckedMaskMove where
  level := 5
  source := 600623
  destination := 42430
  witness := ⟨#[0, 6, 3, 4, 5, 1, 2], #[0, 5, 6, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1562 in the degree row witness data. -/
noncomputable def m1562 : CheckedMaskMove where
  level := 5
  source := 665663
  destination := 6847
  witness := ⟨#[0, 6, 1, 3, 4, 5, 2], #[0, 2, 6, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1563 in the degree row witness data. -/
noncomputable def m1563 : CheckedMaskMove where
  level := 5
  source := 665663
  destination := 6847
  witness := ⟨#[0, 6, 2, 3, 5, 4, 1], #[0, 6, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1564 in the degree row witness data. -/
noncomputable def m1564 : CheckedMaskMove where
  level := 5
  source := 666159
  destination := 44349
  witness := ⟨#[0, 5, 3, 4, 6, 2, 1], #[0, 6, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1565 in the degree row witness data. -/
noncomputable def m1565 : CheckedMaskMove where
  level := 5
  source := 731199
  destination := 39551
  witness := ⟨#[0, 6, 3, 2, 5, 4, 1], #[0, 6, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1566 in the degree row witness data. -/
noncomputable def m1566 : CheckedMaskMove where
  level := 5
  source := 731199
  destination := 39551
  witness := ⟨#[0, 6, 4, 2, 5, 3, 1], #[0, 6, 3, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1567 in the degree row witness data. -/
noncomputable def m1567 : CheckedMaskMove where
  level := 5
  source := 731695
  destination := 44478
  witness := ⟨#[0, 6, 4, 3, 5, 1, 2], #[0, 5, 6, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1568 in the degree row witness data. -/
noncomputable def m1568 : CheckedMaskMove where
  level := 5
  source := 796735
  destination := 6847
  witness := ⟨#[0, 6, 1, 5, 2, 3, 4], #[0, 2, 4, 5, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1569 in the degree row witness data. -/
noncomputable def m1569 : CheckedMaskMove where
  level := 5
  source := 797231
  destination := 42238
  witness := ⟨#[0, 6, 2, 5, 3, 1, 4], #[0, 5, 2, 4, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1570 in the degree row witness data. -/
noncomputable def m1570 : CheckedMaskMove where
  level := 5
  source := 862271
  destination := 39551
  witness := ⟨#[0, 6, 3, 4, 1, 2, 5], #[0, 4, 5, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1571 in the degree row witness data. -/
noncomputable def m1571 : CheckedMaskMove where
  level := 5
  source := 862767
  destination := 42494
  witness := ⟨#[0, 6, 3, 4, 2, 1, 5], #[0, 5, 4, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1572 in the degree row witness data. -/
noncomputable def m1572 : CheckedMaskMove where
  level := 5
  source := 927807
  destination := 43839
  witness := ⟨#[0, 6, 1, 4, 2, 5, 3], #[0, 2, 4, 6, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1573 in the degree row witness data. -/
noncomputable def m1573 : CheckedMaskMove where
  level := 5
  source := 927807
  destination := 43839
  witness := ⟨#[0, 6, 1, 5, 3, 4, 2], #[0, 2, 6, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1574 in the degree row witness data. -/
noncomputable def m1574 : CheckedMaskMove where
  level := 5
  source := 927807
  destination := 43839
  witness := ⟨#[0, 6, 2, 5, 4, 3, 1], #[0, 6, 2, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1575 in the degree row witness data. -/
noncomputable def m1575 : CheckedMaskMove where
  level := 5
  source := 927807
  destination := 43839
  witness := ⟨#[0, 6, 3, 2, 1, 4, 5], #[0, 4, 3, 2, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1576 in the degree row witness data. -/
noncomputable def m1576 : CheckedMaskMove where
  level := 5
  source := 927807
  destination := 43839
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1577 in the degree row witness data. -/
noncomputable def m1577 : CheckedMaskMove where
  level := 5
  source := 928303
  destination := 44862
  witness := ⟨#[0, 6, 4, 3, 5, 1, 2], #[0, 5, 6, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1578 in the degree row witness data. -/
noncomputable def m1578 : CheckedMaskMove where
  level := 5
  source := 928303
  destination := 44862
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1579 in the degree row witness data. -/
noncomputable def m1579 : CheckedMaskMove where
  level := 5
  source := 993323
  destination := 43900
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1580 in the degree row witness data. -/
noncomputable def m1580 : CheckedMaskMove where
  level := 5
  source := 993343
  destination := 43903
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1581 in the degree row witness data. -/
noncomputable def m1581 : CheckedMaskMove where
  level := 5
  source := 993839
  destination := 44926
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1582 in the degree row witness data. -/
noncomputable def m1582 : CheckedMaskMove where
  level := 4
  source := 2591
  destination := 127
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1583 in the degree row witness data. -/
noncomputable def m1583 : CheckedMaskMove where
  level := 4
  source := 2891
  destination := 954
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1584 in the degree row witness data. -/
noncomputable def m1584 : CheckedMaskMove where
  level := 4
  source := 10783
  destination := 639
  witness := ⟨#[0, 4, 2, 1, 5, 3], #[0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1585 in the degree row witness data. -/
noncomputable def m1585 : CheckedMaskMove where
  level := 4
  source := 10783
  destination := 639
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1586 in the degree row witness data. -/
noncomputable def m1586 : CheckedMaskMove where
  level := 4
  source := 11023
  destination := 766
  witness := ⟨#[0, 4, 3, 2, 5, 1], #[0, 5, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1587 in the degree row witness data. -/
noncomputable def m1587 : CheckedMaskMove where
  level := 4
  source := 11083
  destination := 1788
  witness := ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1588 in the degree row witness data. -/
noncomputable def m1588 : CheckedMaskMove where
  level := 4
  source := 19215
  destination := 958
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1589 in the degree row witness data. -/
noncomputable def m1589 : CheckedMaskMove where
  level := 4
  source := 19275
  destination := 2012
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1590 in the degree row witness data. -/
noncomputable def m1590 : CheckedMaskMove where
  level := 4
  source := 27167
  destination := 767
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1591 in the degree row witness data. -/
noncomputable def m1591 : CheckedMaskMove where
  level := 4
  source := 27407
  destination := 1022
  witness := ⟨#[0, 4, 3, 2, 5, 1], #[0, 5, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1592 in the degree row witness data. -/
noncomputable def m1592 : CheckedMaskMove where
  level := 4
  source := 27407
  destination := 1022
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1593 in the degree row witness data. -/
noncomputable def m1593 : CheckedMaskMove where
  level := 4
  source := 27467
  destination := 2014
  witness := ⟨#[1, 3, 4, 2, 5, 0], #[5, 0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1594 in the degree row witness data. -/
noncomputable def m1594 : CheckedMaskMove where
  level := 5
  source := 10303
  destination := 255
  witness := ⟨#[0, 5, 1, 3, 4, 2, 6], #[0, 2, 5, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1595 in the degree row witness data. -/
noncomputable def m1595 : CheckedMaskMove where
  level := 5
  source := 10303
  destination := 255
  witness := ⟨#[0, 6, 1, 2, 5, 3, 4], #[0, 2, 3, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1596 in the degree row witness data. -/
noncomputable def m1596 : CheckedMaskMove where
  level := 5
  source := 10923
  destination := 6579
  witness := ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1597 in the degree row witness data. -/
noncomputable def m1597 : CheckedMaskMove where
  level := 5
  source := 10923
  destination := 6579
  witness := ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1598 in the degree row witness data. -/
noncomputable def m1598 : CheckedMaskMove where
  level := 5
  source := 75839
  destination := 2303
  witness := ⟨#[0, 4, 2, 1, 5, 3, 6], #[0, 3, 2, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1599 in the degree row witness data. -/
noncomputable def m1599 : CheckedMaskMove where
  level := 5
  source := 75839
  destination := 2303
  witness := ⟨#[0, 4, 3, 2, 5, 1, 6], #[0, 5, 3, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end
