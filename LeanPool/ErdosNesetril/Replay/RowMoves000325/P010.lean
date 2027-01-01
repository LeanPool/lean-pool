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

/- ENReplay.RowMoves000325.P010 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 4000 in the degree row witness data. -/
noncomputable def m4000 : CheckedMaskMove where
  level := 5
  source := 1212943
  destination := 6841
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4001 in the degree row witness data. -/
noncomputable def m4001 : CheckedMaskMove where
  level := 5
  source := 1212959
  destination := 6843
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4002 in the degree row witness data. -/
noncomputable def m4002 : CheckedMaskMove where
  level := 5
  source := 1212959
  destination := 6843
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4003 in the degree row witness data. -/
noncomputable def m4003 : CheckedMaskMove where
  level := 5
  source := 1212975
  destination := 6845
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4004 in the degree row witness data. -/
noncomputable def m4004 : CheckedMaskMove where
  level := 5
  source := 1213059
  destination := 6828
  witness := ⟨#[1, 3, 5, 0, 6, 2, 4], #[3, 0, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4005 in the degree row witness data. -/
noncomputable def m4005 : CheckedMaskMove where
  level := 5
  source := 1213075
  destination := 6892
  witness := ⟨#[1, 3, 5, 0, 6, 2, 4], #[3, 0, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4006 in the degree row witness data. -/
noncomputable def m4006 : CheckedMaskMove where
  level := 5
  source := 1213091
  destination := 7084
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4007 in the degree row witness data. -/
noncomputable def m4007 : CheckedMaskMove where
  level := 5
  source := 1278479
  destination := 6905
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4008 in the degree row witness data. -/
noncomputable def m4008 : CheckedMaskMove where
  level := 5
  source := 1278495
  destination := 6907
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4009 in the degree row witness data. -/
noncomputable def m4009 : CheckedMaskMove where
  level := 5
  source := 1278495
  destination := 6907
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4010 in the degree row witness data. -/
noncomputable def m4010 : CheckedMaskMove where
  level := 5
  source := 1278511
  destination := 6909
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4011 in the degree row witness data. -/
noncomputable def m4011 : CheckedMaskMove where
  level := 5
  source := 1278595
  destination := 6830
  witness := ⟨#[1, 3, 5, 0, 6, 2, 4], #[3, 0, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4012 in the degree row witness data. -/
noncomputable def m4012 : CheckedMaskMove where
  level := 5
  source := 1278611
  destination := 6894
  witness := ⟨#[1, 3, 5, 0, 6, 2, 4], #[3, 0, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4013 in the degree row witness data. -/
noncomputable def m4013 : CheckedMaskMove where
  level := 5
  source := 1278627
  destination := 7086
  witness := ⟨#[1, 3, 5, 0, 6, 2, 4], #[3, 0, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4014 in the degree row witness data. -/
noncomputable def m4014 : CheckedMaskMove where
  level := 5
  source := 1343551
  destination := 2431
  witness := ⟨#[0, 5, 6, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4015 in the degree row witness data. -/
noncomputable def m4015 : CheckedMaskMove where
  level := 5
  source := 1344015
  destination := 2926
  witness := ⟨#[0, 4, 6, 3, 2, 1, 5], #[0, 5, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4016 in the degree row witness data. -/
noncomputable def m4016 : CheckedMaskMove where
  level := 5
  source := 1344031
  destination := 2927
  witness := ⟨#[0, 4, 6, 3, 2, 1, 5], #[0, 5, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4017 in the degree row witness data. -/
noncomputable def m4017 : CheckedMaskMove where
  level := 5
  source := 1344047
  destination := 2942
  witness := ⟨#[0, 4, 6, 3, 2, 1, 5], #[0, 5, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4018 in the degree row witness data. -/
noncomputable def m4018 : CheckedMaskMove where
  level := 5
  source := 1344047
  destination := 2942
  witness := ⟨#[0, 5, 6, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4019 in the degree row witness data. -/
noncomputable def m4019 : CheckedMaskMove where
  level := 5
  source := 1344131
  destination := 6828
  witness := ⟨#[1, 3, 5, 2, 4, 0, 6], #[5, 0, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4020 in the degree row witness data. -/
noncomputable def m4020 : CheckedMaskMove where
  level := 5
  source := 1344147
  destination := 6829
  witness := ⟨#[1, 3, 5, 2, 4, 0, 6], #[5, 0, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4021 in the degree row witness data. -/
noncomputable def m4021 : CheckedMaskMove where
  level := 5
  source := 1344163
  destination := 7092
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4022 in the degree row witness data. -/
noncomputable def m4022 : CheckedMaskMove where
  level := 5
  source := 1409551
  destination := 3054
  witness := ⟨#[0, 4, 6, 2, 3, 1, 5], #[0, 5, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4023 in the degree row witness data. -/
noncomputable def m4023 : CheckedMaskMove where
  level := 5
  source := 1409551
  destination := 3054
  witness := ⟨#[1, 4, 5, 2, 3, 0, 6], #[5, 0, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4024 in the degree row witness data. -/
noncomputable def m4024 : CheckedMaskMove where
  level := 5
  source := 1409567
  destination := 3055
  witness := ⟨#[0, 4, 6, 2, 3, 1, 5], #[0, 5, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4025 in the degree row witness data. -/
noncomputable def m4025 : CheckedMaskMove where
  level := 5
  source := 1409567
  destination := 3055
  witness := ⟨#[1, 4, 5, 2, 3, 0, 6], #[5, 0, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4026 in the degree row witness data. -/
noncomputable def m4026 : CheckedMaskMove where
  level := 5
  source := 1409583
  destination := 3070
  witness := ⟨#[0, 4, 6, 2, 3, 1, 5], #[0, 5, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4027 in the degree row witness data. -/
noncomputable def m4027 : CheckedMaskMove where
  level := 5
  source := 1409583
  destination := 3070
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4028 in the degree row witness data. -/
noncomputable def m4028 : CheckedMaskMove where
  level := 5
  source := 1409667
  destination := 6830
  witness := ⟨#[1, 3, 5, 2, 4, 0, 6], #[5, 0, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4029 in the degree row witness data. -/
noncomputable def m4029 : CheckedMaskMove where
  level := 5
  source := 1409683
  destination := 6831
  witness := ⟨#[1, 3, 5, 2, 4, 0, 6], #[5, 0, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4030 in the degree row witness data. -/
noncomputable def m4030 : CheckedMaskMove where
  level := 5
  source := 1409699
  destination := 7156
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4031 in the degree row witness data. -/
noncomputable def m4031 : CheckedMaskMove where
  level := 5
  source := 1474623
  destination := 6591
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4032 in the degree row witness data. -/
noncomputable def m4032 : CheckedMaskMove where
  level := 5
  source := 1475087
  destination := 7094
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4033 in the degree row witness data. -/
noncomputable def m4033 : CheckedMaskMove where
  level := 5
  source := 1475103
  destination := 7095
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4034 in the degree row witness data. -/
noncomputable def m4034 : CheckedMaskMove where
  level := 5
  source := 1475119
  destination := 7102
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4035 in the degree row witness data. -/
noncomputable def m4035 : CheckedMaskMove where
  level := 5
  source := 1475119
  destination := 7102
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4036 in the degree row witness data. -/
noncomputable def m4036 : CheckedMaskMove where
  level := 5
  source := 1475203
  destination := 7860
  witness := ⟨#[2, 3, 4, 0, 5, 1, 6], #[3, 5, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4037 in the degree row witness data. -/
noncomputable def m4037 : CheckedMaskMove where
  level := 5
  source := 1475203
  destination := 7860
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4038 in the degree row witness data. -/
noncomputable def m4038 : CheckedMaskMove where
  level := 5
  source := 1475203
  destination := 7860
  witness := ⟨#[2, 3, 4, 1, 6, 0, 5], #[5, 3, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4039 in the degree row witness data. -/
noncomputable def m4039 : CheckedMaskMove where
  level := 5
  source := 1475219
  destination := 7862
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4040 in the degree row witness data. -/
noncomputable def m4040 : CheckedMaskMove where
  level := 5
  source := 1475219
  destination := 7862
  witness := ⟨#[2, 3, 4, 1, 6, 0, 5], #[5, 3, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4041 in the degree row witness data. -/
noncomputable def m4041 : CheckedMaskMove where
  level := 5
  source := 1475235
  destination := 15276
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4042 in the degree row witness data. -/
noncomputable def m4042 : CheckedMaskMove where
  level := 5
  source := 1475235
  destination := 15276
  witness := ⟨#[0, 3, 6, 2, 5, 1, 4], #[0, 5, 3, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4043 in the degree row witness data. -/
noncomputable def m4043 : CheckedMaskMove where
  level := 5
  source := 1540159
  destination := 6655
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4044 in the degree row witness data. -/
noncomputable def m4044 : CheckedMaskMove where
  level := 5
  source := 1540623
  destination := 7158
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4045 in the degree row witness data. -/
noncomputable def m4045 : CheckedMaskMove where
  level := 5
  source := 1540639
  destination := 7159
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4046 in the degree row witness data. -/
noncomputable def m4046 : CheckedMaskMove where
  level := 5
  source := 1540655
  destination := 7166
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4047 in the degree row witness data. -/
noncomputable def m4047 : CheckedMaskMove where
  level := 5
  source := 1540655
  destination := 7166
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4048 in the degree row witness data. -/
noncomputable def m4048 : CheckedMaskMove where
  level := 5
  source := 1540739
  destination := 7861
  witness := ⟨#[2, 3, 4, 0, 5, 1, 6], #[3, 5, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4049 in the degree row witness data. -/
noncomputable def m4049 : CheckedMaskMove where
  level := 5
  source := 1540739
  destination := 7861
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4050 in the degree row witness data. -/
noncomputable def m4050 : CheckedMaskMove where
  level := 5
  source := 1540739
  destination := 7861
  witness := ⟨#[2, 3, 4, 1, 6, 0, 5], #[5, 3, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4051 in the degree row witness data. -/
noncomputable def m4051 : CheckedMaskMove where
  level := 5
  source := 1540755
  destination := 7863
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4052 in the degree row witness data. -/
noncomputable def m4052 : CheckedMaskMove where
  level := 5
  source := 1540755
  destination := 7863
  witness := ⟨#[2, 3, 4, 1, 6, 0, 5], #[5, 3, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4053 in the degree row witness data. -/
noncomputable def m4053 : CheckedMaskMove where
  level := 5
  source := 1540771
  destination := 15340
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4054 in the degree row witness data. -/
noncomputable def m4054 : CheckedMaskMove where
  level := 5
  source := 1540771
  destination := 15340
  witness := ⟨#[0, 3, 6, 2, 5, 1, 4], #[0, 5, 3, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4055 in the degree row witness data. -/
noncomputable def m4055 : CheckedMaskMove where
  level := 5
  source := 1605695
  destination := 2431
  witness := ⟨#[0, 5, 6, 3, 2, 4, 1], #[0, 6, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4056 in the degree row witness data. -/
noncomputable def m4056 : CheckedMaskMove where
  level := 5
  source := 1606159
  destination := 6841
  witness := ⟨#[0, 4, 6, 5, 1, 2, 3], #[0, 4, 5, 6, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4057 in the degree row witness data. -/
noncomputable def m4057 : CheckedMaskMove where
  level := 5
  source := 1606175
  destination := 6843
  witness := ⟨#[0, 4, 6, 5, 1, 2, 3], #[0, 4, 5, 6, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4058 in the degree row witness data. -/
noncomputable def m4058 : CheckedMaskMove where
  level := 5
  source := 1606175
  destination := 6843
  witness := ⟨#[0, 5, 6, 4, 2, 1, 3], #[0, 5, 4, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4059 in the degree row witness data. -/
noncomputable def m4059 : CheckedMaskMove where
  level := 5
  source := 1606191
  destination := 6845
  witness := ⟨#[0, 4, 6, 5, 1, 2, 3], #[0, 4, 5, 6, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4060 in the degree row witness data. -/
noncomputable def m4060 : CheckedMaskMove where
  level := 5
  source := 1606275
  destination := 42100
  witness := ⟨#[3, 0, 4, 5, 2, 6, 1], #[1, 6, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4061 in the degree row witness data. -/
noncomputable def m4061 : CheckedMaskMove where
  level := 5
  source := 1606275
  destination := 42100
  witness := ⟨#[3, 0, 4, 6, 1, 5, 2], #[1, 4, 6, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4062 in the degree row witness data. -/
noncomputable def m4062 : CheckedMaskMove where
  level := 5
  source := 1606291
  destination := 43814
  witness := ⟨#[0, 2, 6, 5, 1, 3, 4], #[0, 4, 1, 5, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4063 in the degree row witness data. -/
noncomputable def m4063 : CheckedMaskMove where
  level := 5
  source := 1606307
  destination := 42218
  witness := ⟨#[2, 0, 5, 4, 3, 6, 1], #[1, 6, 0, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4064 in the degree row witness data. -/
noncomputable def m4064 : CheckedMaskMove where
  level := 5
  source := 1671231
  destination := 6591
  witness := ⟨#[0, 5, 6, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4065 in the degree row witness data. -/
noncomputable def m4065 : CheckedMaskMove where
  level := 5
  source := 1671231
  destination := 6591
  witness := ⟨#[0, 5, 6, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4066 in the degree row witness data. -/
noncomputable def m4066 : CheckedMaskMove where
  level := 5
  source := 1671695
  destination := 7094
  witness := ⟨#[0, 5, 6, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4067 in the degree row witness data. -/
noncomputable def m4067 : CheckedMaskMove where
  level := 5
  source := 1671711
  destination := 7095
  witness := ⟨#[0, 5, 6, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4068 in the degree row witness data. -/
noncomputable def m4068 : CheckedMaskMove where
  level := 5
  source := 1671727
  destination := 7102
  witness := ⟨#[0, 5, 6, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4069 in the degree row witness data. -/
noncomputable def m4069 : CheckedMaskMove where
  level := 5
  source := 1671727
  destination := 7102
  witness := ⟨#[0, 5, 6, 4, 2, 1, 3], #[0, 5, 4, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4070 in the degree row witness data. -/
noncomputable def m4070 : CheckedMaskMove where
  level := 5
  source := 1671811
  destination := 43888
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4071 in the degree row witness data. -/
noncomputable def m4071 : CheckedMaskMove where
  level := 5
  source := 1671811
  destination := 43888
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4072 in the degree row witness data. -/
noncomputable def m4072 : CheckedMaskMove where
  level := 5
  source := 1671827
  destination := 43889
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4073 in the degree row witness data. -/
noncomputable def m4073 : CheckedMaskMove where
  level := 5
  source := 1671843
  destination := 43892
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4074 in the degree row witness data. -/
noncomputable def m4074 : CheckedMaskMove where
  level := 5
  source := 1737231
  destination := 39548
  witness := ⟨#[0, 5, 6, 3, 4, 1, 2], #[0, 5, 6, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4075 in the degree row witness data. -/
noncomputable def m4075 : CheckedMaskMove where
  level := 5
  source := 1737247
  destination := 39549
  witness := ⟨#[0, 5, 6, 3, 4, 1, 2], #[0, 5, 6, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4076 in the degree row witness data. -/
noncomputable def m4076 : CheckedMaskMove where
  level := 5
  source := 1737263
  destination := 39550
  witness := ⟨#[0, 5, 6, 3, 4, 1, 2], #[0, 5, 6, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4077 in the degree row witness data. -/
noncomputable def m4077 : CheckedMaskMove where
  level := 5
  source := 1737347
  destination := 42220
  witness := ⟨#[2, 1, 5, 3, 4, 6, 0], #[6, 1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4078 in the degree row witness data. -/
noncomputable def m4078 : CheckedMaskMove where
  level := 5
  source := 1737363
  destination := 43884
  witness := ⟨#[0, 3, 6, 2, 5, 4, 1], #[0, 6, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4079 in the degree row witness data. -/
noncomputable def m4079 : CheckedMaskMove where
  level := 5
  source := 1737363
  destination := 43884
  witness := ⟨#[0, 4, 6, 1, 5, 3, 2], #[0, 3, 6, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4080 in the degree row witness data. -/
noncomputable def m4080 : CheckedMaskMove where
  level := 5
  source := 1737379
  destination := 42222
  witness := ⟨#[2, 1, 5, 3, 4, 6, 0], #[6, 1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4081 in the degree row witness data. -/
noncomputable def m4081 : CheckedMaskMove where
  level := 5
  source := 1802303
  destination := 6655
  witness := ⟨#[0, 5, 6, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4082 in the degree row witness data. -/
noncomputable def m4082 : CheckedMaskMove where
  level := 5
  source := 1802767
  destination := 39674
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4083 in the degree row witness data. -/
noncomputable def m4083 : CheckedMaskMove where
  level := 5
  source := 1802783
  destination := 39675
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4084 in the degree row witness data. -/
noncomputable def m4084 : CheckedMaskMove where
  level := 5
  source := 1802799
  destination := 39678
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4085 in the degree row witness data. -/
noncomputable def m4085 : CheckedMaskMove where
  level := 5
  source := 1802799
  destination := 39678
  witness := ⟨#[0, 5, 6, 3, 4, 1, 2], #[0, 5, 6, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4086 in the degree row witness data. -/
noncomputable def m4086 : CheckedMaskMove where
  level := 5
  source := 1802883
  destination := 44008
  witness := ⟨#[0, 4, 6, 1, 5, 3, 2], #[0, 3, 6, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4087 in the degree row witness data. -/
noncomputable def m4087 : CheckedMaskMove where
  level := 5
  source := 1802899
  destination := 44012
  witness := ⟨#[0, 4, 6, 1, 5, 3, 2], #[0, 3, 6, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4088 in the degree row witness data. -/
noncomputable def m4088 : CheckedMaskMove where
  level := 5
  source := 1802915
  destination := 44010
  witness := ⟨#[0, 4, 6, 1, 5, 3, 2], #[0, 3, 6, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4089 in the degree row witness data. -/
noncomputable def m4089 : CheckedMaskMove where
  level := 5
  source := 1868303
  destination := 6905
  witness := ⟨#[0, 4, 6, 5, 1, 2, 3], #[0, 4, 5, 6, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4090 in the degree row witness data. -/
noncomputable def m4090 : CheckedMaskMove where
  level := 5
  source := 1868319
  destination := 6907
  witness := ⟨#[0, 4, 6, 5, 1, 2, 3], #[0, 4, 5, 6, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4091 in the degree row witness data. -/
noncomputable def m4091 : CheckedMaskMove where
  level := 5
  source := 1868319
  destination := 6907
  witness := ⟨#[0, 5, 6, 4, 2, 1, 3], #[0, 5, 4, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4092 in the degree row witness data. -/
noncomputable def m4092 : CheckedMaskMove where
  level := 5
  source := 1868335
  destination := 6909
  witness := ⟨#[0, 4, 6, 5, 1, 2, 3], #[0, 4, 5, 6, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4093 in the degree row witness data. -/
noncomputable def m4093 : CheckedMaskMove where
  level := 5
  source := 1868419
  destination := 42220
  witness := ⟨#[2, 1, 5, 6, 0, 3, 4], #[4, 1, 0, 5, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4094 in the degree row witness data. -/
noncomputable def m4094 : CheckedMaskMove where
  level := 5
  source := 1868435
  destination := 43878
  witness := ⟨#[0, 3, 6, 4, 1, 2, 5], #[0, 4, 5, 1, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4095 in the degree row witness data. -/
noncomputable def m4095 : CheckedMaskMove where
  level := 5
  source := 1868451
  destination := 43892
  witness := ⟨#[0, 3, 6, 4, 1, 2, 5], #[0, 4, 5, 1, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4096 in the degree row witness data. -/
noncomputable def m4096 : CheckedMaskMove where
  level := 5
  source := 1933375
  destination := 6655
  witness := ⟨#[0, 5, 6, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4097 in the degree row witness data. -/
noncomputable def m4097 : CheckedMaskMove where
  level := 5
  source := 1933839
  destination := 7158
  witness := ⟨#[0, 5, 6, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4098 in the degree row witness data. -/
noncomputable def m4098 : CheckedMaskMove where
  level := 5
  source := 1933855
  destination := 7159
  witness := ⟨#[0, 5, 6, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4099 in the degree row witness data. -/
noncomputable def m4099 : CheckedMaskMove where
  level := 5
  source := 1933871
  destination := 7166
  witness := ⟨#[0, 5, 6, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4100 in the degree row witness data. -/
noncomputable def m4100 : CheckedMaskMove where
  level := 5
  source := 1933871
  destination := 7166
  witness := ⟨#[0, 5, 6, 4, 2, 1, 3], #[0, 5, 4, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4101 in the degree row witness data. -/
noncomputable def m4101 : CheckedMaskMove where
  level := 5
  source := 1933955
  destination := 44008
  witness := ⟨#[0, 4, 6, 3, 2, 1, 5], #[0, 5, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4102 in the degree row witness data. -/
noncomputable def m4102 : CheckedMaskMove where
  level := 5
  source := 1933971
  destination := 44009
  witness := ⟨#[0, 4, 6, 3, 2, 1, 5], #[0, 5, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4103 in the degree row witness data. -/
noncomputable def m4103 : CheckedMaskMove where
  level := 5
  source := 1933987
  destination := 44024
  witness := ⟨#[0, 4, 6, 3, 2, 1, 5], #[0, 5, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4104 in the degree row witness data. -/
noncomputable def m4104 : CheckedMaskMove where
  level := 5
  source := 1933987
  destination := 44024
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4105 in the degree row witness data. -/
noncomputable def m4105 : CheckedMaskMove where
  level := 5
  source := 1998911
  destination := 6655
  witness := ⟨#[0, 5, 6, 3, 2, 4, 1], #[0, 6, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4106 in the degree row witness data. -/
noncomputable def m4106 : CheckedMaskMove where
  level := 5
  source := 1999375
  destination := 39674
  witness := ⟨#[0, 5, 6, 4, 2, 1, 3], #[0, 5, 4, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4107 in the degree row witness data. -/
noncomputable def m4107 : CheckedMaskMove where
  level := 5
  source := 1999391
  destination := 39675
  witness := ⟨#[0, 5, 6, 4, 2, 1, 3], #[0, 5, 4, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4108 in the degree row witness data. -/
noncomputable def m4108 : CheckedMaskMove where
  level := 5
  source := 1999407
  destination := 39678
  witness := ⟨#[0, 5, 6, 4, 2, 1, 3], #[0, 5, 4, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4109 in the degree row witness data. -/
noncomputable def m4109 : CheckedMaskMove where
  level := 5
  source := 1999407
  destination := 39678
  witness := ⟨#[0, 5, 6, 4, 3, 1, 2], #[0, 5, 6, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4110 in the degree row witness data. -/
noncomputable def m4110 : CheckedMaskMove where
  level := 5
  source := 1999491
  destination := 48048
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4111 in the degree row witness data. -/
noncomputable def m4111 : CheckedMaskMove where
  level := 5
  source := 1999491
  destination := 48048
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4112 in the degree row witness data. -/
noncomputable def m4112 : CheckedMaskMove where
  level := 5
  source := 1999491
  destination := 48048
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4113 in the degree row witness data. -/
noncomputable def m4113 : CheckedMaskMove where
  level := 5
  source := 1999507
  destination := 48049
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4114 in the degree row witness data. -/
noncomputable def m4114 : CheckedMaskMove where
  level := 5
  source := 1999507
  destination := 48049
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4115 in the degree row witness data. -/
noncomputable def m4115 : CheckedMaskMove where
  level := 5
  source := 1999523
  destination := 48052
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4116 in the degree row witness data. -/
noncomputable def m4116 : CheckedMaskMove where
  level := 5
  source := 1999523
  destination := 48052
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4117 in the degree row witness data. -/
noncomputable def m4117 : CheckedMaskMove where
  level := 5
  source := 2064447
  destination := 39423
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4118 in the degree row witness data. -/
noncomputable def m4118 : CheckedMaskMove where
  level := 5
  source := 2064447
  destination := 39423
  witness := ⟨#[0, 5, 6, 1, 4, 3, 2], #[0, 3, 6, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4119 in the degree row witness data. -/
noncomputable def m4119 : CheckedMaskMove where
  level := 5
  source := 2064911
  destination := 39926
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4120 in the degree row witness data. -/
noncomputable def m4120 : CheckedMaskMove where
  level := 5
  source := 2064927
  destination := 39927
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4121 in the degree row witness data. -/
noncomputable def m4121 : CheckedMaskMove where
  level := 5
  source := 2064943
  destination := 39934
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4122 in the degree row witness data. -/
noncomputable def m4122 : CheckedMaskMove where
  level := 5
  source := 2064943
  destination := 39934
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4123 in the degree row witness data. -/
noncomputable def m4123 : CheckedMaskMove where
  level := 5
  source := 2064943
  destination := 39934
  witness := ⟨#[0, 5, 6, 3, 4, 1, 2], #[0, 5, 6, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4124 in the degree row witness data. -/
noncomputable def m4124 : CheckedMaskMove where
  level := 5
  source := 2065027
  destination := 48112
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4125 in the degree row witness data. -/
noncomputable def m4125 : CheckedMaskMove where
  level := 5
  source := 2065027
  destination := 48112
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4126 in the degree row witness data. -/
noncomputable def m4126 : CheckedMaskMove where
  level := 5
  source := 2065027
  destination := 48112
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4127 in the degree row witness data. -/
noncomputable def m4127 : CheckedMaskMove where
  level := 5
  source := 2065043
  destination := 48113
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4128 in the degree row witness data. -/
noncomputable def m4128 : CheckedMaskMove where
  level := 5
  source := 2065043
  destination := 48113
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4129 in the degree row witness data. -/
noncomputable def m4129 : CheckedMaskMove where
  level := 5
  source := 2065059
  destination := 48116
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4130 in the degree row witness data. -/
noncomputable def m4130 : CheckedMaskMove where
  level := 5
  source := 2065059
  destination := 48116
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4131 in the degree row witness data. -/
noncomputable def m4131 : CheckedMaskMove where
  level := 4
  source := 4439
  destination := 695
  witness := ⟨#[0, 2, 5, 1, 4, 3], #[0, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4132 in the degree row witness data. -/
noncomputable def m4132 : CheckedMaskMove where
  level := 4
  source := 12627
  destination := 758
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4133 in the degree row witness data. -/
noncomputable def m4133 : CheckedMaskMove where
  level := 4
  source := 12627
  destination := 758
  witness := ⟨#[1, 2, 4, 0, 5, 3], #[3, 0, 1, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4134 in the degree row witness data. -/
noncomputable def m4134 : CheckedMaskMove where
  level := 4
  source := 12631
  destination := 759
  witness := ⟨#[0, 2, 5, 1, 4, 3], #[0, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4135 in the degree row witness data. -/
noncomputable def m4135 : CheckedMaskMove where
  level := 4
  source := 20819
  destination := 1749
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4136 in the degree row witness data. -/
noncomputable def m4136 : CheckedMaskMove where
  level := 4
  source := 20823
  destination := 1751
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4137 in the degree row witness data. -/
noncomputable def m4137 : CheckedMaskMove where
  level := 4
  source := 20823
  destination := 1751
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4138 in the degree row witness data. -/
noncomputable def m4138 : CheckedMaskMove where
  level := 4
  source := 24787
  destination := 954
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4139 in the degree row witness data. -/
noncomputable def m4139 : CheckedMaskMove where
  level := 4
  source := 28883
  destination := 1788
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4140 in the degree row witness data. -/
noncomputable def m4140 : CheckedMaskMove where
  level := 4
  source := 29015
  destination := 1783
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4141 in the degree row witness data. -/
noncomputable def m4141 : CheckedMaskMove where
  level := 4
  source := 29015
  destination := 1783
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4142 in the degree row witness data. -/
noncomputable def m4142 : CheckedMaskMove where
  level := 5
  source := 1081987
  destination := 6820
  witness := ⟨#[1, 3, 5, 2, 4, 0, 6], #[5, 0, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4143 in the degree row witness data. -/
noncomputable def m4143 : CheckedMaskMove where
  level := 5
  source := 1081987
  destination := 6820
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4144 in the degree row witness data. -/
noncomputable def m4144 : CheckedMaskMove where
  level := 5
  source := 1081987
  destination := 6820
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4145 in the degree row witness data. -/
noncomputable def m4145 : CheckedMaskMove where
  level := 5
  source := 1082003
  destination := 6821
  witness := ⟨#[1, 3, 5, 2, 4, 0, 6], #[5, 0, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4146 in the degree row witness data. -/
noncomputable def m4146 : CheckedMaskMove where
  level := 5
  source := 1082007
  destination := 6823
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4147 in the degree row witness data. -/
noncomputable def m4147 : CheckedMaskMove where
  level := 5
  source := 1082007
  destination := 6823
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4148 in the degree row witness data. -/
noncomputable def m4148 : CheckedMaskMove where
  level := 5
  source := 1082023
  destination := 6829
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4149 in the degree row witness data. -/
noncomputable def m4149 : CheckedMaskMove where
  level := 5
  source := 1147539
  destination := 6823
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4150 in the degree row witness data. -/
noncomputable def m4150 : CheckedMaskMove where
  level := 5
  source := 1147543
  destination := 6887
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4151 in the degree row witness data. -/
noncomputable def m4151 : CheckedMaskMove where
  level := 5
  source := 1147543
  destination := 6887
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4152 in the degree row witness data. -/
noncomputable def m4152 : CheckedMaskMove where
  level := 5
  source := 1147559
  destination := 6893
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4153 in the degree row witness data. -/
noncomputable def m4153 : CheckedMaskMove where
  level := 5
  source := 1213079
  destination := 6893
  witness := ⟨#[1, 3, 5, 0, 6, 2, 4], #[3, 0, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4154 in the degree row witness data. -/
noncomputable def m4154 : CheckedMaskMove where
  level := 5
  source := 1213091
  destination := 7084
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4155 in the degree row witness data. -/
noncomputable def m4155 : CheckedMaskMove where
  level := 5
  source := 1213091
  destination := 7084
  witness := ⟨#[1, 3, 5, 0, 6, 2, 4], #[3, 0, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4156 in the degree row witness data. -/
noncomputable def m4156 : CheckedMaskMove where
  level := 5
  source := 1213095
  destination := 7085
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4157 in the degree row witness data. -/
noncomputable def m4157 : CheckedMaskMove where
  level := 5
  source := 1278615
  destination := 6895
  witness := ⟨#[1, 3, 5, 0, 6, 2, 4], #[3, 0, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4158 in the degree row witness data. -/
noncomputable def m4158 : CheckedMaskMove where
  level := 5
  source := 1278627
  destination := 7086
  witness := ⟨#[1, 4, 5, 0, 6, 2, 3], #[3, 0, 5, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4159 in the degree row witness data. -/
noncomputable def m4159 : CheckedMaskMove where
  level := 5
  source := 1278631
  destination := 7087
  witness := ⟨#[1, 3, 5, 0, 6, 2, 4], #[3, 0, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4160 in the degree row witness data. -/
noncomputable def m4160 : CheckedMaskMove where
  level := 5
  source := 1344151
  destination := 6893
  witness := ⟨#[1, 3, 5, 2, 4, 0, 6], #[5, 0, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4161 in the degree row witness data. -/
noncomputable def m4161 : CheckedMaskMove where
  level := 5
  source := 1344167
  destination := 7094
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4162 in the degree row witness data. -/
noncomputable def m4162 : CheckedMaskMove where
  level := 5
  source := 1409687
  destination := 6895
  witness := ⟨#[1, 3, 5, 2, 4, 0, 6], #[5, 0, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4163 in the degree row witness data. -/
noncomputable def m4163 : CheckedMaskMove where
  level := 5
  source := 1409703
  destination := 7158
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4164 in the degree row witness data. -/
noncomputable def m4164 : CheckedMaskMove where
  level := 5
  source := 1475203
  destination := 7860
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4165 in the degree row witness data. -/
noncomputable def m4165 : CheckedMaskMove where
  level := 5
  source := 1475223
  destination := 7926
  witness := ⟨#[2, 3, 4, 0, 5, 1, 6], #[3, 5, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4166 in the degree row witness data. -/
noncomputable def m4166 : CheckedMaskMove where
  level := 5
  source := 1475223
  destination := 7926
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4167 in the degree row witness data. -/
noncomputable def m4167 : CheckedMaskMove where
  level := 5
  source := 1475223
  destination := 7926
  witness := ⟨#[2, 3, 4, 1, 6, 0, 5], #[5, 3, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4168 in the degree row witness data. -/
noncomputable def m4168 : CheckedMaskMove where
  level := 5
  source := 1475235
  destination := 15276
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4169 in the degree row witness data. -/
noncomputable def m4169 : CheckedMaskMove where
  level := 5
  source := 1475239
  destination := 15277
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4170 in the degree row witness data. -/
noncomputable def m4170 : CheckedMaskMove where
  level := 5
  source := 1540739
  destination := 7861
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4171 in the degree row witness data. -/
noncomputable def m4171 : CheckedMaskMove where
  level := 5
  source := 1540759
  destination := 7927
  witness := ⟨#[2, 3, 4, 0, 5, 1, 6], #[3, 5, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4172 in the degree row witness data. -/
noncomputable def m4172 : CheckedMaskMove where
  level := 5
  source := 1540759
  destination := 7927
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4173 in the degree row witness data. -/
noncomputable def m4173 : CheckedMaskMove where
  level := 5
  source := 1540759
  destination := 7927
  witness := ⟨#[2, 3, 4, 1, 6, 0, 5], #[5, 3, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4174 in the degree row witness data. -/
noncomputable def m4174 : CheckedMaskMove where
  level := 5
  source := 1540771
  destination := 15340
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4175 in the degree row witness data. -/
noncomputable def m4175 : CheckedMaskMove where
  level := 5
  source := 1540775
  destination := 15341
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4176 in the degree row witness data. -/
noncomputable def m4176 : CheckedMaskMove where
  level := 5
  source := 1606291
  destination := 43814
  witness := ⟨#[0, 3, 6, 4, 1, 2, 5], #[0, 4, 5, 1, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4177 in the degree row witness data. -/
noncomputable def m4177 : CheckedMaskMove where
  level := 5
  source := 1606295
  destination := 43821
  witness := ⟨#[0, 4, 6, 1, 5, 3, 2], #[0, 3, 6, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4178 in the degree row witness data. -/
noncomputable def m4178 : CheckedMaskMove where
  level := 5
  source := 1606295
  destination := 43821
  witness := ⟨#[0, 4, 6, 3, 2, 1, 5], #[0, 5, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4179 in the degree row witness data. -/
noncomputable def m4179 : CheckedMaskMove where
  level := 5
  source := 1606307
  destination := 42218
  witness := ⟨#[2, 1, 5, 3, 4, 6, 0], #[6, 1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4180 in the degree row witness data. -/
noncomputable def m4180 : CheckedMaskMove where
  level := 5
  source := 1606311
  destination := 43815
  witness := ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4181 in the degree row witness data. -/
noncomputable def m4181 : CheckedMaskMove where
  level := 5
  source := 1671831
  destination := 43891
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4182 in the degree row witness data. -/
noncomputable def m4182 : CheckedMaskMove where
  level := 5
  source := 1671831
  destination := 43891
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4183 in the degree row witness data. -/
noncomputable def m4183 : CheckedMaskMove where
  level := 5
  source := 1671847
  destination := 43893
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4184 in the degree row witness data. -/
noncomputable def m4184 : CheckedMaskMove where
  level := 5
  source := 1737367
  destination := 43885
  witness := ⟨#[0, 4, 6, 1, 5, 3, 2], #[0, 3, 6, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4185 in the degree row witness data. -/
noncomputable def m4185 : CheckedMaskMove where
  level := 5
  source := 1737383
  destination := 43879
  witness := ⟨#[0, 3, 6, 2, 5, 4, 1], #[0, 6, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4186 in the degree row witness data. -/
noncomputable def m4186 : CheckedMaskMove where
  level := 5
  source := 1802903
  destination := 44013
  witness := ⟨#[0, 4, 6, 1, 5, 3, 2], #[0, 3, 6, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4187 in the degree row witness data. -/
noncomputable def m4187 : CheckedMaskMove where
  level := 5
  source := 1802919
  destination := 44011
  witness := ⟨#[0, 4, 6, 1, 5, 3, 2], #[0, 3, 6, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4188 in the degree row witness data. -/
noncomputable def m4188 : CheckedMaskMove where
  level := 5
  source := 1868439
  destination := 43885
  witness := ⟨#[0, 4, 6, 3, 2, 1, 5], #[0, 5, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4189 in the degree row witness data. -/
noncomputable def m4189 : CheckedMaskMove where
  level := 5
  source := 1868455
  destination := 43900
  witness := ⟨#[0, 3, 6, 4, 1, 2, 5], #[0, 4, 5, 1, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4190 in the degree row witness data. -/
noncomputable def m4190 : CheckedMaskMove where
  level := 5
  source := 1933975
  destination := 44013
  witness := ⟨#[0, 4, 6, 3, 2, 1, 5], #[0, 5, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4191 in the degree row witness data. -/
noncomputable def m4191 : CheckedMaskMove where
  level := 5
  source := 1933991
  destination := 44026
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4192 in the degree row witness data. -/
noncomputable def m4192 : CheckedMaskMove where
  level := 5
  source := 1999511
  destination := 48051
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4193 in the degree row witness data. -/
noncomputable def m4193 : CheckedMaskMove where
  level := 5
  source := 1999511
  destination := 48051
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4194 in the degree row witness data. -/
noncomputable def m4194 : CheckedMaskMove where
  level := 5
  source := 1999511
  destination := 48051
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4195 in the degree row witness data. -/
noncomputable def m4195 : CheckedMaskMove where
  level := 5
  source := 1999527
  destination := 48053
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4196 in the degree row witness data. -/
noncomputable def m4196 : CheckedMaskMove where
  level := 5
  source := 2065047
  destination := 48115
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4197 in the degree row witness data. -/
noncomputable def m4197 : CheckedMaskMove where
  level := 5
  source := 2065047
  destination := 48115
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4198 in the degree row witness data. -/
noncomputable def m4198 : CheckedMaskMove where
  level := 5
  source := 2065047
  destination := 48115
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4199 in the degree row witness data. -/
noncomputable def m4199 : CheckedMaskMove where
  level := 5
  source := 2065063
  destination := 48117
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4200 in the degree row witness data. -/
noncomputable def m4200 : CheckedMaskMove where
  level := 4
  source := 12631
  destination := 759
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4201 in the degree row witness data. -/
noncomputable def m4201 : CheckedMaskMove where
  level := 5
  source := 1082027
  destination := 6844
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4202 in the degree row witness data. -/
noncomputable def m4202 : CheckedMaskMove where
  level := 5
  source := 1082027
  destination := 6844
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4203 in the degree row witness data. -/
noncomputable def m4203 : CheckedMaskMove where
  level := 5
  source := 1147543
  destination := 6887
  witness := ⟨#[1, 3, 5, 2, 4, 0, 6], #[5, 0, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4204 in the degree row witness data. -/
noncomputable def m4204 : CheckedMaskMove where
  level := 5
  source := 1147543
  destination := 6887
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4205 in the degree row witness data. -/
noncomputable def m4205 : CheckedMaskMove where
  level := 5
  source := 1147543
  destination := 6887
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4206 in the degree row witness data. -/
noncomputable def m4206 : CheckedMaskMove where
  level := 5
  source := 1147563
  destination := 6908
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4207 in the degree row witness data. -/
noncomputable def m4207 : CheckedMaskMove where
  level := 5
  source := 1147563
  destination := 6908
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4208 in the degree row witness data. -/
noncomputable def m4208 : CheckedMaskMove where
  level := 5
  source := 1213095
  destination := 7085
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4209 in the degree row witness data. -/
noncomputable def m4209 : CheckedMaskMove where
  level := 5
  source := 1213095
  destination := 7085
  witness := ⟨#[1, 3, 5, 0, 6, 2, 4], #[3, 0, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4210 in the degree row witness data. -/
noncomputable def m4210 : CheckedMaskMove where
  level := 5
  source := 1213099
  destination := 7100
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4211 in the degree row witness data. -/
noncomputable def m4211 : CheckedMaskMove where
  level := 5
  source := 1213099
  destination := 7100
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4212 in the degree row witness data. -/
noncomputable def m4212 : CheckedMaskMove where
  level := 5
  source := 1278631
  destination := 7087
  witness := ⟨#[1, 4, 5, 0, 6, 2, 3], #[3, 0, 5, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4213 in the degree row witness data. -/
noncomputable def m4213 : CheckedMaskMove where
  level := 5
  source := 1278635
  destination := 7164
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4214 in the degree row witness data. -/
noncomputable def m4214 : CheckedMaskMove where
  level := 5
  source := 1278635
  destination := 7164
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4215 in the degree row witness data. -/
noncomputable def m4215 : CheckedMaskMove where
  level := 5
  source := 1344171
  destination := 7100
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4216 in the degree row witness data. -/
noncomputable def m4216 : CheckedMaskMove where
  level := 5
  source := 1409707
  destination := 7164
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4217 in the degree row witness data. -/
noncomputable def m4217 : CheckedMaskMove where
  level := 5
  source := 1475223
  destination := 7926
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4218 in the degree row witness data. -/
noncomputable def m4218 : CheckedMaskMove where
  level := 5
  source := 1475239
  destination := 15277
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4219 in the degree row witness data. -/
noncomputable def m4219 : CheckedMaskMove where
  level := 5
  source := 1475243
  destination := 15292
  witness := ⟨#[0, 3, 6, 1, 4, 2, 5], #[0, 3, 5, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4220 in the degree row witness data. -/
noncomputable def m4220 : CheckedMaskMove where
  level := 5
  source := 1475243
  destination := 15292
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4221 in the degree row witness data. -/
noncomputable def m4221 : CheckedMaskMove where
  level := 5
  source := 1475243
  destination := 15292
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4222 in the degree row witness data. -/
noncomputable def m4222 : CheckedMaskMove where
  level := 5
  source := 1475243
  destination := 15292
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4223 in the degree row witness data. -/
noncomputable def m4223 : CheckedMaskMove where
  level := 5
  source := 1540759
  destination := 7927
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4224 in the degree row witness data. -/
noncomputable def m4224 : CheckedMaskMove where
  level := 5
  source := 1540775
  destination := 15341
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4225 in the degree row witness data. -/
noncomputable def m4225 : CheckedMaskMove where
  level := 5
  source := 1540779
  destination := 15356
  witness := ⟨#[0, 3, 6, 1, 4, 2, 5], #[0, 3, 5, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4226 in the degree row witness data. -/
noncomputable def m4226 : CheckedMaskMove where
  level := 5
  source := 1540779
  destination := 15356
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4227 in the degree row witness data. -/
noncomputable def m4227 : CheckedMaskMove where
  level := 5
  source := 1540779
  destination := 15356
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4228 in the degree row witness data. -/
noncomputable def m4228 : CheckedMaskMove where
  level := 5
  source := 1540779
  destination := 15356
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4229 in the degree row witness data. -/
noncomputable def m4229 : CheckedMaskMove where
  level := 5
  source := 1606311
  destination := 43815
  witness := ⟨#[0, 3, 6, 2, 5, 4, 1], #[0, 6, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4230 in the degree row witness data. -/
noncomputable def m4230 : CheckedMaskMove where
  level := 5
  source := 1606315
  destination := 43815
  witness := ⟨#[0, 1, 6, 4, 3, 5, 2], #[0, 1, 6, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4231 in the degree row witness data. -/
noncomputable def m4231 : CheckedMaskMove where
  level := 5
  source := 1606315
  destination := 43815
  witness := ⟨#[0, 1, 6, 5, 2, 4, 3], #[0, 1, 4, 6, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4232 in the degree row witness data. -/
noncomputable def m4232 : CheckedMaskMove where
  level := 5
  source := 1671851
  destination := 43900
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4233 in the degree row witness data. -/
noncomputable def m4233 : CheckedMaskMove where
  level := 5
  source := 1671851
  destination := 43900
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4234 in the degree row witness data. -/
noncomputable def m4234 : CheckedMaskMove where
  level := 5
  source := 1737387
  destination := 43893
  witness := ⟨#[0, 3, 6, 2, 5, 4, 1], #[0, 6, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4235 in the degree row witness data. -/
noncomputable def m4235 : CheckedMaskMove where
  level := 5
  source := 1802923
  destination := 44026
  witness := ⟨#[0, 4, 6, 1, 5, 3, 2], #[0, 3, 6, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4236 in the degree row witness data. -/
noncomputable def m4236 : CheckedMaskMove where
  level := 5
  source := 1868455
  destination := 43900
  witness := ⟨#[0, 4, 6, 3, 2, 1, 5], #[0, 5, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4237 in the degree row witness data. -/
noncomputable def m4237 : CheckedMaskMove where
  level := 5
  source := 1868459
  destination := 43893
  witness := ⟨#[0, 3, 6, 4, 1, 2, 5], #[0, 4, 5, 1, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4238 in the degree row witness data. -/
noncomputable def m4238 : CheckedMaskMove where
  level := 5
  source := 1933995
  destination := 44026
  witness := ⟨#[0, 4, 6, 3, 2, 1, 5], #[0, 5, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4239 in the degree row witness data. -/
noncomputable def m4239 : CheckedMaskMove where
  level := 5
  source := 1999511
  destination := 48051
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4240 in the degree row witness data. -/
noncomputable def m4240 : CheckedMaskMove where
  level := 5
  source := 1999531
  destination := 48060
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4241 in the degree row witness data. -/
noncomputable def m4241 : CheckedMaskMove where
  level := 5
  source := 1999531
  destination := 48060
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4242 in the degree row witness data. -/
noncomputable def m4242 : CheckedMaskMove where
  level := 5
  source := 1999531
  destination := 48060
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4243 in the degree row witness data. -/
noncomputable def m4243 : CheckedMaskMove where
  level := 5
  source := 2065047
  destination := 48115
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4244 in the degree row witness data. -/
noncomputable def m4244 : CheckedMaskMove where
  level := 5
  source := 2065067
  destination := 48124
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4245 in the degree row witness data. -/
noncomputable def m4245 : CheckedMaskMove where
  level := 5
  source := 2065067
  destination := 48124
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4246 in the degree row witness data. -/
noncomputable def m4246 : CheckedMaskMove where
  level := 5
  source := 2065067
  destination := 48124
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4247 in the degree row witness data. -/
noncomputable def m4247 : CheckedMaskMove where
  level := 5
  source := 1344171
  destination := 7100
  witness := ⟨#[0, 4, 6, 2, 3, 1, 5], #[0, 5, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4248 in the degree row witness data. -/
noncomputable def m4248 : CheckedMaskMove where
  level := 5
  source := 1409707
  destination := 7164
  witness := ⟨#[0, 4, 6, 2, 3, 1, 5], #[0, 5, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4249 in the degree row witness data. -/
noncomputable def m4249 : CheckedMaskMove where
  level := 5
  source := 1475243
  destination := 15292
  witness := ⟨#[0, 4, 6, 2, 3, 1, 5], #[0, 5, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4250 in the degree row witness data. -/
noncomputable def m4250 : CheckedMaskMove where
  level := 5
  source := 1475243
  destination := 15292
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4251 in the degree row witness data. -/
noncomputable def m4251 : CheckedMaskMove where
  level := 5
  source := 1540779
  destination := 15356
  witness := ⟨#[0, 4, 6, 2, 3, 1, 5], #[0, 5, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4252 in the degree row witness data. -/
noncomputable def m4252 : CheckedMaskMove where
  level := 5
  source := 1540779
  destination := 15356
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4253 in the degree row witness data. -/
noncomputable def m4253 : CheckedMaskMove where
  level := 3
  source := 643
  destination := 58
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4254 in the degree row witness data. -/
noncomputable def m4254 : CheckedMaskMove where
  level := 3
  source := 643
  destination := 58
  witness := ⟨#[1, 3, 2, 0, 4], #[3, 0, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4255 in the degree row witness data. -/
noncomputable def m4255 : CheckedMaskMove where
  level := 3
  source := 647
  destination := 59
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4256 in the degree row witness data. -/
noncomputable def m4256 : CheckedMaskMove where
  level := 3
  source := 647
  destination := 59
  witness := ⟨#[1, 3, 2, 0, 4], #[3, 0, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4257 in the degree row witness data. -/
noncomputable def m4257 : CheckedMaskMove where
  level := 4
  source := 16775
  destination := 633
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4258 in the degree row witness data. -/
noncomputable def m4258 : CheckedMaskMove where
  level := 4
  source := 16775
  destination := 633
  witness := ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4259 in the degree row witness data. -/
noncomputable def m4259 : CheckedMaskMove where
  level := 4
  source := 17415
  destination := 122
  witness := ⟨#[0, 4, 2, 5, 1, 3], #[0, 4, 2, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4260 in the degree row witness data. -/
noncomputable def m4260 : CheckedMaskMove where
  level := 4
  source := 17415
  destination := 122
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4261 in the degree row witness data. -/
noncomputable def m4261 : CheckedMaskMove where
  level := 4
  source := 17423
  destination := 123
  witness := ⟨#[0, 4, 2, 5, 1, 3], #[0, 4, 2, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4262 in the degree row witness data. -/
noncomputable def m4262 : CheckedMaskMove where
  level := 4
  source := 17423
  destination := 123
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4263 in the degree row witness data. -/
noncomputable def m4263 : CheckedMaskMove where
  level := 4
  source := 17431
  destination := 126
  witness := ⟨#[0, 4, 2, 5, 1, 3], #[0, 4, 2, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4264 in the degree row witness data. -/
noncomputable def m4264 : CheckedMaskMove where
  level := 4
  source := 20631
  destination := 254
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4265 in the degree row witness data. -/
noncomputable def m4265 : CheckedMaskMove where
  level := 4
  source := 20871
  destination := 762
  witness := ⟨#[0, 2, 5, 4, 1, 3], #[0, 4, 1, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4266 in the degree row witness data. -/
noncomputable def m4266 : CheckedMaskMove where
  level := 4
  source := 21511
  destination := 246
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4267 in the degree row witness data. -/
noncomputable def m4267 : CheckedMaskMove where
  level := 4
  source := 21511
  destination := 246
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4268 in the degree row witness data. -/
noncomputable def m4268 : CheckedMaskMove where
  level := 4
  source := 21511
  destination := 246
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4269 in the degree row witness data. -/
noncomputable def m4269 : CheckedMaskMove where
  level := 4
  source := 21519
  destination := 247
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4270 in the degree row witness data. -/
noncomputable def m4270 : CheckedMaskMove where
  level := 4
  source := 21519
  destination := 247
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4271 in the degree row witness data. -/
noncomputable def m4271 : CheckedMaskMove where
  level := 4
  source := 21519
  destination := 247
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4272 in the degree row witness data. -/
noncomputable def m4272 : CheckedMaskMove where
  level := 4
  source := 21527
  destination := 254
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4273 in the degree row witness data. -/
noncomputable def m4273 : CheckedMaskMove where
  level := 4
  source := 21527
  destination := 254
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4274 in the degree row witness data. -/
noncomputable def m4274 : CheckedMaskMove where
  level := 4
  source := 24967
  destination := 762
  witness := ⟨#[0, 2, 5, 4, 3, 1], #[0, 5, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4275 in the degree row witness data. -/
noncomputable def m4275 : CheckedMaskMove where
  level := 4
  source := 25607
  destination := 700
  witness := ⟨#[0, 5, 3, 4, 2, 1], #[0, 5, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4276 in the degree row witness data. -/
noncomputable def m4276 : CheckedMaskMove where
  level := 4
  source := 25607
  destination := 700
  witness := ⟨#[0, 5, 4, 3, 1, 2], #[0, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4277 in the degree row witness data. -/
noncomputable def m4277 : CheckedMaskMove where
  level := 4
  source := 25615
  destination := 701
  witness := ⟨#[0, 5, 4, 3, 1, 2], #[0, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4278 in the degree row witness data. -/
noncomputable def m4278 : CheckedMaskMove where
  level := 4
  source := 25623
  destination := 701
  witness := ⟨#[0, 5, 3, 4, 2, 1], #[0, 5, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4279 in the degree row witness data. -/
noncomputable def m4279 : CheckedMaskMove where
  level := 4
  source := 29063
  destination := 1788
  witness := ⟨#[0, 3, 5, 4, 1, 2], #[0, 4, 5, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4280 in the degree row witness data. -/
noncomputable def m4280 : CheckedMaskMove where
  level := 4
  source := 29063
  destination := 1788
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4281 in the degree row witness data. -/
noncomputable def m4281 : CheckedMaskMove where
  level := 4
  source := 29703
  destination := 762
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4282 in the degree row witness data. -/
noncomputable def m4282 : CheckedMaskMove where
  level := 4
  source := 29711
  destination := 763
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4283 in the degree row witness data. -/
noncomputable def m4283 : CheckedMaskMove where
  level := 4
  source := 29719
  destination := 766
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4284 in the degree row witness data. -/
noncomputable def m4284 : CheckedMaskMove where
  level := 4
  source := 16839
  destination := 761
  witness := ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4285 in the degree row witness data. -/
noncomputable def m4285 : CheckedMaskMove where
  level := 4
  source := 17475
  destination := 692
  witness := ⟨#[2, 1, 3, 4, 0, 5], #[4, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4286 in the degree row witness data. -/
noncomputable def m4286 : CheckedMaskMove where
  level := 4
  source := 17475
  destination := 692
  witness := ⟨#[3, 0, 2, 5, 1, 4], #[1, 4, 2, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4287 in the degree row witness data. -/
noncomputable def m4287 : CheckedMaskMove where
  level := 4
  source := 17479
  destination := 760
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4288 in the degree row witness data. -/
noncomputable def m4288 : CheckedMaskMove where
  level := 4
  source := 17479
  destination := 760
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4289 in the degree row witness data. -/
noncomputable def m4289 : CheckedMaskMove where
  level := 4
  source := 17483
  destination := 694
  witness := ⟨#[2, 1, 3, 4, 0, 5], #[4, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4290 in the degree row witness data. -/
noncomputable def m4290 : CheckedMaskMove where
  level := 4
  source := 17487
  destination := 761
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4291 in the degree row witness data. -/
noncomputable def m4291 : CheckedMaskMove where
  level := 4
  source := 17487
  destination := 761
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4292 in the degree row witness data. -/
noncomputable def m4292 : CheckedMaskMove where
  level := 4
  source := 17491
  destination := 922
  witness := ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4293 in the degree row witness data. -/
noncomputable def m4293 : CheckedMaskMove where
  level := 4
  source := 17495
  destination := 926
  witness := ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4294 in the degree row witness data. -/
noncomputable def m4294 : CheckedMaskMove where
  level := 4
  source := 20931
  destination := 923
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4295 in the degree row witness data. -/
noncomputable def m4295 : CheckedMaskMove where
  level := 4
  source := 20931
  destination := 923
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4296 in the degree row witness data. -/
noncomputable def m4296 : CheckedMaskMove where
  level := 4
  source := 20935
  destination := 1781
  witness := ⟨#[0, 1, 5, 3, 2, 4], #[0, 1, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4297 in the degree row witness data. -/
noncomputable def m4297 : CheckedMaskMove where
  level := 4
  source := 21571
  destination := 700
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4298 in the degree row witness data. -/
noncomputable def m4298 : CheckedMaskMove where
  level := 4
  source := 21571
  destination := 700
  witness := ⟨#[2, 1, 3, 4, 0, 5], #[4, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4299 in the degree row witness data. -/
noncomputable def m4299 : CheckedMaskMove where
  level := 4
  source := 21575
  destination := 762
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4300 in the degree row witness data. -/
noncomputable def m4300 : CheckedMaskMove where
  level := 4
  source := 21579
  destination := 701
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4301 in the degree row witness data. -/
noncomputable def m4301 : CheckedMaskMove where
  level := 4
  source := 21583
  destination := 763
  witness := ⟨#[1, 3, 4, 2, 0, 5], #[4, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4302 in the degree row witness data. -/
noncomputable def m4302 : CheckedMaskMove where
  level := 4
  source := 21587
  destination := 956
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4303 in the degree row witness data. -/
noncomputable def m4303 : CheckedMaskMove where
  level := 4
  source := 21591
  destination := 958
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4304 in the degree row witness data. -/
noncomputable def m4304 : CheckedMaskMove where
  level := 4
  source := 25027
  destination := 923
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4305 in the degree row witness data. -/
noncomputable def m4305 : CheckedMaskMove where
  level := 4
  source := 25031
  destination := 1781
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4306 in the degree row witness data. -/
noncomputable def m4306 : CheckedMaskMove where
  level := 4
  source := 25667
  destination := 1880
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4307 in the degree row witness data. -/
noncomputable def m4307 : CheckedMaskMove where
  level := 4
  source := 25667
  destination := 1880
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4308 in the degree row witness data. -/
noncomputable def m4308 : CheckedMaskMove where
  level := 4
  source := 25667
  destination := 1880
  witness := ⟨#[1, 3, 5, 2, 0, 4], #[4, 0, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4309 in the degree row witness data. -/
noncomputable def m4309 : CheckedMaskMove where
  level := 4
  source := 25667
  destination := 1880
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4310 in the degree row witness data. -/
noncomputable def m4310 : CheckedMaskMove where
  level := 4
  source := 25667
  destination := 1880
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4311 in the degree row witness data. -/
noncomputable def m4311 : CheckedMaskMove where
  level := 4
  source := 25667
  destination := 1880
  witness := ⟨#[5, 0, 1, 4, 3, 2], #[1, 2, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4312 in the degree row witness data. -/
noncomputable def m4312 : CheckedMaskMove where
  level := 4
  source := 25667
  destination := 1880
  witness := ⟨#[5, 1, 0, 3, 4, 2], #[2, 1, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4313 in the degree row witness data. -/
noncomputable def m4313 : CheckedMaskMove where
  level := 4
  source := 25671
  destination := 1881
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4314 in the degree row witness data. -/
noncomputable def m4314 : CheckedMaskMove where
  level := 4
  source := 25671
  destination := 1881
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4315 in the degree row witness data. -/
noncomputable def m4315 : CheckedMaskMove where
  level := 4
  source := 25675
  destination := 1881
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4316 in the degree row witness data. -/
noncomputable def m4316 : CheckedMaskMove where
  level := 4
  source := 25675
  destination := 1881
  witness := ⟨#[1, 3, 5, 2, 0, 4], #[4, 0, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4317 in the degree row witness data. -/
noncomputable def m4317 : CheckedMaskMove where
  level := 4
  source := 25679
  destination := 1883
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4318 in the degree row witness data. -/
noncomputable def m4318 : CheckedMaskMove where
  level := 4
  source := 25679
  destination := 1883
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4319 in the degree row witness data. -/
noncomputable def m4319 : CheckedMaskMove where
  level := 4
  source := 25683
  destination := 1884
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4320 in the degree row witness data. -/
noncomputable def m4320 : CheckedMaskMove where
  level := 4
  source := 25687
  destination := 1885
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4321 in the degree row witness data. -/
noncomputable def m4321 : CheckedMaskMove where
  level := 4
  source := 29123
  destination := 5873
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4322 in the degree row witness data. -/
noncomputable def m4322 : CheckedMaskMove where
  level := 4
  source := 29123
  destination := 5873
  witness := ⟨#[0, 1, 5, 3, 2, 4], #[0, 1, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4323 in the degree row witness data. -/
noncomputable def m4323 : CheckedMaskMove where
  level := 4
  source := 29123
  destination := 5873
  witness := ⟨#[0, 1, 5, 4, 3, 2], #[0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4324 in the degree row witness data. -/
noncomputable def m4324 : CheckedMaskMove where
  level := 4
  source := 29127
  destination := 5875
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4325 in the degree row witness data. -/
noncomputable def m4325 : CheckedMaskMove where
  level := 4
  source := 29127
  destination := 5875
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4326 in the degree row witness data. -/
noncomputable def m4326 : CheckedMaskMove where
  level := 4
  source := 29763
  destination := 1881
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4327 in the degree row witness data. -/
noncomputable def m4327 : CheckedMaskMove where
  level := 4
  source := 29763
  destination := 1881
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4328 in the degree row witness data. -/
noncomputable def m4328 : CheckedMaskMove where
  level := 4
  source := 29767
  destination := 1883
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4329 in the degree row witness data. -/
noncomputable def m4329 : CheckedMaskMove where
  level := 4
  source := 29767
  destination := 1883
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4330 in the degree row witness data. -/
noncomputable def m4330 : CheckedMaskMove where
  level := 4
  source := 29771
  destination := 1883
  witness := ⟨#[1, 3, 5, 2, 0, 4], #[4, 0, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4331 in the degree row witness data. -/
noncomputable def m4331 : CheckedMaskMove where
  level := 4
  source := 29771
  destination := 1883
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4332 in the degree row witness data. -/
noncomputable def m4332 : CheckedMaskMove where
  level := 4
  source := 29775
  destination := 1915
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4333 in the degree row witness data. -/
noncomputable def m4333 : CheckedMaskMove where
  level := 4
  source := 29775
  destination := 1915
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4334 in the degree row witness data. -/
noncomputable def m4334 : CheckedMaskMove where
  level := 4
  source := 29775
  destination := 1915
  witness := ⟨#[1, 3, 5, 2, 0, 4], #[4, 0, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4335 in the degree row witness data. -/
noncomputable def m4335 : CheckedMaskMove where
  level := 4
  source := 29775
  destination := 1915
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4336 in the degree row witness data. -/
noncomputable def m4336 : CheckedMaskMove where
  level := 4
  source := 29775
  destination := 1915
  witness := ⟨#[2, 3, 4, 1, 0, 5], #[4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4337 in the degree row witness data. -/
noncomputable def m4337 : CheckedMaskMove where
  level := 4
  source := 29775
  destination := 1915
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4338 in the degree row witness data. -/
noncomputable def m4338 : CheckedMaskMove where
  level := 4
  source := 29779
  destination := 1916
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4339 in the degree row witness data. -/
noncomputable def m4339 : CheckedMaskMove where
  level := 4
  source := 29779
  destination := 1916
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4340 in the degree row witness data. -/
noncomputable def m4340 : CheckedMaskMove where
  level := 4
  source := 29783
  destination := 1917
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4341 in the degree row witness data. -/
noncomputable def m4341 : CheckedMaskMove where
  level := 4
  source := 17287
  destination := 5907
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4342 in the degree row witness data. -/
noncomputable def m4342 : CheckedMaskMove where
  level := 4
  source := 17287
  destination := 5907
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4343 in the degree row witness data. -/
noncomputable def m4343 : CheckedMaskMove where
  level := 4
  source := 17287
  destination := 5907
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4344 in the degree row witness data. -/
noncomputable def m4344 : CheckedMaskMove where
  level := 4
  source := 17287
  destination := 5907
  witness := ⟨#[2, 0, 4, 3, 1, 5], #[1, 4, 0, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4345 in the degree row witness data. -/
noncomputable def m4345 : CheckedMaskMove where
  level := 4
  source := 17923
  destination := 659
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4346 in the degree row witness data. -/
noncomputable def m4346 : CheckedMaskMove where
  level := 4
  source := 17923
  destination := 659
  witness := ⟨#[2, 3, 0, 5, 1, 4], #[2, 4, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4347 in the degree row witness data. -/
noncomputable def m4347 : CheckedMaskMove where
  level := 4
  source := 17927
  destination := 694
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4348 in the degree row witness data. -/
noncomputable def m4348 : CheckedMaskMove where
  level := 4
  source := 17931
  destination := 691
  witness := ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4349 in the degree row witness data. -/
noncomputable def m4349 : CheckedMaskMove where
  level := 4
  source := 17931
  destination := 691
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4350 in the degree row witness data. -/
noncomputable def m4350 : CheckedMaskMove where
  level := 4
  source := 17931
  destination := 691
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4351 in the degree row witness data. -/
noncomputable def m4351 : CheckedMaskMove where
  level := 4
  source := 17931
  destination := 691
  witness := ⟨#[2, 3, 0, 5, 1, 4], #[2, 4, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4352 in the degree row witness data. -/
noncomputable def m4352 : CheckedMaskMove where
  level := 4
  source := 17931
  destination := 691
  witness := ⟨#[2, 3, 1, 4, 0, 5], #[4, 2, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4353 in the degree row witness data. -/
noncomputable def m4353 : CheckedMaskMove where
  level := 4
  source := 17935
  destination := 695
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4354 in the degree row witness data. -/
noncomputable def m4354 : CheckedMaskMove where
  level := 4
  source := 17939
  destination := 693
  witness := ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4355 in the degree row witness data. -/
noncomputable def m4355 : CheckedMaskMove where
  level := 4
  source := 17939
  destination := 693
  witness := ⟨#[1, 4, 0, 5, 3, 2], #[2, 0, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4356 in the degree row witness data. -/
noncomputable def m4356 : CheckedMaskMove where
  level := 4
  source := 17943
  destination := 701
  witness := ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4357 in the degree row witness data. -/
noncomputable def m4357 : CheckedMaskMove where
  level := 4
  source := 21139
  destination := 956
  witness := ⟨#[1, 5, 2, 3, 0, 4], #[4, 0, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4358 in the degree row witness data. -/
noncomputable def m4358 : CheckedMaskMove where
  level := 4
  source := 21379
  destination := 1881
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4359 in the degree row witness data. -/
noncomputable def m4359 : CheckedMaskMove where
  level := 4
  source := 21379
  destination := 1881
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4360 in the degree row witness data. -/
noncomputable def m4360 : CheckedMaskMove where
  level := 4
  source := 21383
  destination := 5941
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4361 in the degree row witness data. -/
noncomputable def m4361 : CheckedMaskMove where
  level := 4
  source := 21383
  destination := 5941
  witness := ⟨#[2, 1, 4, 3, 0, 5], #[4, 1, 0, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4362 in the degree row witness data. -/
noncomputable def m4362 : CheckedMaskMove where
  level := 4
  source := 21383
  destination := 5941
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4363 in the degree row witness data. -/
noncomputable def m4363 : CheckedMaskMove where
  level := 4
  source := 22019
  destination := 694
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4364 in the degree row witness data. -/
noncomputable def m4364 : CheckedMaskMove where
  level := 4
  source := 22023
  destination := 758
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4365 in the degree row witness data. -/
noncomputable def m4365 : CheckedMaskMove where
  level := 4
  source := 22023
  destination := 758
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4366 in the degree row witness data. -/
noncomputable def m4366 : CheckedMaskMove where
  level := 4
  source := 22023
  destination := 758
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4367 in the degree row witness data. -/
noncomputable def m4367 : CheckedMaskMove where
  level := 4
  source := 22027
  destination := 695
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4368 in the degree row witness data. -/
noncomputable def m4368 : CheckedMaskMove where
  level := 4
  source := 22031
  destination := 759
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4369 in the degree row witness data. -/
noncomputable def m4369 : CheckedMaskMove where
  level := 4
  source := 22031
  destination := 759
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4370 in the degree row witness data. -/
noncomputable def m4370 : CheckedMaskMove where
  level := 4
  source := 22031
  destination := 759
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4371 in the degree row witness data. -/
noncomputable def m4371 : CheckedMaskMove where
  level := 4
  source := 22035
  destination := 762
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4372 in the degree row witness data. -/
noncomputable def m4372 : CheckedMaskMove where
  level := 4
  source := 22039
  destination := 766
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4373 in the degree row witness data. -/
noncomputable def m4373 : CheckedMaskMove where
  level := 4
  source := 22039
  destination := 766
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4374 in the degree row witness data. -/
noncomputable def m4374 : CheckedMaskMove where
  level := 4
  source := 25479
  destination := 5941
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4375 in the degree row witness data. -/
noncomputable def m4375 : CheckedMaskMove where
  level := 4
  source := 25479
  destination := 5941
  witness := ⟨#[1, 2, 5, 0, 4, 3], #[3, 0, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4376 in the degree row witness data. -/
noncomputable def m4376 : CheckedMaskMove where
  level := 4
  source := 25479
  destination := 5941
  witness := ⟨#[3, 0, 4, 2, 5, 1], #[1, 5, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4377 in the degree row witness data. -/
noncomputable def m4377 : CheckedMaskMove where
  level := 4
  source := 26115
  destination := 922
  witness := ⟨#[2, 3, 0, 4, 5, 1], #[2, 5, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4378 in the degree row witness data. -/
noncomputable def m4378 : CheckedMaskMove where
  level := 4
  source := 26115
  destination := 922
  witness := ⟨#[2, 3, 0, 5, 4, 1], #[2, 5, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4379 in the degree row witness data. -/
noncomputable def m4379 : CheckedMaskMove where
  level := 4
  source := 26119
  destination := 1749
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4380 in the degree row witness data. -/
noncomputable def m4380 : CheckedMaskMove where
  level := 4
  source := 26119
  destination := 1749
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4381 in the degree row witness data. -/
noncomputable def m4381 : CheckedMaskMove where
  level := 4
  source := 26123
  destination := 1749
  witness := ⟨#[0, 5, 1, 4, 3, 2], #[0, 2, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4382 in the degree row witness data. -/
noncomputable def m4382 : CheckedMaskMove where
  level := 4
  source := 26123
  destination := 1749
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4383 in the degree row witness data. -/
noncomputable def m4383 : CheckedMaskMove where
  level := 4
  source := 26127
  destination := 1751
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4384 in the degree row witness data. -/
noncomputable def m4384 : CheckedMaskMove where
  level := 4
  source := 26127
  destination := 1751
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4385 in the degree row witness data. -/
noncomputable def m4385 : CheckedMaskMove where
  level := 4
  source := 26131
  destination := 954
  witness := ⟨#[2, 3, 0, 4, 5, 1], #[2, 5, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4386 in the degree row witness data. -/
noncomputable def m4386 : CheckedMaskMove where
  level := 4
  source := 26135
  destination := 1751
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4387 in the degree row witness data. -/
noncomputable def m4387 : CheckedMaskMove where
  level := 4
  source := 29571
  destination := 5948
  witness := ⟨#[1, 2, 5, 0, 3, 4], #[3, 0, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4388 in the degree row witness data. -/
noncomputable def m4388 : CheckedMaskMove where
  level := 4
  source := 29571
  destination := 5948
  witness := ⟨#[5, 0, 1, 2, 3, 4], #[1, 2, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4389 in the degree row witness data. -/
noncomputable def m4389 : CheckedMaskMove where
  level := 4
  source := 29575
  destination := 5949
  witness := ⟨#[1, 2, 5, 0, 3, 4], #[3, 0, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4390 in the degree row witness data. -/
noncomputable def m4390 : CheckedMaskMove where
  level := 4
  source := 30211
  destination := 1780
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4391 in the degree row witness data. -/
noncomputable def m4391 : CheckedMaskMove where
  level := 4
  source := 30211
  destination := 1780
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4392 in the degree row witness data. -/
noncomputable def m4392 : CheckedMaskMove where
  level := 4
  source := 30215
  destination := 1781
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4393 in the degree row witness data. -/
noncomputable def m4393 : CheckedMaskMove where
  level := 4
  source := 30219
  destination := 1781
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4394 in the degree row witness data. -/
noncomputable def m4394 : CheckedMaskMove where
  level := 4
  source := 30223
  destination := 1783
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4395 in the degree row witness data. -/
noncomputable def m4395 : CheckedMaskMove where
  level := 4
  source := 30223
  destination := 1783
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4396 in the degree row witness data. -/
noncomputable def m4396 : CheckedMaskMove where
  level := 4
  source := 30227
  destination := 1788
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4397 in the degree row witness data. -/
noncomputable def m4397 : CheckedMaskMove where
  level := 4
  source := 30231
  destination := 1789
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4398 in the degree row witness data. -/
noncomputable def m4398 : CheckedMaskMove where
  level := 4
  source := 17347
  destination := 926
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4399 in the degree row witness data. -/
noncomputable def m4399 : CheckedMaskMove where
  level := 4
  source := 17347
  destination := 926
  witness := ⟨#[5, 0, 1, 4, 2, 3], #[1, 2, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end

/- ENReplay.RowMoves000325.P011 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 4400 in the degree row witness data. -/
noncomputable def m4400 : CheckedMaskMove where
  level := 4
  source := 17351
  destination := 5911
  witness := ⟨#[2, 0, 4, 3, 1, 5], #[1, 4, 0, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4401 in the degree row witness data. -/
noncomputable def m4401 : CheckedMaskMove where
  level := 4
  source := 17987
  destination := 922
  witness := ⟨#[4, 1, 0, 5, 2, 3], #[2, 1, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4402 in the degree row witness data. -/
noncomputable def m4402 : CheckedMaskMove where
  level := 4
  source := 17987
  destination := 922
  witness := ⟨#[5, 1, 0, 4, 2, 3], #[2, 1, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4403 in the degree row witness data. -/
noncomputable def m4403 : CheckedMaskMove where
  level := 4
  source := 17991
  destination := 1780
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4404 in the degree row witness data. -/
noncomputable def m4404 : CheckedMaskMove where
  level := 4
  source := 17995
  destination := 1749
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4405 in the degree row witness data. -/
noncomputable def m4405 : CheckedMaskMove where
  level := 4
  source := 17995
  destination := 1749
  witness := ⟨#[3, 2, 1, 4, 0, 5], #[4, 2, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4406 in the degree row witness data. -/
noncomputable def m4406 : CheckedMaskMove where
  level := 4
  source := 17999
  destination := 1781
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4407 in the degree row witness data. -/
noncomputable def m4407 : CheckedMaskMove where
  level := 4
  source := 18007
  destination := 1885
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4408 in the degree row witness data. -/
noncomputable def m4408 : CheckedMaskMove where
  level := 4
  source := 21383
  destination := 5941
  witness := ⟨#[1, 2, 5, 0, 3, 4], #[3, 0, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4409 in the degree row witness data. -/
noncomputable def m4409 : CheckedMaskMove where
  level := 4
  source := 21443
  destination := 1885
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4410 in the degree row witness data. -/
noncomputable def m4410 : CheckedMaskMove where
  level := 4
  source := 21447
  destination := 5943
  witness := ⟨#[1, 2, 5, 0, 3, 4], #[3, 0, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4411 in the degree row witness data. -/
noncomputable def m4411 : CheckedMaskMove where
  level := 4
  source := 21447
  destination := 5943
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4412 in the degree row witness data. -/
noncomputable def m4412 : CheckedMaskMove where
  level := 4
  source := 22083
  destination := 1749
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4413 in the degree row witness data. -/
noncomputable def m4413 : CheckedMaskMove where
  level := 4
  source := 22083
  destination := 1749
  witness := ⟨#[4, 2, 1, 3, 0, 5], #[4, 2, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4414 in the degree row witness data. -/
noncomputable def m4414 : CheckedMaskMove where
  level := 4
  source := 22087
  destination := 1781
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4415 in the degree row witness data. -/
noncomputable def m4415 : CheckedMaskMove where
  level := 4
  source := 22091
  destination := 1751
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4416 in the degree row witness data. -/
noncomputable def m4416 : CheckedMaskMove where
  level := 4
  source := 22091
  destination := 1751
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4417 in the degree row witness data. -/
noncomputable def m4417 : CheckedMaskMove where
  level := 4
  source := 22095
  destination := 1783
  witness := ⟨#[1, 4, 3, 2, 0, 5], #[4, 0, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4418 in the degree row witness data. -/
noncomputable def m4418 : CheckedMaskMove where
  level := 4
  source := 22099
  destination := 1916
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4419 in the degree row witness data. -/
noncomputable def m4419 : CheckedMaskMove where
  level := 4
  source := 22103
  destination := 1917
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4420 in the degree row witness data. -/
noncomputable def m4420 : CheckedMaskMove where
  level := 4
  source := 25299
  destination := 2012
  witness := ⟨#[1, 4, 5, 0, 2, 3], #[3, 0, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4421 in the degree row witness data. -/
noncomputable def m4421 : CheckedMaskMove where
  level := 4
  source := 25539
  destination := 1885
  witness := ⟨#[4, 0, 2, 3, 5, 1], #[1, 5, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4422 in the degree row witness data. -/
noncomputable def m4422 : CheckedMaskMove where
  level := 4
  source := 25543
  destination := 5943
  witness := ⟨#[1, 2, 5, 0, 4, 3], #[3, 0, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4423 in the degree row witness data. -/
noncomputable def m4423 : CheckedMaskMove where
  level := 4
  source := 25543
  destination := 5943
  witness := ⟨#[3, 0, 4, 2, 5, 1], #[1, 5, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4424 in the degree row witness data. -/
noncomputable def m4424 : CheckedMaskMove where
  level := 4
  source := 26179
  destination := 1884
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4425 in the degree row witness data. -/
noncomputable def m4425 : CheckedMaskMove where
  level := 4
  source := 26179
  destination := 1884
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4426 in the degree row witness data. -/
noncomputable def m4426 : CheckedMaskMove where
  level := 4
  source := 26179
  destination := 1884
  witness := ⟨#[4, 2, 0, 3, 5, 1], #[2, 5, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4427 in the degree row witness data. -/
noncomputable def m4427 : CheckedMaskMove where
  level := 4
  source := 26179
  destination := 1884
  witness := ⟨#[5, 1, 0, 3, 4, 2], #[2, 1, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4428 in the degree row witness data. -/
noncomputable def m4428 : CheckedMaskMove where
  level := 4
  source := 26183
  destination := 1885
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4429 in the degree row witness data. -/
noncomputable def m4429 : CheckedMaskMove where
  level := 4
  source := 26187
  destination := 1916
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4430 in the degree row witness data. -/
noncomputable def m4430 : CheckedMaskMove where
  level := 4
  source := 26187
  destination := 1916
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4431 in the degree row witness data. -/
noncomputable def m4431 : CheckedMaskMove where
  level := 4
  source := 26191
  destination := 1917
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4432 in the degree row witness data. -/
noncomputable def m4432 : CheckedMaskMove where
  level := 4
  source := 26199
  destination := 2013
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4433 in the degree row witness data. -/
noncomputable def m4433 : CheckedMaskMove where
  level := 4
  source := 29635
  destination := 5950
  witness := ⟨#[1, 2, 5, 0, 3, 4], #[3, 0, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4434 in the degree row witness data. -/
noncomputable def m4434 : CheckedMaskMove where
  level := 4
  source := 29635
  destination := 5950
  witness := ⟨#[5, 0, 1, 2, 3, 4], #[1, 2, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4435 in the degree row witness data. -/
noncomputable def m4435 : CheckedMaskMove where
  level := 4
  source := 29639
  destination := 5951
  witness := ⟨#[1, 2, 5, 0, 3, 4], #[3, 0, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4436 in the degree row witness data. -/
noncomputable def m4436 : CheckedMaskMove where
  level := 4
  source := 30275
  destination := 1885
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4437 in the degree row witness data. -/
noncomputable def m4437 : CheckedMaskMove where
  level := 4
  source := 30279
  destination := 1887
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4438 in the degree row witness data. -/
noncomputable def m4438 : CheckedMaskMove where
  level := 4
  source := 30279
  destination := 1887
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4439 in the degree row witness data. -/
noncomputable def m4439 : CheckedMaskMove where
  level := 4
  source := 30283
  destination := 1917
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4440 in the degree row witness data. -/
noncomputable def m4440 : CheckedMaskMove where
  level := 4
  source := 30287
  destination := 1919
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4441 in the degree row witness data. -/
noncomputable def m4441 : CheckedMaskMove where
  level := 4
  source := 30287
  destination := 1919
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4442 in the degree row witness data. -/
noncomputable def m4442 : CheckedMaskMove where
  level := 4
  source := 30291
  destination := 2014
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4443 in the degree row witness data. -/
noncomputable def m4443 : CheckedMaskMove where
  level := 4
  source := 30295
  destination := 2015
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4444 in the degree row witness data. -/
noncomputable def m4444 : CheckedMaskMove where
  level := 4
  source := 6219
  destination := 922
  witness := ⟨#[0, 4, 2, 1, 5, 3], #[0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4445 in the degree row witness data. -/
noncomputable def m4445 : CheckedMaskMove where
  level := 4
  source := 6219
  destination := 922
  witness := ⟨#[0, 5, 2, 1, 4, 3], #[0, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4446 in the degree row witness data. -/
noncomputable def m4446 : CheckedMaskMove where
  level := 4
  source := 6235
  destination := 926
  witness := ⟨#[0, 4, 2, 1, 5, 3], #[0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4447 in the degree row witness data. -/
noncomputable def m4447 : CheckedMaskMove where
  level := 4
  source := 6235
  destination := 926
  witness := ⟨#[0, 5, 2, 1, 4, 3], #[0, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4448 in the degree row witness data. -/
noncomputable def m4448 : CheckedMaskMove where
  level := 4
  source := 6235
  destination := 926
  witness := ⟨#[0, 5, 3, 1, 4, 2], #[0, 3, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4449 in the degree row witness data. -/
noncomputable def m4449 : CheckedMaskMove where
  level := 4
  source := 6339
  destination := 760
  witness := ⟨#[4, 1, 0, 2, 3, 5], #[2, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4450 in the degree row witness data. -/
noncomputable def m4450 : CheckedMaskMove where
  level := 4
  source := 6355
  destination := 5907
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4451 in the degree row witness data. -/
noncomputable def m4451 : CheckedMaskMove where
  level := 4
  source := 6355
  destination := 5907
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4452 in the degree row witness data. -/
noncomputable def m4452 : CheckedMaskMove where
  level := 4
  source := 6355
  destination := 5907
  witness := ⟨#[2, 0, 3, 1, 5, 4], #[1, 3, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4453 in the degree row witness data. -/
noncomputable def m4453 : CheckedMaskMove where
  level := 4
  source := 6355
  destination := 5907
  witness := ⟨#[2, 0, 4, 1, 5, 3], #[1, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4454 in the degree row witness data. -/
noncomputable def m4454 : CheckedMaskMove where
  level := 4
  source := 14411
  destination := 956
  witness := ⟨#[0, 5, 3, 1, 4, 2], #[0, 3, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4455 in the degree row witness data. -/
noncomputable def m4455 : CheckedMaskMove where
  level := 4
  source := 14411
  destination := 956
  witness := ⟨#[1, 5, 2, 0, 4, 3], #[3, 0, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4456 in the degree row witness data. -/
noncomputable def m4456 : CheckedMaskMove where
  level := 4
  source := 14427
  destination := 958
  witness := ⟨#[0, 4, 3, 1, 5, 2], #[0, 3, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4457 in the degree row witness data. -/
noncomputable def m4457 : CheckedMaskMove where
  level := 4
  source := 14427
  destination := 958
  witness := ⟨#[0, 5, 3, 1, 4, 2], #[0, 3, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4458 in the degree row witness data. -/
noncomputable def m4458 : CheckedMaskMove where
  level := 4
  source := 14531
  destination := 1881
  witness := ⟨#[3, 1, 2, 0, 5, 4], #[3, 1, 2, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4459 in the degree row witness data. -/
noncomputable def m4459 : CheckedMaskMove where
  level := 4
  source := 14531
  destination := 1881
  witness := ⟨#[4, 0, 2, 1, 5, 3], #[1, 3, 2, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4460 in the degree row witness data. -/
noncomputable def m4460 : CheckedMaskMove where
  level := 4
  source := 14547
  destination := 5941
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4461 in the degree row witness data. -/
noncomputable def m4461 : CheckedMaskMove where
  level := 4
  source := 14547
  destination := 5941
  witness := ⟨#[2, 1, 4, 0, 5, 3], #[3, 1, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4462 in the degree row witness data. -/
noncomputable def m4462 : CheckedMaskMove where
  level := 4
  source := 14547
  destination := 5941
  witness := ⟨#[3, 0, 4, 1, 5, 2], #[1, 3, 5, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4463 in the degree row witness data. -/
noncomputable def m4463 : CheckedMaskMove where
  level := 4
  source := 17351
  destination := 5911
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4464 in the degree row witness data. -/
noncomputable def m4464 : CheckedMaskMove where
  level := 4
  source := 17991
  destination := 1780
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4465 in the degree row witness data. -/
noncomputable def m4465 : CheckedMaskMove where
  level := 4
  source := 22095
  destination := 1783
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4466 in the degree row witness data. -/
noncomputable def m4466 : CheckedMaskMove where
  level := 4
  source := 22603
  destination := 1884
  witness := ⟨#[3, 2, 1, 4, 0, 5], #[4, 2, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4467 in the degree row witness data. -/
noncomputable def m4467 : CheckedMaskMove where
  level := 4
  source := 22619
  destination := 1885
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4468 in the degree row witness data. -/
noncomputable def m4468 : CheckedMaskMove where
  level := 4
  source := 22723
  destination := 1881
  witness := ⟨#[3, 1, 2, 5, 0, 4], #[4, 1, 2, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4469 in the degree row witness data. -/
noncomputable def m4469 : CheckedMaskMove where
  level := 4
  source := 22723
  destination := 1881
  witness := ⟨#[4, 0, 2, 5, 1, 3], #[1, 4, 2, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4470 in the degree row witness data. -/
noncomputable def m4470 : CheckedMaskMove where
  level := 4
  source := 22739
  destination := 5941
  witness := ⟨#[0, 3, 5, 4, 2, 1], #[0, 5, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4471 in the degree row witness data. -/
noncomputable def m4471 : CheckedMaskMove where
  level := 4
  source := 22739
  destination := 5941
  witness := ⟨#[1, 2, 5, 4, 3, 0], #[5, 0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4472 in the degree row witness data. -/
noncomputable def m4472 : CheckedMaskMove where
  level := 4
  source := 22739
  destination := 5941
  witness := ⟨#[2, 1, 4, 5, 0, 3], #[4, 1, 0, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4473 in the degree row witness data. -/
noncomputable def m4473 : CheckedMaskMove where
  level := 4
  source := 22739
  destination := 5941
  witness := ⟨#[3, 0, 4, 5, 1, 2], #[1, 4, 5, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4474 in the degree row witness data. -/
noncomputable def m4474 : CheckedMaskMove where
  level := 4
  source := 25303
  destination := 2013
  witness := ⟨#[1, 4, 5, 0, 2, 3], #[3, 0, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4475 in the degree row witness data. -/
noncomputable def m4475 : CheckedMaskMove where
  level := 4
  source := 26199
  destination := 2013
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4476 in the degree row witness data. -/
noncomputable def m4476 : CheckedMaskMove where
  level := 4
  source := 30795
  destination := 1916
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4477 in the degree row witness data. -/
noncomputable def m4477 : CheckedMaskMove where
  level := 4
  source := 30795
  destination := 1916
  witness := ⟨#[0, 5, 4, 1, 3, 2], #[0, 3, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4478 in the degree row witness data. -/
noncomputable def m4478 : CheckedMaskMove where
  level := 4
  source := 30811
  destination := 1917
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4479 in the degree row witness data. -/
noncomputable def m4479 : CheckedMaskMove where
  level := 4
  source := 30915
  destination := 5948
  witness := ⟨#[1, 2, 5, 3, 4, 0], #[5, 0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4480 in the degree row witness data. -/
noncomputable def m4480 : CheckedMaskMove where
  level := 4
  source := 30915
  destination := 5948
  witness := ⟨#[5, 0, 1, 3, 4, 2], #[1, 2, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4481 in the degree row witness data. -/
noncomputable def m4481 : CheckedMaskMove where
  level := 4
  source := 30931
  destination := 5949
  witness := ⟨#[1, 2, 5, 3, 4, 0], #[5, 0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4482 in the degree row witness data. -/
noncomputable def m4482 : CheckedMaskMove where
  level := 5
  source := 1083019
  destination := 39538
  witness := ⟨#[0, 2, 6, 1, 5, 3, 4], #[0, 3, 1, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4483 in the degree row witness data. -/
noncomputable def m4483 : CheckedMaskMove where
  level := 5
  source := 1083267
  destination := 41953
  witness := ⟨#[0, 1, 6, 2, 5, 3, 4], #[0, 1, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4484 in the degree row witness data. -/
noncomputable def m4484 : CheckedMaskMove where
  level := 5
  source := 1083267
  destination := 41953
  witness := ⟨#[0, 1, 6, 3, 4, 2, 5], #[0, 1, 5, 3, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4485 in the degree row witness data. -/
noncomputable def m4485 : CheckedMaskMove where
  level := 5
  source := 1089675
  destination := 7088
  witness := ⟨#[1, 3, 5, 2, 4, 0, 6], #[5, 0, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4486 in the degree row witness data. -/
noncomputable def m4486 : CheckedMaskMove where
  level := 5
  source := 1089675
  destination := 7088
  witness := ⟨#[1, 4, 5, 2, 3, 0, 6], #[5, 0, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4487 in the degree row witness data. -/
noncomputable def m4487 : CheckedMaskMove where
  level := 5
  source := 1089691
  destination := 7089
  witness := ⟨#[1, 3, 5, 2, 4, 0, 6], #[5, 0, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4488 in the degree row witness data. -/
noncomputable def m4488 : CheckedMaskMove where
  level := 5
  source := 1089691
  destination := 7089
  witness := ⟨#[1, 4, 5, 2, 3, 0, 6], #[5, 0, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4489 in the degree row witness data. -/
noncomputable def m4489 : CheckedMaskMove where
  level := 5
  source := 1089707
  destination := 7740
  witness := ⟨#[0, 3, 5, 2, 4, 1, 6], #[0, 5, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4490 in the degree row witness data. -/
noncomputable def m4490 : CheckedMaskMove where
  level := 5
  source := 1089923
  destination := 39536
  witness := ⟨#[1, 2, 5, 3, 4, 0, 6], #[5, 0, 1, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4491 in the degree row witness data. -/
noncomputable def m4491 : CheckedMaskMove where
  level := 5
  source := 1089939
  destination := 39537
  witness := ⟨#[1, 2, 5, 3, 4, 0, 6], #[5, 0, 1, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4492 in the degree row witness data. -/
noncomputable def m4492 : CheckedMaskMove where
  level := 5
  source := 1089955
  destination := 40498
  witness := ⟨#[0, 2, 5, 3, 4, 1, 6], #[0, 5, 1, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4493 in the degree row witness data. -/
noncomputable def m4493 : CheckedMaskMove where
  level := 5
  source := 1148555
  destination := 39666
  witness := ⟨#[0, 2, 6, 1, 5, 3, 4], #[0, 3, 1, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4494 in the degree row witness data. -/
noncomputable def m4494 : CheckedMaskMove where
  level := 5
  source := 1148803
  destination := 42103
  witness := ⟨#[3, 0, 4, 1, 6, 2, 5], #[1, 3, 5, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4495 in the degree row witness data. -/
noncomputable def m4495 : CheckedMaskMove where
  level := 5
  source := 1148803
  destination := 42103
  witness := ⟨#[3, 0, 4, 2, 5, 1, 6], #[1, 5, 3, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4496 in the degree row witness data. -/
noncomputable def m4496 : CheckedMaskMove where
  level := 5
  source := 1155211
  destination := 7090
  witness := ⟨#[1, 3, 5, 2, 4, 0, 6], #[5, 0, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4497 in the degree row witness data. -/
noncomputable def m4497 : CheckedMaskMove where
  level := 5
  source := 1155211
  destination := 7090
  witness := ⟨#[1, 4, 5, 2, 3, 0, 6], #[5, 0, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4498 in the degree row witness data. -/
noncomputable def m4498 : CheckedMaskMove where
  level := 5
  source := 1155227
  destination := 7091
  witness := ⟨#[1, 3, 5, 2, 4, 0, 6], #[5, 0, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4499 in the degree row witness data. -/
noncomputable def m4499 : CheckedMaskMove where
  level := 5
  source := 1155227
  destination := 7091
  witness := ⟨#[1, 4, 5, 2, 3, 0, 6], #[5, 0, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4500 in the degree row witness data. -/
noncomputable def m4500 : CheckedMaskMove where
  level := 5
  source := 1155243
  destination := 7804
  witness := ⟨#[0, 3, 5, 2, 4, 1, 6], #[0, 5, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4501 in the degree row witness data. -/
noncomputable def m4501 : CheckedMaskMove where
  level := 5
  source := 1155459
  destination := 39540
  witness := ⟨#[1, 2, 5, 3, 4, 0, 6], #[5, 0, 1, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4502 in the degree row witness data. -/
noncomputable def m4502 : CheckedMaskMove where
  level := 5
  source := 1155475
  destination := 39541
  witness := ⟨#[1, 2, 5, 3, 4, 0, 6], #[5, 0, 1, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4503 in the degree row witness data. -/
noncomputable def m4503 : CheckedMaskMove where
  level := 5
  source := 1155491
  destination := 40564
  witness := ⟨#[0, 3, 5, 2, 4, 1, 6], #[0, 5, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4504 in the degree row witness data. -/
noncomputable def m4504 : CheckedMaskMove where
  level := 5
  source := 1214091
  destination := 39666
  witness := ⟨#[0, 2, 6, 1, 5, 4, 3], #[0, 3, 1, 6, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4505 in the degree row witness data. -/
noncomputable def m4505 : CheckedMaskMove where
  level := 5
  source := 1214339
  destination := 42103
  witness := ⟨#[3, 0, 4, 1, 6, 5, 2], #[1, 3, 6, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4506 in the degree row witness data. -/
noncomputable def m4506 : CheckedMaskMove where
  level := 5
  source := 1214339
  destination := 42103
  witness := ⟨#[3, 0, 4, 2, 5, 6, 1], #[1, 6, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4507 in the degree row witness data. -/
noncomputable def m4507 : CheckedMaskMove where
  level := 5
  source := 1220747
  destination := 7864
  witness := ⟨#[0, 5, 4, 1, 6, 2, 3], #[0, 3, 5, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4508 in the degree row witness data. -/
noncomputable def m4508 : CheckedMaskMove where
  level := 5
  source := 1220747
  destination := 7864
  witness := ⟨#[0, 6, 4, 1, 5, 2, 3], #[0, 3, 5, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4509 in the degree row witness data. -/
noncomputable def m4509 : CheckedMaskMove where
  level := 5
  source := 1220747
  destination := 7864
  witness := ⟨#[1, 6, 3, 0, 5, 2, 4], #[3, 0, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4510 in the degree row witness data. -/
noncomputable def m4510 : CheckedMaskMove where
  level := 5
  source := 1220763
  destination := 7866
  witness := ⟨#[0, 5, 4, 1, 6, 2, 3], #[0, 3, 5, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4511 in the degree row witness data. -/
noncomputable def m4511 : CheckedMaskMove where
  level := 5
  source := 1220763
  destination := 7866
  witness := ⟨#[0, 6, 4, 1, 5, 2, 3], #[0, 3, 5, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4512 in the degree row witness data. -/
noncomputable def m4512 : CheckedMaskMove where
  level := 5
  source := 1220779
  destination := 7868
  witness := ⟨#[0, 5, 4, 1, 6, 2, 3], #[0, 3, 5, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4513 in the degree row witness data. -/
noncomputable def m4513 : CheckedMaskMove where
  level := 5
  source := 1220995
  destination := 44337
  witness := ⟨#[4, 1, 3, 0, 6, 2, 5], #[3, 1, 5, 2, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4514 in the degree row witness data. -/
noncomputable def m4514 : CheckedMaskMove where
  level := 5
  source := 1220995
  destination := 44337
  witness := ⟨#[5, 0, 2, 1, 6, 3, 4], #[1, 3, 2, 5, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4515 in the degree row witness data. -/
noncomputable def m4515 : CheckedMaskMove where
  level := 5
  source := 1221011
  destination := 44466
  witness := ⟨#[2, 3, 5, 1, 4, 0, 6], #[5, 3, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4516 in the degree row witness data. -/
noncomputable def m4516 : CheckedMaskMove where
  level := 5
  source := 1221011
  destination := 44466
  witness := ⟨#[3, 2, 4, 0, 5, 1, 6], #[3, 5, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4517 in the degree row witness data. -/
noncomputable def m4517 : CheckedMaskMove where
  level := 5
  source := 1221027
  destination := 48692
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4518 in the degree row witness data. -/
noncomputable def m4518 : CheckedMaskMove where
  level := 5
  source := 1279627
  destination := 39922
  witness := ⟨#[0, 2, 6, 1, 5, 3, 4], #[0, 3, 1, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4519 in the degree row witness data. -/
noncomputable def m4519 : CheckedMaskMove where
  level := 5
  source := 1279875
  destination := 42415
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4520 in the degree row witness data. -/
noncomputable def m4520 : CheckedMaskMove where
  level := 5
  source := 1286283
  destination := 7866
  witness := ⟨#[1, 6, 3, 0, 5, 2, 4], #[3, 0, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4521 in the degree row witness data. -/
noncomputable def m4521 : CheckedMaskMove where
  level := 5
  source := 1286299
  destination := 7930
  witness := ⟨#[0, 5, 4, 1, 6, 2, 3], #[0, 3, 5, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4522 in the degree row witness data. -/
noncomputable def m4522 : CheckedMaskMove where
  level := 5
  source := 1286299
  destination := 7930
  witness := ⟨#[0, 6, 4, 1, 5, 2, 3], #[0, 3, 5, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4523 in the degree row witness data. -/
noncomputable def m4523 : CheckedMaskMove where
  level := 5
  source := 1286299
  destination := 7930
  witness := ⟨#[1, 6, 3, 0, 5, 2, 4], #[3, 0, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4524 in the degree row witness data. -/
noncomputable def m4524 : CheckedMaskMove where
  level := 5
  source := 1286315
  destination := 7932
  witness := ⟨#[0, 5, 4, 1, 6, 2, 3], #[0, 3, 5, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4525 in the degree row witness data. -/
noncomputable def m4525 : CheckedMaskMove where
  level := 5
  source := 1286531
  destination := 44339
  witness := ⟨#[3, 2, 4, 0, 5, 1, 6], #[3, 5, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4526 in the degree row witness data. -/
noncomputable def m4526 : CheckedMaskMove where
  level := 5
  source := 1286531
  destination := 44339
  witness := ⟨#[4, 1, 3, 0, 6, 2, 5], #[3, 1, 5, 2, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4527 in the degree row witness data. -/
noncomputable def m4527 : CheckedMaskMove where
  level := 5
  source := 1286547
  destination := 44467
  witness := ⟨#[2, 3, 5, 1, 4, 0, 6], #[5, 3, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4528 in the degree row witness data. -/
noncomputable def m4528 : CheckedMaskMove where
  level := 5
  source := 1286547
  destination := 44467
  witness := ⟨#[3, 2, 4, 0, 5, 1, 6], #[3, 5, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4529 in the degree row witness data. -/
noncomputable def m4529 : CheckedMaskMove where
  level := 5
  source := 1286563
  destination := 48756
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4530 in the degree row witness data. -/
noncomputable def m4530 : CheckedMaskMove where
  level := 5
  source := 1345163
  destination := 42222
  witness := ⟨#[2, 0, 5, 6, 1, 3, 4], #[1, 4, 0, 5, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4531 in the degree row witness data. -/
noncomputable def m4531 : CheckedMaskMove where
  level := 5
  source := 1345411
  destination := 42103
  witness := ⟨#[3, 0, 4, 5, 2, 1, 6], #[1, 5, 4, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4532 in the degree row witness data. -/
noncomputable def m4532 : CheckedMaskMove where
  level := 5
  source := 1345411
  destination := 42103
  witness := ⟨#[3, 0, 4, 6, 1, 2, 5], #[1, 4, 5, 0, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4533 in the degree row witness data. -/
noncomputable def m4533 : CheckedMaskMove where
  level := 5
  source := 1351819
  destination := 7092
  witness := ⟨#[1, 4, 5, 2, 3, 0, 6], #[5, 0, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4534 in the degree row witness data. -/
noncomputable def m4534 : CheckedMaskMove where
  level := 5
  source := 1351835
  destination := 7093
  witness := ⟨#[1, 4, 5, 2, 3, 0, 6], #[5, 0, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4535 in the degree row witness data. -/
noncomputable def m4535 : CheckedMaskMove where
  level := 5
  source := 1351851
  destination := 7868
  witness := ⟨#[0, 4, 5, 2, 3, 1, 6], #[0, 5, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4536 in the degree row witness data. -/
noncomputable def m4536 : CheckedMaskMove where
  level := 5
  source := 1352067
  destination := 39540
  witness := ⟨#[1, 2, 5, 4, 3, 0, 6], #[5, 0, 1, 4, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4537 in the degree row witness data. -/
noncomputable def m4537 : CheckedMaskMove where
  level := 5
  source := 1352083
  destination := 39541
  witness := ⟨#[1, 2, 5, 4, 3, 0, 6], #[5, 0, 1, 4, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4538 in the degree row witness data. -/
noncomputable def m4538 : CheckedMaskMove where
  level := 5
  source := 1352099
  destination := 40564
  witness := ⟨#[0, 3, 5, 4, 2, 1, 6], #[0, 5, 4, 1, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4539 in the degree row witness data. -/
noncomputable def m4539 : CheckedMaskMove where
  level := 5
  source := 1410699
  destination := 44010
  witness := ⟨#[0, 2, 6, 3, 4, 1, 5], #[0, 5, 1, 3, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4540 in the degree row witness data. -/
noncomputable def m4540 : CheckedMaskMove where
  level := 5
  source := 1410947
  destination := 42415
  witness := ⟨#[2, 0, 5, 3, 4, 1, 6], #[1, 5, 0, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4541 in the degree row witness data. -/
noncomputable def m4541 : CheckedMaskMove where
  level := 5
  source := 1417355
  destination := 7094
  witness := ⟨#[1, 4, 5, 2, 3, 0, 6], #[5, 0, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4542 in the degree row witness data. -/
noncomputable def m4542 : CheckedMaskMove where
  level := 5
  source := 1417371
  destination := 7095
  witness := ⟨#[1, 4, 5, 2, 3, 0, 6], #[5, 0, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4543 in the degree row witness data. -/
noncomputable def m4543 : CheckedMaskMove where
  level := 5
  source := 1417387
  destination := 7932
  witness := ⟨#[0, 4, 5, 2, 3, 1, 6], #[0, 5, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4544 in the degree row witness data. -/
noncomputable def m4544 : CheckedMaskMove where
  level := 5
  source := 1417603
  destination := 39548
  witness := ⟨#[1, 2, 5, 3, 4, 0, 6], #[5, 0, 1, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4545 in the degree row witness data. -/
noncomputable def m4545 : CheckedMaskMove where
  level := 5
  source := 1417619
  destination := 39549
  witness := ⟨#[1, 2, 5, 3, 4, 0, 6], #[5, 0, 1, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4546 in the degree row witness data. -/
noncomputable def m4546 : CheckedMaskMove where
  level := 5
  source := 1417635
  destination := 40572
  witness := ⟨#[1, 2, 5, 3, 4, 0, 6], #[5, 0, 1, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4547 in the degree row witness data. -/
noncomputable def m4547 : CheckedMaskMove where
  level := 5
  source := 1475243
  destination := 15292
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4548 in the degree row witness data. -/
noncomputable def m4548 : CheckedMaskMove where
  level := 5
  source := 1476235
  destination := 48052
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4549 in the degree row witness data. -/
noncomputable def m4549 : CheckedMaskMove where
  level := 5
  source := 1476235
  destination := 48052
  witness := ⟨#[0, 3, 6, 2, 5, 1, 4], #[0, 5, 3, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4550 in the degree row witness data. -/
noncomputable def m4550 : CheckedMaskMove where
  level := 5
  source := 1476483
  destination := 58935
  witness := ⟨#[3, 0, 4, 1, 5, 2, 6], #[1, 3, 5, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4551 in the degree row witness data. -/
noncomputable def m4551 : CheckedMaskMove where
  level := 5
  source := 1476483
  destination := 58935
  witness := ⟨#[3, 0, 4, 1, 6, 2, 5], #[1, 3, 5, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4552 in the degree row witness data. -/
noncomputable def m4552 : CheckedMaskMove where
  level := 5
  source := 1476483
  destination := 58935
  witness := ⟨#[3, 0, 4, 2, 5, 1, 6], #[1, 5, 3, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4553 in the degree row witness data. -/
noncomputable def m4553 : CheckedMaskMove where
  level := 5
  source := 1476483
  destination := 58935
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4554 in the degree row witness data. -/
noncomputable def m4554 : CheckedMaskMove where
  level := 5
  source := 1482891
  destination := 15796
  witness := ⟨#[1, 6, 4, 0, 3, 2, 5], #[3, 0, 5, 4, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4555 in the degree row witness data. -/
noncomputable def m4555 : CheckedMaskMove where
  level := 5
  source := 1482891
  destination := 15796
  witness := ⟨#[2, 5, 4, 0, 3, 1, 6], #[3, 5, 0, 4, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4556 in the degree row witness data. -/
noncomputable def m4556 : CheckedMaskMove where
  level := 5
  source := 1482907
  destination := 15797
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4557 in the degree row witness data. -/
noncomputable def m4557 : CheckedMaskMove where
  level := 5
  source := 1482907
  destination := 15797
  witness := ⟨#[1, 4, 6, 2, 3, 0, 5], #[5, 0, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4558 in the degree row witness data. -/
noncomputable def m4558 : CheckedMaskMove where
  level := 5
  source := 1482923
  destination := 15804
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4559 in the degree row witness data. -/
noncomputable def m4559 : CheckedMaskMove where
  level := 5
  source := 1483139
  destination := 44472
  witness := ⟨#[2, 3, 5, 1, 4, 0, 6], #[5, 3, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4560 in the degree row witness data. -/
noncomputable def m4560 : CheckedMaskMove where
  level := 5
  source := 1483155
  destination := 44474
  witness := ⟨#[2, 3, 5, 1, 4, 0, 6], #[5, 3, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4561 in the degree row witness data. -/
noncomputable def m4561 : CheckedMaskMove where
  level := 5
  source := 1483171
  destination := 48824
  witness := ⟨#[0, 4, 6, 2, 3, 1, 5], #[0, 5, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4562 in the degree row witness data. -/
noncomputable def m4562 : CheckedMaskMove where
  level := 5
  source := 1540779
  destination := 15356
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4563 in the degree row witness data. -/
noncomputable def m4563 : CheckedMaskMove where
  level := 5
  source := 1541771
  destination := 48116
  witness := ⟨#[0, 3, 6, 1, 5, 2, 4], #[0, 3, 5, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4564 in the degree row witness data. -/
noncomputable def m4564 : CheckedMaskMove where
  level := 5
  source := 1541771
  destination := 48116
  witness := ⟨#[0, 3, 6, 2, 5, 1, 4], #[0, 5, 3, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4565 in the degree row witness data. -/
noncomputable def m4565 : CheckedMaskMove where
  level := 5
  source := 1542019
  destination := 58999
  witness := ⟨#[3, 0, 4, 1, 5, 2, 6], #[1, 3, 5, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4566 in the degree row witness data. -/
noncomputable def m4566 : CheckedMaskMove where
  level := 5
  source := 1542019
  destination := 58999
  witness := ⟨#[3, 0, 4, 1, 6, 2, 5], #[1, 3, 5, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4567 in the degree row witness data. -/
noncomputable def m4567 : CheckedMaskMove where
  level := 5
  source := 1542019
  destination := 58999
  witness := ⟨#[3, 0, 4, 2, 5, 1, 6], #[1, 5, 3, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4568 in the degree row witness data. -/
noncomputable def m4568 : CheckedMaskMove where
  level := 5
  source := 1542019
  destination := 58999
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4569 in the degree row witness data. -/
noncomputable def m4569 : CheckedMaskMove where
  level := 5
  source := 1548427
  destination := 15797
  witness := ⟨#[2, 5, 4, 0, 3, 1, 6], #[3, 5, 0, 4, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4570 in the degree row witness data. -/
noncomputable def m4570 : CheckedMaskMove where
  level := 5
  source := 1548443
  destination := 15799
  witness := ⟨#[1, 4, 6, 2, 3, 0, 5], #[5, 0, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4571 in the degree row witness data. -/
noncomputable def m4571 : CheckedMaskMove where
  level := 5
  source := 1548443
  destination := 15799
  witness := ⟨#[2, 4, 5, 1, 3, 0, 6], #[5, 3, 0, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4572 in the degree row witness data. -/
noncomputable def m4572 : CheckedMaskMove where
  level := 5
  source := 1548459
  destination := 15868
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4573 in the degree row witness data. -/
noncomputable def m4573 : CheckedMaskMove where
  level := 5
  source := 1548675
  destination := 44473
  witness := ⟨#[2, 3, 5, 1, 4, 0, 6], #[5, 3, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4574 in the degree row witness data. -/
noncomputable def m4574 : CheckedMaskMove where
  level := 5
  source := 1548691
  destination := 44475
  witness := ⟨#[2, 3, 5, 1, 4, 0, 6], #[5, 3, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4575 in the degree row witness data. -/
noncomputable def m4575 : CheckedMaskMove where
  level := 5
  source := 1548707
  destination := 48826
  witness := ⟨#[1, 3, 6, 2, 4, 0, 5], #[5, 0, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4576 in the degree row witness data. -/
noncomputable def m4576 : CheckedMaskMove where
  level := 5
  source := 1607307
  destination := 42222
  witness := ⟨#[2, 0, 5, 6, 1, 4, 3], #[1, 4, 0, 6, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4577 in the degree row witness data. -/
noncomputable def m4577 : CheckedMaskMove where
  level := 5
  source := 1607555
  destination := 42103
  witness := ⟨#[3, 0, 4, 5, 2, 6, 1], #[1, 6, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4578 in the degree row witness data. -/
noncomputable def m4578 : CheckedMaskMove where
  level := 5
  source := 1607555
  destination := 42103
  witness := ⟨#[3, 0, 4, 6, 1, 5, 2], #[1, 4, 6, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4579 in the degree row witness data. -/
noncomputable def m4579 : CheckedMaskMove where
  level := 5
  source := 1613963
  destination := 44340
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4580 in the degree row witness data. -/
noncomputable def m4580 : CheckedMaskMove where
  level := 5
  source := 1613963
  destination := 44340
  witness := ⟨#[3, 2, 4, 5, 0, 1, 6], #[4, 5, 1, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4581 in the degree row witness data. -/
noncomputable def m4581 : CheckedMaskMove where
  level := 5
  source := 1613979
  destination := 44341
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4582 in the degree row witness data. -/
noncomputable def m4582 : CheckedMaskMove where
  level := 5
  source := 1613995
  destination := 44348
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4583 in the degree row witness data. -/
noncomputable def m4583 : CheckedMaskMove where
  level := 5
  source := 1614211
  destination := 44337
  witness := ⟨#[4, 1, 3, 6, 0, 2, 5], #[4, 1, 5, 2, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4584 in the degree row witness data. -/
noncomputable def m4584 : CheckedMaskMove where
  level := 5
  source := 1614211
  destination := 44337
  witness := ⟨#[5, 0, 2, 6, 1, 3, 4], #[1, 4, 2, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4585 in the degree row witness data. -/
noncomputable def m4585 : CheckedMaskMove where
  level := 5
  source := 1614227
  destination := 44466
  witness := ⟨#[2, 3, 5, 4, 1, 0, 6], #[5, 4, 0, 1, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4586 in the degree row witness data. -/
noncomputable def m4586 : CheckedMaskMove where
  level := 5
  source := 1614227
  destination := 44466
  witness := ⟨#[3, 2, 4, 5, 0, 1, 6], #[4, 5, 1, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4587 in the degree row witness data. -/
noncomputable def m4587 : CheckedMaskMove where
  level := 5
  source := 1614243
  destination := 48692
  witness := ⟨#[0, 3, 6, 4, 2, 1, 5], #[0, 5, 4, 1, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4588 in the degree row witness data. -/
noncomputable def m4588 : CheckedMaskMove where
  level := 5
  source := 1672843
  destination := 48052
  witness := ⟨#[0, 3, 6, 1, 5, 4, 2], #[0, 3, 6, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4589 in the degree row witness data. -/
noncomputable def m4589 : CheckedMaskMove where
  level := 5
  source := 1672843
  destination := 48052
  witness := ⟨#[0, 3, 6, 2, 5, 4, 1], #[0, 6, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4590 in the degree row witness data. -/
noncomputable def m4590 : CheckedMaskMove where
  level := 5
  source := 1673091
  destination := 58935
  witness := ⟨#[3, 0, 4, 1, 6, 5, 2], #[1, 3, 6, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4591 in the degree row witness data. -/
noncomputable def m4591 : CheckedMaskMove where
  level := 5
  source := 1673091
  destination := 58935
  witness := ⟨#[3, 0, 4, 5, 1, 2, 6], #[1, 4, 5, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4592 in the degree row witness data. -/
noncomputable def m4592 : CheckedMaskMove where
  level := 5
  source := 1673091
  destination := 58935
  witness := ⟨#[3, 0, 4, 5, 2, 1, 6], #[1, 5, 4, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4593 in the degree row witness data. -/
noncomputable def m4593 : CheckedMaskMove where
  level := 5
  source := 1673091
  destination := 58935
  witness := ⟨#[3, 0, 4, 6, 2, 1, 5], #[1, 5, 4, 0, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4594 in the degree row witness data. -/
noncomputable def m4594 : CheckedMaskMove where
  level := 5
  source := 1679499
  destination := 44404
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4595 in the degree row witness data. -/
noncomputable def m4595 : CheckedMaskMove where
  level := 5
  source := 1679499
  destination := 44404
  witness := ⟨#[1, 4, 6, 3, 2, 0, 5], #[5, 0, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4596 in the degree row witness data. -/
noncomputable def m4596 : CheckedMaskMove where
  level := 5
  source := 1679515
  destination := 44405
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4597 in the degree row witness data. -/
noncomputable def m4597 : CheckedMaskMove where
  level := 5
  source := 1679515
  destination := 44405
  witness := ⟨#[1, 4, 6, 3, 2, 0, 5], #[5, 0, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4598 in the degree row witness data. -/
noncomputable def m4598 : CheckedMaskMove where
  level := 5
  source := 1679531
  destination := 44412
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4599 in the degree row witness data. -/
noncomputable def m4599 : CheckedMaskMove where
  level := 5
  source := 1679747
  destination := 44472
  witness := ⟨#[2, 3, 5, 4, 1, 0, 6], #[5, 4, 0, 1, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4600 in the degree row witness data. -/
noncomputable def m4600 : CheckedMaskMove where
  level := 5
  source := 1679763
  destination := 44474
  witness := ⟨#[2, 3, 5, 4, 1, 0, 6], #[5, 4, 0, 1, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4601 in the degree row witness data. -/
noncomputable def m4601 : CheckedMaskMove where
  level := 5
  source := 1679779
  destination := 48824
  witness := ⟨#[0, 4, 6, 3, 2, 1, 5], #[0, 5, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4602 in the degree row witness data. -/
noncomputable def m4602 : CheckedMaskMove where
  level := 5
  source := 1738379
  destination := 44010
  witness := ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4603 in the degree row witness data. -/
noncomputable def m4603 : CheckedMaskMove where
  level := 5
  source := 1738627
  destination := 42415
  witness := ⟨#[2, 0, 5, 3, 4, 6, 1], #[1, 6, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4604 in the degree row witness data. -/
noncomputable def m4604 : CheckedMaskMove where
  level := 5
  source := 1745035
  destination := 44472
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4605 in the degree row witness data. -/
noncomputable def m4605 : CheckedMaskMove where
  level := 5
  source := 1745051
  destination := 44474
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4606 in the degree row witness data. -/
noncomputable def m4606 : CheckedMaskMove where
  level := 5
  source := 1745067
  destination := 44476
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4607 in the degree row witness data. -/
noncomputable def m4607 : CheckedMaskMove where
  level := 5
  source := 1745283
  destination := 48560
  witness := ⟨#[5, 2, 0, 3, 4, 6, 1], #[2, 6, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4608 in the degree row witness data. -/
noncomputable def m4608 : CheckedMaskMove where
  level := 5
  source := 1745283
  destination := 48560
  witness := ⟨#[6, 1, 0, 3, 4, 5, 2], #[2, 1, 6, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4609 in the degree row witness data. -/
noncomputable def m4609 : CheckedMaskMove where
  level := 5
  source := 1745299
  destination := 113969
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4610 in the degree row witness data. -/
noncomputable def m4610 : CheckedMaskMove where
  level := 5
  source := 1745299
  destination := 113969
  witness := ⟨#[1, 4, 6, 2, 3, 0, 5], #[5, 0, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4611 in the degree row witness data. -/
noncomputable def m4611 : CheckedMaskMove where
  level := 5
  source := 1745315
  destination := 48700
  witness := ⟨#[5, 2, 1, 3, 4, 6, 0], #[6, 2, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4612 in the degree row witness data. -/
noncomputable def m4612 : CheckedMaskMove where
  level := 5
  source := 1803915
  destination := 48116
  witness := ⟨#[0, 3, 6, 1, 5, 4, 2], #[0, 3, 6, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4613 in the degree row witness data. -/
noncomputable def m4613 : CheckedMaskMove where
  level := 5
  source := 1803915
  destination := 48116
  witness := ⟨#[0, 3, 6, 2, 5, 4, 1], #[0, 6, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4614 in the degree row witness data. -/
noncomputable def m4614 : CheckedMaskMove where
  level := 5
  source := 1804163
  destination := 58999
  witness := ⟨#[3, 0, 4, 1, 5, 6, 2], #[1, 3, 6, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4615 in the degree row witness data. -/
noncomputable def m4615 : CheckedMaskMove where
  level := 5
  source := 1804163
  destination := 58999
  witness := ⟨#[3, 0, 4, 1, 6, 5, 2], #[1, 3, 6, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4616 in the degree row witness data. -/
noncomputable def m4616 : CheckedMaskMove where
  level := 5
  source := 1804163
  destination := 58999
  witness := ⟨#[3, 0, 4, 2, 6, 5, 1], #[1, 6, 3, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4617 in the degree row witness data. -/
noncomputable def m4617 : CheckedMaskMove where
  level := 5
  source := 1810571
  destination := 44536
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4618 in the degree row witness data. -/
noncomputable def m4618 : CheckedMaskMove where
  level := 5
  source := 1810587
  destination := 44538
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4619 in the degree row witness data. -/
noncomputable def m4619 : CheckedMaskMove where
  level := 5
  source := 1810603
  destination := 44540
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4620 in the degree row witness data. -/
noncomputable def m4620 : CheckedMaskMove where
  level := 5
  source := 1810819
  destination := 113970
  witness := ⟨#[1, 4, 6, 2, 3, 0, 5], #[5, 0, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4621 in the degree row witness data. -/
noncomputable def m4621 : CheckedMaskMove where
  level := 5
  source := 1810819
  destination := 113970
  witness := ⟨#[6, 0, 1, 2, 5, 4, 3], #[1, 2, 3, 6, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4622 in the degree row witness data. -/
noncomputable def m4622 : CheckedMaskMove where
  level := 5
  source := 1810835
  destination := 113971
  witness := ⟨#[1, 4, 6, 2, 3, 0, 5], #[5, 0, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4623 in the degree row witness data. -/
noncomputable def m4623 : CheckedMaskMove where
  level := 5
  source := 1810851
  destination := 114040
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4624 in the degree row witness data. -/
noncomputable def m4624 : CheckedMaskMove where
  level := 5
  source := 1869451
  destination := 42478
  witness := ⟨#[2, 0, 5, 6, 1, 3, 4], #[1, 4, 0, 5, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4625 in the degree row witness data. -/
noncomputable def m4625 : CheckedMaskMove where
  level := 5
  source := 1869451
  destination := 42478
  witness := ⟨#[2, 1, 5, 6, 0, 3, 4], #[4, 1, 0, 5, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4626 in the degree row witness data. -/
noncomputable def m4626 : CheckedMaskMove where
  level := 5
  source := 1869699
  destination := 42415
  witness := ⟨#[2, 0, 5, 6, 1, 3, 4], #[1, 4, 0, 5, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4627 in the degree row witness data. -/
noncomputable def m4627 : CheckedMaskMove where
  level := 5
  source := 1876107
  destination := 44341
  witness := ⟨#[3, 2, 4, 5, 0, 1, 6], #[4, 5, 1, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4628 in the degree row witness data. -/
noncomputable def m4628 : CheckedMaskMove where
  level := 5
  source := 1876123
  destination := 44403
  witness := ⟨#[1, 4, 6, 3, 2, 0, 5], #[5, 0, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4629 in the degree row witness data. -/
noncomputable def m4629 : CheckedMaskMove where
  level := 5
  source := 1876123
  destination := 44403
  witness := ⟨#[2, 3, 5, 4, 1, 0, 6], #[5, 4, 0, 1, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4630 in the degree row witness data. -/
noncomputable def m4630 : CheckedMaskMove where
  level := 5
  source := 1876139
  destination := 44476
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4631 in the degree row witness data. -/
noncomputable def m4631 : CheckedMaskMove where
  level := 5
  source := 1876355
  destination := 44339
  witness := ⟨#[3, 2, 4, 5, 0, 1, 6], #[4, 5, 1, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4632 in the degree row witness data. -/
noncomputable def m4632 : CheckedMaskMove where
  level := 5
  source := 1876355
  destination := 44339
  witness := ⟨#[4, 1, 3, 6, 0, 2, 5], #[4, 1, 5, 2, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4633 in the degree row witness data. -/
noncomputable def m4633 : CheckedMaskMove where
  level := 5
  source := 1876371
  destination := 44467
  witness := ⟨#[2, 3, 5, 4, 1, 0, 6], #[5, 4, 0, 1, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4634 in the degree row witness data. -/
noncomputable def m4634 : CheckedMaskMove where
  level := 5
  source := 1876371
  destination := 44467
  witness := ⟨#[3, 2, 4, 5, 0, 1, 6], #[4, 5, 1, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4635 in the degree row witness data. -/
noncomputable def m4635 : CheckedMaskMove where
  level := 5
  source := 1876387
  destination := 48756
  witness := ⟨#[0, 3, 6, 4, 2, 1, 5], #[0, 5, 4, 1, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4636 in the degree row witness data. -/
noncomputable def m4636 : CheckedMaskMove where
  level := 5
  source := 1934987
  destination := 59126
  witness := ⟨#[3, 0, 4, 5, 1, 2, 6], #[1, 4, 5, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4637 in the degree row witness data. -/
noncomputable def m4637 : CheckedMaskMove where
  level := 5
  source := 1934987
  destination := 59126
  witness := ⟨#[3, 1, 4, 5, 0, 2, 6], #[4, 1, 5, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4638 in the degree row witness data. -/
noncomputable def m4638 : CheckedMaskMove where
  level := 5
  source := 1935235
  destination := 58999
  witness := ⟨#[3, 0, 4, 5, 1, 2, 6], #[1, 4, 5, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4639 in the degree row witness data. -/
noncomputable def m4639 : CheckedMaskMove where
  level := 5
  source := 1935235
  destination := 58999
  witness := ⟨#[3, 0, 4, 5, 2, 1, 6], #[1, 5, 4, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4640 in the degree row witness data. -/
noncomputable def m4640 : CheckedMaskMove where
  level := 5
  source := 1935235
  destination := 58999
  witness := ⟨#[3, 0, 4, 6, 2, 1, 5], #[1, 5, 4, 0, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4641 in the degree row witness data. -/
noncomputable def m4641 : CheckedMaskMove where
  level := 5
  source := 1941643
  destination := 44406
  witness := ⟨#[1, 4, 6, 3, 2, 0, 5], #[5, 0, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4642 in the degree row witness data. -/
noncomputable def m4642 : CheckedMaskMove where
  level := 5
  source := 1941659
  destination := 44407
  witness := ⟨#[1, 4, 6, 3, 2, 0, 5], #[5, 0, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4643 in the degree row witness data. -/
noncomputable def m4643 : CheckedMaskMove where
  level := 5
  source := 1941675
  destination := 44540
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4644 in the degree row witness data. -/
noncomputable def m4644 : CheckedMaskMove where
  level := 5
  source := 1941891
  destination := 44473
  witness := ⟨#[2, 3, 5, 4, 1, 0, 6], #[5, 4, 0, 1, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4645 in the degree row witness data. -/
noncomputable def m4645 : CheckedMaskMove where
  level := 5
  source := 1941907
  destination := 44475
  witness := ⟨#[2, 3, 5, 4, 1, 0, 6], #[5, 4, 0, 1, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4646 in the degree row witness data. -/
noncomputable def m4646 : CheckedMaskMove where
  level := 5
  source := 1941923
  destination := 48826
  witness := ⟨#[1, 3, 6, 4, 2, 0, 5], #[5, 0, 4, 1, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4647 in the degree row witness data. -/
noncomputable def m4647 : CheckedMaskMove where
  level := 5
  source := 2000523
  destination := 59126
  witness := ⟨#[3, 0, 4, 5, 1, 6, 2], #[1, 4, 6, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4648 in the degree row witness data. -/
noncomputable def m4648 : CheckedMaskMove where
  level := 5
  source := 2000523
  destination := 59126
  witness := ⟨#[3, 0, 4, 6, 1, 5, 2], #[1, 4, 6, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4649 in the degree row witness data. -/
noncomputable def m4649 : CheckedMaskMove where
  level := 5
  source := 2000523
  destination := 59126
  witness := ⟨#[3, 1, 4, 5, 0, 6, 2], #[4, 1, 6, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4650 in the degree row witness data. -/
noncomputable def m4650 : CheckedMaskMove where
  level := 5
  source := 2000771
  destination := 58999
  witness := ⟨#[3, 0, 4, 5, 1, 6, 2], #[1, 4, 6, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4651 in the degree row witness data. -/
noncomputable def m4651 : CheckedMaskMove where
  level := 5
  source := 2000771
  destination := 58999
  witness := ⟨#[3, 0, 4, 5, 2, 6, 1], #[1, 6, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4652 in the degree row witness data. -/
noncomputable def m4652 : CheckedMaskMove where
  level := 5
  source := 2000771
  destination := 58999
  witness := ⟨#[3, 0, 4, 6, 1, 5, 2], #[1, 4, 6, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4653 in the degree row witness data. -/
noncomputable def m4653 : CheckedMaskMove where
  level := 5
  source := 2000771
  destination := 58999
  witness := ⟨#[3, 0, 4, 6, 2, 5, 1], #[1, 6, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4654 in the degree row witness data. -/
noncomputable def m4654 : CheckedMaskMove where
  level := 5
  source := 2007179
  destination := 48564
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4655 in the degree row witness data. -/
noncomputable def m4655 : CheckedMaskMove where
  level := 5
  source := 2007179
  destination := 48564
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4656 in the degree row witness data. -/
noncomputable def m4656 : CheckedMaskMove where
  level := 5
  source := 2007195
  destination := 48565
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4657 in the degree row witness data. -/
noncomputable def m4657 : CheckedMaskMove where
  level := 5
  source := 2007211
  destination := 48572
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4658 in the degree row witness data. -/
noncomputable def m4658 : CheckedMaskMove where
  level := 5
  source := 2007427
  destination := 113970
  witness := ⟨#[1, 4, 6, 3, 2, 0, 5], #[5, 0, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4659 in the degree row witness data. -/
noncomputable def m4659 : CheckedMaskMove where
  level := 5
  source := 2007427
  destination := 113970
  witness := ⟨#[6, 0, 1, 5, 2, 4, 3], #[1, 2, 4, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4660 in the degree row witness data. -/
noncomputable def m4660 : CheckedMaskMove where
  level := 5
  source := 2007443
  destination := 113971
  witness := ⟨#[1, 4, 6, 3, 2, 0, 5], #[5, 0, 4, 3, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4661 in the degree row witness data. -/
noncomputable def m4661 : CheckedMaskMove where
  level := 5
  source := 2007459
  destination := 114040
  witness := ⟨#[0, 5, 6, 3, 2, 1, 4], #[0, 5, 4, 3, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4662 in the degree row witness data. -/
noncomputable def m4662 : CheckedMaskMove where
  level := 5
  source := 2066059
  destination := 113656
  witness := ⟨#[0, 4, 6, 1, 5, 2, 3], #[0, 3, 5, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4663 in the degree row witness data. -/
noncomputable def m4663 : CheckedMaskMove where
  level := 5
  source := 2066059
  destination := 113656
  witness := ⟨#[0, 5, 6, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4664 in the degree row witness data. -/
noncomputable def m4664 : CheckedMaskMove where
  level := 5
  source := 2066059
  destination := 113656
  witness := ⟨#[0, 5, 6, 3, 4, 2, 1], #[0, 6, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4665 in the degree row witness data. -/
noncomputable def m4665 : CheckedMaskMove where
  level := 5
  source := 2066307
  destination := 375777
  witness := ⟨#[0, 1, 6, 2, 3, 4, 5], #[0, 1, 3, 4, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4666 in the degree row witness data. -/
noncomputable def m4666 : CheckedMaskMove where
  level := 5
  source := 2066307
  destination := 375777
  witness := ⟨#[0, 1, 6, 2, 4, 3, 5], #[0, 1, 3, 5, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4667 in the degree row witness data. -/
noncomputable def m4667 : CheckedMaskMove where
  level := 5
  source := 2066307
  destination := 375777
  witness := ⟨#[0, 1, 6, 2, 5, 4, 3], #[0, 1, 3, 6, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4668 in the degree row witness data. -/
noncomputable def m4668 : CheckedMaskMove where
  level := 5
  source := 2066307
  destination := 375777
  witness := ⟨#[0, 1, 6, 3, 4, 2, 5], #[0, 1, 5, 3, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4669 in the degree row witness data. -/
noncomputable def m4669 : CheckedMaskMove where
  level := 5
  source := 2066307
  destination := 375777
  witness := ⟨#[0, 1, 6, 4, 5, 2, 3], #[0, 1, 5, 6, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4670 in the degree row witness data. -/
noncomputable def m4670 : CheckedMaskMove where
  level := 5
  source := 2072715
  destination := 48628
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4671 in the degree row witness data. -/
noncomputable def m4671 : CheckedMaskMove where
  level := 5
  source := 2072715
  destination := 48628
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4672 in the degree row witness data. -/
noncomputable def m4672 : CheckedMaskMove where
  level := 5
  source := 2072731
  destination := 48629
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4673 in the degree row witness data. -/
noncomputable def m4673 : CheckedMaskMove where
  level := 5
  source := 2072747
  destination := 48636
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4674 in the degree row witness data. -/
noncomputable def m4674 : CheckedMaskMove where
  level := 5
  source := 2072963
  destination := 113974
  witness := ⟨#[1, 4, 6, 2, 3, 0, 5], #[5, 0, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4675 in the degree row witness data. -/
noncomputable def m4675 : CheckedMaskMove where
  level := 5
  source := 2072979
  destination := 113975
  witness := ⟨#[1, 4, 6, 2, 3, 0, 5], #[5, 0, 3, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4676 in the degree row witness data. -/
noncomputable def m4676 : CheckedMaskMove where
  level := 5
  source := 2072995
  destination := 114168
  witness := ⟨#[0, 5, 6, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4677 in the degree row witness data. -/
noncomputable def m4677 : CheckedMaskMove where
  level := 4
  source := 6659
  destination := 659
  witness := ⟨#[1, 4, 0, 2, 3, 5], #[2, 0, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4678 in the degree row witness data. -/
noncomputable def m4678 : CheckedMaskMove where
  level := 4
  source := 6675
  destination := 694
  witness := ⟨#[0, 5, 2, 1, 4, 3], #[0, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4679 in the degree row witness data. -/
noncomputable def m4679 : CheckedMaskMove where
  level := 4
  source := 14851
  destination := 694
  witness := ⟨#[1, 4, 2, 0, 5, 3], #[3, 0, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4680 in the degree row witness data. -/
noncomputable def m4680 : CheckedMaskMove where
  level := 4
  source := 14867
  destination := 758
  witness := ⟨#[0, 5, 2, 1, 4, 3], #[0, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4681 in the degree row witness data. -/
noncomputable def m4681 : CheckedMaskMove where
  level := 4
  source := 14867
  destination := 758
  witness := ⟨#[0, 5, 3, 1, 4, 2], #[0, 3, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4682 in the degree row witness data. -/
noncomputable def m4682 : CheckedMaskMove where
  level := 4
  source := 14867
  destination := 758
  witness := ⟨#[1, 4, 2, 0, 5, 3], #[3, 0, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4683 in the degree row witness data. -/
noncomputable def m4683 : CheckedMaskMove where
  level := 4
  source := 23043
  destination := 922
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4684 in the degree row witness data. -/
noncomputable def m4684 : CheckedMaskMove where
  level := 4
  source := 23043
  destination := 922
  witness := ⟨#[2, 3, 0, 5, 1, 4], #[2, 4, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4685 in the degree row witness data. -/
noncomputable def m4685 : CheckedMaskMove where
  level := 4
  source := 23059
  destination := 1749
  witness := ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4686 in the degree row witness data. -/
noncomputable def m4686 : CheckedMaskMove where
  level := 4
  source := 23059
  destination := 1749
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4687 in the degree row witness data. -/
noncomputable def m4687 : CheckedMaskMove where
  level := 4
  source := 26131
  destination := 954
  witness := ⟨#[2, 3, 0, 5, 4, 1], #[2, 5, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4688 in the degree row witness data. -/
noncomputable def m4688 : CheckedMaskMove where
  level := 4
  source := 30227
  destination := 1788
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4689 in the degree row witness data. -/
noncomputable def m4689 : CheckedMaskMove where
  level := 4
  source := 31235
  destination := 1780
  witness := ⟨#[0, 5, 3, 1, 4, 2], #[0, 3, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4690 in the degree row witness data. -/
noncomputable def m4690 : CheckedMaskMove where
  level := 4
  source := 31235
  destination := 1780
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4691 in the degree row witness data. -/
noncomputable def m4691 : CheckedMaskMove where
  level := 4
  source := 31251
  destination := 1781
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4692 in the degree row witness data. -/
noncomputable def m4692 : CheckedMaskMove where
  level := 5
  source := 1091587
  destination := 6820
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4693 in the degree row witness data. -/
noncomputable def m4693 : CheckedMaskMove where
  level := 5
  source := 1091587
  destination := 6820
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4694 in the degree row witness data. -/
noncomputable def m4694 : CheckedMaskMove where
  level := 5
  source := 1091587
  destination := 6820
  witness := ⟨#[1, 5, 3, 2, 4, 0, 6], #[5, 0, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4695 in the degree row witness data. -/
noncomputable def m4695 : CheckedMaskMove where
  level := 5
  source := 1091587
  destination := 6820
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4696 in the degree row witness data. -/
noncomputable def m4696 : CheckedMaskMove where
  level := 5
  source := 1091587
  destination := 6820
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4697 in the degree row witness data. -/
noncomputable def m4697 : CheckedMaskMove where
  level := 5
  source := 1091603
  destination := 6821
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4698 in the degree row witness data. -/
noncomputable def m4698 : CheckedMaskMove where
  level := 5
  source := 1091603
  destination := 6821
  witness := ⟨#[1, 5, 3, 2, 4, 0, 6], #[5, 0, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4699 in the degree row witness data. -/
noncomputable def m4699 : CheckedMaskMove where
  level := 5
  source := 1091619
  destination := 6828
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4700 in the degree row witness data. -/
noncomputable def m4700 : CheckedMaskMove where
  level := 5
  source := 1157123
  destination := 6821
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4701 in the degree row witness data. -/
noncomputable def m4701 : CheckedMaskMove where
  level := 5
  source := 1157123
  destination := 6821
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4702 in the degree row witness data. -/
noncomputable def m4702 : CheckedMaskMove where
  level := 5
  source := 1157139
  destination := 6823
  witness := ⟨#[1, 5, 3, 2, 4, 0, 6], #[5, 0, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4703 in the degree row witness data. -/
noncomputable def m4703 : CheckedMaskMove where
  level := 5
  source := 1157139
  destination := 6823
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4704 in the degree row witness data. -/
noncomputable def m4704 : CheckedMaskMove where
  level := 5
  source := 1157155
  destination := 6892
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4705 in the degree row witness data. -/
noncomputable def m4705 : CheckedMaskMove where
  level := 5
  source := 1222659
  destination := 6828
  witness := ⟨#[1, 5, 3, 0, 6, 2, 4], #[3, 0, 5, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4706 in the degree row witness data. -/
noncomputable def m4706 : CheckedMaskMove where
  level := 5
  source := 1222675
  destination := 6892
  witness := ⟨#[1, 5, 3, 0, 6, 2, 4], #[3, 0, 5, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4707 in the degree row witness data. -/
noncomputable def m4707 : CheckedMaskMove where
  level := 5
  source := 1222691
  destination := 7084
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4708 in the degree row witness data. -/
noncomputable def m4708 : CheckedMaskMove where
  level := 5
  source := 1222691
  destination := 7084
  witness := ⟨#[1, 5, 3, 0, 6, 2, 4], #[3, 0, 5, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4709 in the degree row witness data. -/
noncomputable def m4709 : CheckedMaskMove where
  level := 5
  source := 1288195
  destination := 6830
  witness := ⟨#[1, 5, 3, 0, 6, 2, 4], #[3, 0, 5, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4710 in the degree row witness data. -/
noncomputable def m4710 : CheckedMaskMove where
  level := 5
  source := 1288211
  destination := 6894
  witness := ⟨#[1, 5, 3, 0, 6, 2, 4], #[3, 0, 5, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4711 in the degree row witness data. -/
noncomputable def m4711 : CheckedMaskMove where
  level := 5
  source := 1288227
  destination := 7086
  witness := ⟨#[1, 5, 3, 0, 6, 2, 4], #[3, 0, 5, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4712 in the degree row witness data. -/
noncomputable def m4712 : CheckedMaskMove where
  level := 5
  source := 1353731
  destination := 6828
  witness := ⟨#[1, 5, 3, 2, 4, 0, 6], #[5, 0, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4713 in the degree row witness data. -/
noncomputable def m4713 : CheckedMaskMove where
  level := 5
  source := 1353747
  destination := 6829
  witness := ⟨#[1, 5, 3, 2, 4, 0, 6], #[5, 0, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4714 in the degree row witness data. -/
noncomputable def m4714 : CheckedMaskMove where
  level := 5
  source := 1353763
  destination := 7092
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4715 in the degree row witness data. -/
noncomputable def m4715 : CheckedMaskMove where
  level := 5
  source := 1419267
  destination := 6830
  witness := ⟨#[1, 5, 3, 2, 4, 0, 6], #[5, 0, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4716 in the degree row witness data. -/
noncomputable def m4716 : CheckedMaskMove where
  level := 5
  source := 1419283
  destination := 6831
  witness := ⟨#[1, 5, 3, 2, 4, 0, 6], #[5, 0, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4717 in the degree row witness data. -/
noncomputable def m4717 : CheckedMaskMove where
  level := 5
  source := 1419299
  destination := 7156
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4718 in the degree row witness data. -/
noncomputable def m4718 : CheckedMaskMove where
  level := 5
  source := 1484803
  destination := 7860
  witness := ⟨#[2, 4, 3, 0, 5, 1, 6], #[3, 5, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4719 in the degree row witness data. -/
noncomputable def m4719 : CheckedMaskMove where
  level := 5
  source := 1484803
  destination := 7860
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4720 in the degree row witness data. -/
noncomputable def m4720 : CheckedMaskMove where
  level := 5
  source := 1484803
  destination := 7860
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4721 in the degree row witness data. -/
noncomputable def m4721 : CheckedMaskMove where
  level := 5
  source := 1484803
  destination := 7860
  witness := ⟨#[2, 4, 3, 1, 6, 0, 5], #[5, 3, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4722 in the degree row witness data. -/
noncomputable def m4722 : CheckedMaskMove where
  level := 5
  source := 1484819
  destination := 7862
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4723 in the degree row witness data. -/
noncomputable def m4723 : CheckedMaskMove where
  level := 5
  source := 1484819
  destination := 7862
  witness := ⟨#[2, 4, 3, 1, 6, 0, 5], #[5, 3, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4724 in the degree row witness data. -/
noncomputable def m4724 : CheckedMaskMove where
  level := 5
  source := 1484835
  destination := 15276
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4725 in the degree row witness data. -/
noncomputable def m4725 : CheckedMaskMove where
  level := 5
  source := 1550339
  destination := 7861
  witness := ⟨#[2, 4, 3, 0, 5, 1, 6], #[3, 5, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4726 in the degree row witness data. -/
noncomputable def m4726 : CheckedMaskMove where
  level := 5
  source := 1550339
  destination := 7861
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4727 in the degree row witness data. -/
noncomputable def m4727 : CheckedMaskMove where
  level := 5
  source := 1550339
  destination := 7861
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4728 in the degree row witness data. -/
noncomputable def m4728 : CheckedMaskMove where
  level := 5
  source := 1550339
  destination := 7861
  witness := ⟨#[2, 4, 3, 1, 6, 0, 5], #[5, 3, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4729 in the degree row witness data. -/
noncomputable def m4729 : CheckedMaskMove where
  level := 5
  source := 1550355
  destination := 7863
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4730 in the degree row witness data. -/
noncomputable def m4730 : CheckedMaskMove where
  level := 5
  source := 1550355
  destination := 7863
  witness := ⟨#[2, 4, 3, 1, 6, 0, 5], #[5, 3, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4731 in the degree row witness data. -/
noncomputable def m4731 : CheckedMaskMove where
  level := 5
  source := 1550371
  destination := 15340
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4732 in the degree row witness data. -/
noncomputable def m4732 : CheckedMaskMove where
  level := 5
  source := 1615875
  destination := 42100
  witness := ⟨#[3, 4, 0, 5, 2, 6, 1], #[2, 6, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4733 in the degree row witness data. -/
noncomputable def m4733 : CheckedMaskMove where
  level := 5
  source := 1615875
  destination := 42100
  witness := ⟨#[3, 4, 0, 6, 1, 5, 2], #[2, 4, 6, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4734 in the degree row witness data. -/
noncomputable def m4734 : CheckedMaskMove where
  level := 5
  source := 1615891
  destination := 43814
  witness := ⟨#[0, 6, 2, 5, 1, 3, 4], #[0, 4, 2, 5, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4735 in the degree row witness data. -/
noncomputable def m4735 : CheckedMaskMove where
  level := 5
  source := 1615891
  destination := 43814
  witness := ⟨#[0, 6, 3, 4, 1, 2, 5], #[0, 4, 5, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4736 in the degree row witness data. -/
noncomputable def m4736 : CheckedMaskMove where
  level := 5
  source := 1615907
  destination := 42218
  witness := ⟨#[2, 5, 0, 4, 3, 6, 1], #[2, 6, 0, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4737 in the degree row witness data. -/
noncomputable def m4737 : CheckedMaskMove where
  level := 5
  source := 1681411
  destination := 43888
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4738 in the degree row witness data. -/
noncomputable def m4738 : CheckedMaskMove where
  level := 5
  source := 1681411
  destination := 43888
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4739 in the degree row witness data. -/
noncomputable def m4739 : CheckedMaskMove where
  level := 5
  source := 1681427
  destination := 43889
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4740 in the degree row witness data. -/
noncomputable def m4740 : CheckedMaskMove where
  level := 5
  source := 1681443
  destination := 43892
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4741 in the degree row witness data. -/
noncomputable def m4741 : CheckedMaskMove where
  level := 5
  source := 1746947
  destination := 42220
  witness := ⟨#[2, 5, 1, 3, 4, 6, 0], #[6, 2, 0, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4742 in the degree row witness data. -/
noncomputable def m4742 : CheckedMaskMove where
  level := 5
  source := 1746963
  destination := 43884
  witness := ⟨#[0, 6, 3, 2, 5, 4, 1], #[0, 6, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4743 in the degree row witness data. -/
noncomputable def m4743 : CheckedMaskMove where
  level := 5
  source := 1746963
  destination := 43884
  witness := ⟨#[0, 6, 4, 1, 5, 3, 2], #[0, 3, 6, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4744 in the degree row witness data. -/
noncomputable def m4744 : CheckedMaskMove where
  level := 5
  source := 1746979
  destination := 42222
  witness := ⟨#[2, 5, 1, 3, 4, 6, 0], #[6, 2, 0, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4745 in the degree row witness data. -/
noncomputable def m4745 : CheckedMaskMove where
  level := 5
  source := 1812483
  destination := 44008
  witness := ⟨#[0, 6, 4, 1, 5, 3, 2], #[0, 3, 6, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4746 in the degree row witness data. -/
noncomputable def m4746 : CheckedMaskMove where
  level := 5
  source := 1812499
  destination := 44012
  witness := ⟨#[0, 6, 4, 1, 5, 3, 2], #[0, 3, 6, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4747 in the degree row witness data. -/
noncomputable def m4747 : CheckedMaskMove where
  level := 5
  source := 1812515
  destination := 44010
  witness := ⟨#[0, 6, 4, 1, 5, 3, 2], #[0, 3, 6, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4748 in the degree row witness data. -/
noncomputable def m4748 : CheckedMaskMove where
  level := 5
  source := 1878019
  destination := 42220
  witness := ⟨#[2, 5, 1, 6, 0, 3, 4], #[4, 2, 0, 5, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4749 in the degree row witness data. -/
noncomputable def m4749 : CheckedMaskMove where
  level := 5
  source := 1878035
  destination := 43878
  witness := ⟨#[0, 6, 3, 4, 1, 2, 5], #[0, 4, 5, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4750 in the degree row witness data. -/
noncomputable def m4750 : CheckedMaskMove where
  level := 5
  source := 1878051
  destination := 43892
  witness := ⟨#[0, 6, 3, 4, 1, 2, 5], #[0, 4, 5, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4751 in the degree row witness data. -/
noncomputable def m4751 : CheckedMaskMove where
  level := 5
  source := 1943555
  destination := 44008
  witness := ⟨#[0, 6, 4, 3, 2, 1, 5], #[0, 5, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4752 in the degree row witness data. -/
noncomputable def m4752 : CheckedMaskMove where
  level := 5
  source := 1943571
  destination := 44009
  witness := ⟨#[0, 6, 4, 3, 2, 1, 5], #[0, 5, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4753 in the degree row witness data. -/
noncomputable def m4753 : CheckedMaskMove where
  level := 5
  source := 1943587
  destination := 44024
  witness := ⟨#[0, 6, 4, 3, 2, 1, 5], #[0, 5, 4, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4754 in the degree row witness data. -/
noncomputable def m4754 : CheckedMaskMove where
  level := 5
  source := 1943587
  destination := 44024
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4755 in the degree row witness data. -/
noncomputable def m4755 : CheckedMaskMove where
  level := 5
  source := 2009091
  destination := 48048
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4756 in the degree row witness data. -/
noncomputable def m4756 : CheckedMaskMove where
  level := 5
  source := 2009091
  destination := 48048
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4757 in the degree row witness data. -/
noncomputable def m4757 : CheckedMaskMove where
  level := 5
  source := 2009091
  destination := 48048
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4758 in the degree row witness data. -/
noncomputable def m4758 : CheckedMaskMove where
  level := 5
  source := 2009107
  destination := 48049
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4759 in the degree row witness data. -/
noncomputable def m4759 : CheckedMaskMove where
  level := 5
  source := 2009107
  destination := 48049
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4760 in the degree row witness data. -/
noncomputable def m4760 : CheckedMaskMove where
  level := 5
  source := 2009123
  destination := 48052
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4761 in the degree row witness data. -/
noncomputable def m4761 : CheckedMaskMove where
  level := 5
  source := 2074627
  destination := 48112
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4762 in the degree row witness data. -/
noncomputable def m4762 : CheckedMaskMove where
  level := 5
  source := 2074627
  destination := 48112
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4763 in the degree row witness data. -/
noncomputable def m4763 : CheckedMaskMove where
  level := 5
  source := 2074627
  destination := 48112
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4764 in the degree row witness data. -/
noncomputable def m4764 : CheckedMaskMove where
  level := 5
  source := 2074643
  destination := 48113
  witness := ⟨#[0, 6, 5, 2, 3, 1, 4], #[0, 5, 3, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4765 in the degree row witness data. -/
noncomputable def m4765 : CheckedMaskMove where
  level := 5
  source := 2074643
  destination := 48113
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4766 in the degree row witness data. -/
noncomputable def m4766 : CheckedMaskMove where
  level := 5
  source := 2074659
  destination := 48116
  witness := ⟨#[0, 6, 5, 1, 4, 2, 3], #[0, 3, 5, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4767 in the degree row witness data. -/
noncomputable def m4767 : CheckedMaskMove where
  level := 4
  source := 6679
  destination := 695
  witness := ⟨#[0, 5, 2, 1, 4, 3], #[0, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4768 in the degree row witness data. -/
noncomputable def m4768 : CheckedMaskMove where
  level := 4
  source := 14871
  destination := 759
  witness := ⟨#[0, 5, 2, 1, 4, 3], #[0, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4769 in the degree row witness data. -/
noncomputable def m4769 : CheckedMaskMove where
  level := 4
  source := 14871
  destination := 759
  witness := ⟨#[0, 5, 3, 1, 4, 2], #[0, 3, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4770 in the degree row witness data. -/
noncomputable def m4770 : CheckedMaskMove where
  level := 4
  source := 23063
  destination := 1751
  witness := ⟨#[0, 5, 3, 1, 4, 2], #[0, 3, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4771 in the degree row witness data. -/
noncomputable def m4771 : CheckedMaskMove where
  level := 4
  source := 23063
  destination := 1751
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4772 in the degree row witness data. -/
noncomputable def m4772 : CheckedMaskMove where
  level := 4
  source := 31255
  destination := 1783
  witness := ⟨#[0, 5, 3, 1, 4, 2], #[0, 3, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4773 in the degree row witness data. -/
noncomputable def m4773 : CheckedMaskMove where
  level := 4
  source := 31255
  destination := 1783
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4774 in the degree row witness data. -/
noncomputable def m4774 : CheckedMaskMove where
  level := 5
  source := 1091607
  destination := 6823
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4775 in the degree row witness data. -/
noncomputable def m4775 : CheckedMaskMove where
  level := 5
  source := 1091607
  destination := 6823
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4776 in the degree row witness data. -/
noncomputable def m4776 : CheckedMaskMove where
  level := 5
  source := 1091623
  destination := 6829
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4777 in the degree row witness data. -/
noncomputable def m4777 : CheckedMaskMove where
  level := 5
  source := 1157143
  destination := 6887
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4778 in the degree row witness data. -/
noncomputable def m4778 : CheckedMaskMove where
  level := 5
  source := 1157143
  destination := 6887
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4779 in the degree row witness data. -/
noncomputable def m4779 : CheckedMaskMove where
  level := 5
  source := 1157143
  destination := 6887
  witness := ⟨#[1, 5, 3, 2, 4, 0, 6], #[5, 0, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4780 in the degree row witness data. -/
noncomputable def m4780 : CheckedMaskMove where
  level := 5
  source := 1157143
  destination := 6887
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4781 in the degree row witness data. -/
noncomputable def m4781 : CheckedMaskMove where
  level := 5
  source := 1157143
  destination := 6887
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4782 in the degree row witness data. -/
noncomputable def m4782 : CheckedMaskMove where
  level := 5
  source := 1157159
  destination := 6893
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4783 in the degree row witness data. -/
noncomputable def m4783 : CheckedMaskMove where
  level := 5
  source := 1222679
  destination := 6893
  witness := ⟨#[1, 5, 3, 0, 6, 2, 4], #[3, 0, 5, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4784 in the degree row witness data. -/
noncomputable def m4784 : CheckedMaskMove where
  level := 5
  source := 1222695
  destination := 7085
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4785 in the degree row witness data. -/
noncomputable def m4785 : CheckedMaskMove where
  level := 5
  source := 1222695
  destination := 7085
  witness := ⟨#[1, 5, 3, 0, 6, 2, 4], #[3, 0, 5, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4786 in the degree row witness data. -/
noncomputable def m4786 : CheckedMaskMove where
  level := 5
  source := 1288215
  destination := 6895
  witness := ⟨#[1, 5, 3, 0, 6, 2, 4], #[3, 0, 5, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4787 in the degree row witness data. -/
noncomputable def m4787 : CheckedMaskMove where
  level := 5
  source := 1288231
  destination := 7087
  witness := ⟨#[1, 5, 3, 0, 6, 2, 4], #[3, 0, 5, 2, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4788 in the degree row witness data. -/
noncomputable def m4788 : CheckedMaskMove where
  level := 5
  source := 1353751
  destination := 6893
  witness := ⟨#[1, 5, 3, 2, 4, 0, 6], #[5, 0, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4789 in the degree row witness data. -/
noncomputable def m4789 : CheckedMaskMove where
  level := 5
  source := 1353767
  destination := 7094
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4790 in the degree row witness data. -/
noncomputable def m4790 : CheckedMaskMove where
  level := 5
  source := 1419287
  destination := 6895
  witness := ⟨#[1, 5, 3, 2, 4, 0, 6], #[5, 0, 3, 2, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4791 in the degree row witness data. -/
noncomputable def m4791 : CheckedMaskMove where
  level := 5
  source := 1419303
  destination := 7158
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4792 in the degree row witness data. -/
noncomputable def m4792 : CheckedMaskMove where
  level := 5
  source := 1484823
  destination := 7926
  witness := ⟨#[2, 4, 3, 0, 5, 1, 6], #[3, 5, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4793 in the degree row witness data. -/
noncomputable def m4793 : CheckedMaskMove where
  level := 5
  source := 1484823
  destination := 7926
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4794 in the degree row witness data. -/
noncomputable def m4794 : CheckedMaskMove where
  level := 5
  source := 1484823
  destination := 7926
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4795 in the degree row witness data. -/
noncomputable def m4795 : CheckedMaskMove where
  level := 5
  source := 1484823
  destination := 7926
  witness := ⟨#[2, 4, 3, 1, 6, 0, 5], #[5, 3, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4796 in the degree row witness data. -/
noncomputable def m4796 : CheckedMaskMove where
  level := 5
  source := 1484839
  destination := 15277
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4797 in the degree row witness data. -/
noncomputable def m4797 : CheckedMaskMove where
  level := 5
  source := 1550359
  destination := 7927
  witness := ⟨#[2, 4, 3, 0, 5, 1, 6], #[3, 5, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4798 in the degree row witness data. -/
noncomputable def m4798 : CheckedMaskMove where
  level := 5
  source := 1550359
  destination := 7927
  witness := ⟨#[2, 4, 3, 0, 6, 1, 5], #[3, 5, 0, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4799 in the degree row witness data. -/
noncomputable def m4799 : CheckedMaskMove where
  level := 5
  source := 1550359
  destination := 7927
  witness := ⟨#[2, 4, 3, 1, 5, 0, 6], #[5, 3, 0, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end
