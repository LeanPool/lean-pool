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

/- ENReplay.RowMoves000325.P024 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 9600 in the degree row witness data. -/
noncomputable def m9600 : CheckedMaskMove where
  level := 4
  source := 31573
  destination := 1023
  witness := ⟨#[3, 2, 4, 1, 5, 0], #[5, 3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9601 in the degree row witness data. -/
noncomputable def m9601 : CheckedMaskMove where
  level := 5
  source := 1092225
  destination := 2922
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9602 in the degree row witness data. -/
noncomputable def m9602 : CheckedMaskMove where
  level := 5
  source := 1092241
  destination := 2926
  witness := ⟨#[3, 2, 4, 1, 5, 0, 6], #[5, 3, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9603 in the degree row witness data. -/
noncomputable def m9603 : CheckedMaskMove where
  level := 5
  source := 1092245
  destination := 3054
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9604 in the degree row witness data. -/
noncomputable def m9604 : CheckedMaskMove where
  level := 5
  source := 1092245
  destination := 3054
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9605 in the degree row witness data. -/
noncomputable def m9605 : CheckedMaskMove where
  level := 5
  source := 1092245
  destination := 3054
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9606 in the degree row witness data. -/
noncomputable def m9606 : CheckedMaskMove where
  level := 5
  source := 1092245
  destination := 3054
  witness := ⟨#[3, 2, 4, 1, 5, 0, 6], #[5, 3, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9607 in the degree row witness data. -/
noncomputable def m9607 : CheckedMaskMove where
  level := 5
  source := 1092257
  destination := 7092
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9608 in the degree row witness data. -/
noncomputable def m9608 : CheckedMaskMove where
  level := 5
  source := 1092261
  destination := 7094
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9609 in the degree row witness data. -/
noncomputable def m9609 : CheckedMaskMove where
  level := 5
  source := 1092265
  destination := 15796
  witness := ⟨#[0, 3, 4, 1, 6, 2, 5], #[0, 3, 5, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9610 in the degree row witness data. -/
noncomputable def m9610 : CheckedMaskMove where
  level := 5
  source := 1092265
  destination := 15796
  witness := ⟨#[0, 3, 4, 2, 5, 1, 6], #[0, 5, 3, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9611 in the degree row witness data. -/
noncomputable def m9611 : CheckedMaskMove where
  level := 5
  source := 1092265
  destination := 15796
  witness := ⟨#[1, 3, 5, 0, 6, 2, 4], #[3, 0, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9612 in the degree row witness data. -/
noncomputable def m9612 : CheckedMaskMove where
  level := 5
  source := 1092265
  destination := 15796
  witness := ⟨#[1, 3, 5, 2, 4, 0, 6], #[5, 0, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9613 in the degree row witness data. -/
noncomputable def m9613 : CheckedMaskMove where
  level := 5
  source := 1092265
  destination := 15796
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9614 in the degree row witness data. -/
noncomputable def m9614 : CheckedMaskMove where
  level := 5
  source := 1092265
  destination := 15796
  witness := ⟨#[2, 3, 6, 1, 4, 0, 5], #[5, 3, 0, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9615 in the degree row witness data. -/
noncomputable def m9615 : CheckedMaskMove where
  level := 5
  source := 1092737
  destination := 6825
  witness := ⟨#[5, 1, 4, 0, 6, 2, 3], #[3, 1, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9616 in the degree row witness data. -/
noncomputable def m9616 : CheckedMaskMove where
  level := 5
  source := 1092737
  destination := 6825
  witness := ⟨#[6, 0, 3, 1, 5, 2, 4], #[1, 3, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9617 in the degree row witness data. -/
noncomputable def m9617 : CheckedMaskMove where
  level := 5
  source := 1092741
  destination := 6841
  witness := ⟨#[5, 1, 4, 0, 6, 2, 3], #[3, 1, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9618 in the degree row witness data. -/
noncomputable def m9618 : CheckedMaskMove where
  level := 5
  source := 1092745
  destination := 44340
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9619 in the degree row witness data. -/
noncomputable def m9619 : CheckedMaskMove where
  level := 5
  source := 1092745
  destination := 44340
  witness := ⟨#[5, 0, 4, 3, 2, 1, 6], #[1, 5, 4, 3, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9620 in the degree row witness data. -/
noncomputable def m9620 : CheckedMaskMove where
  level := 5
  source := 1092753
  destination := 7090
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9621 in the degree row witness data. -/
noncomputable def m9621 : CheckedMaskMove where
  level := 5
  source := 1092757
  destination := 7094
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9622 in the degree row witness data. -/
noncomputable def m9622 : CheckedMaskMove where
  level := 5
  source := 1092761
  destination := 44404
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9623 in the degree row witness data. -/
noncomputable def m9623 : CheckedMaskMove where
  level := 5
  source := 1092865
  destination := 6840
  witness := ⟨#[6, 0, 3, 1, 5, 2, 4], #[1, 3, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9624 in the degree row witness data. -/
noncomputable def m9624 : CheckedMaskMove where
  level := 5
  source := 1092865
  destination := 6840
  witness := ⟨#[6, 0, 3, 2, 4, 1, 5], #[1, 5, 3, 2, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9625 in the degree row witness data. -/
noncomputable def m9625 : CheckedMaskMove where
  level := 5
  source := 1092881
  destination := 7864
  witness := ⟨#[5, 0, 3, 2, 4, 1, 6], #[1, 5, 3, 2, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9626 in the degree row witness data. -/
noncomputable def m9626 : CheckedMaskMove where
  level := 5
  source := 1092885
  destination := 15796
  witness := ⟨#[3, 0, 4, 1, 6, 2, 5], #[1, 3, 5, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9627 in the degree row witness data. -/
noncomputable def m9627 : CheckedMaskMove where
  level := 5
  source := 1157761
  destination := 2923
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9628 in the degree row witness data. -/
noncomputable def m9628 : CheckedMaskMove where
  level := 5
  source := 1157777
  destination := 2927
  witness := ⟨#[3, 2, 4, 1, 5, 0, 6], #[5, 3, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9629 in the degree row witness data. -/
noncomputable def m9629 : CheckedMaskMove where
  level := 5
  source := 1157781
  destination := 3055
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9630 in the degree row witness data. -/
noncomputable def m9630 : CheckedMaskMove where
  level := 5
  source := 1157781
  destination := 3055
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9631 in the degree row witness data. -/
noncomputable def m9631 : CheckedMaskMove where
  level := 5
  source := 1157781
  destination := 3055
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9632 in the degree row witness data. -/
noncomputable def m9632 : CheckedMaskMove where
  level := 5
  source := 1157781
  destination := 3055
  witness := ⟨#[3, 2, 4, 1, 5, 0, 6], #[5, 3, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9633 in the degree row witness data. -/
noncomputable def m9633 : CheckedMaskMove where
  level := 5
  source := 1157793
  destination := 7093
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9634 in the degree row witness data. -/
noncomputable def m9634 : CheckedMaskMove where
  level := 5
  source := 1157797
  destination := 7095
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9635 in the degree row witness data. -/
noncomputable def m9635 : CheckedMaskMove where
  level := 5
  source := 1157801
  destination := 15797
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9636 in the degree row witness data. -/
noncomputable def m9636 : CheckedMaskMove where
  level := 5
  source := 1157801
  destination := 15797
  witness := ⟨#[2, 3, 6, 1, 4, 0, 5], #[5, 3, 0, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9637 in the degree row witness data. -/
noncomputable def m9637 : CheckedMaskMove where
  level := 5
  source := 1158273
  destination := 6827
  witness := ⟨#[5, 1, 4, 0, 6, 2, 3], #[3, 1, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9638 in the degree row witness data. -/
noncomputable def m9638 : CheckedMaskMove where
  level := 5
  source := 1158277
  destination := 6843
  witness := ⟨#[4, 2, 5, 0, 6, 1, 3], #[3, 5, 1, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9639 in the degree row witness data. -/
noncomputable def m9639 : CheckedMaskMove where
  level := 5
  source := 1158277
  destination := 6843
  witness := ⟨#[5, 1, 4, 0, 6, 2, 3], #[3, 1, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9640 in the degree row witness data. -/
noncomputable def m9640 : CheckedMaskMove where
  level := 5
  source := 1158281
  destination := 44341
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9641 in the degree row witness data. -/
noncomputable def m9641 : CheckedMaskMove where
  level := 5
  source := 1158289
  destination := 7091
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9642 in the degree row witness data. -/
noncomputable def m9642 : CheckedMaskMove where
  level := 5
  source := 1158293
  destination := 7095
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9643 in the degree row witness data. -/
noncomputable def m9643 : CheckedMaskMove where
  level := 5
  source := 1158297
  destination := 44405
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9644 in the degree row witness data. -/
noncomputable def m9644 : CheckedMaskMove where
  level := 5
  source := 1158401
  destination := 6904
  witness := ⟨#[6, 0, 3, 1, 5, 2, 4], #[1, 3, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9645 in the degree row witness data. -/
noncomputable def m9645 : CheckedMaskMove where
  level := 5
  source := 1158401
  destination := 6904
  witness := ⟨#[6, 0, 3, 2, 4, 1, 5], #[1, 5, 3, 2, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9646 in the degree row witness data. -/
noncomputable def m9646 : CheckedMaskMove where
  level := 5
  source := 1158417
  destination := 7866
  witness := ⟨#[5, 1, 4, 2, 3, 0, 6], #[5, 1, 3, 4, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9647 in the degree row witness data. -/
noncomputable def m9647 : CheckedMaskMove where
  level := 5
  source := 1158421
  destination := 15797
  witness := ⟨#[3, 2, 6, 0, 5, 1, 4], #[3, 5, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9648 in the degree row witness data. -/
noncomputable def m9648 : CheckedMaskMove where
  level := 5
  source := 1223297
  destination := 2938
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9649 in the degree row witness data. -/
noncomputable def m9649 : CheckedMaskMove where
  level := 5
  source := 1223297
  destination := 2938
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9650 in the degree row witness data. -/
noncomputable def m9650 : CheckedMaskMove where
  level := 5
  source := 1223313
  destination := 3066
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9651 in the degree row witness data. -/
noncomputable def m9651 : CheckedMaskMove where
  level := 5
  source := 1223313
  destination := 3066
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9652 in the degree row witness data. -/
noncomputable def m9652 : CheckedMaskMove where
  level := 5
  source := 1223317
  destination := 3070
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9653 in the degree row witness data. -/
noncomputable def m9653 : CheckedMaskMove where
  level := 5
  source := 1223317
  destination := 3070
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9654 in the degree row witness data. -/
noncomputable def m9654 : CheckedMaskMove where
  level := 5
  source := 1223317
  destination := 3070
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9655 in the degree row witness data. -/
noncomputable def m9655 : CheckedMaskMove where
  level := 5
  source := 1223317
  destination := 3070
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9656 in the degree row witness data. -/
noncomputable def m9656 : CheckedMaskMove where
  level := 5
  source := 1223329
  destination := 7100
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9657 in the degree row witness data. -/
noncomputable def m9657 : CheckedMaskMove where
  level := 5
  source := 1223329
  destination := 7100
  witness := ⟨#[2, 4, 5, 0, 6, 1, 3], #[3, 5, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9658 in the degree row witness data. -/
noncomputable def m9658 : CheckedMaskMove where
  level := 5
  source := 1223333
  destination := 7102
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9659 in the degree row witness data. -/
noncomputable def m9659 : CheckedMaskMove where
  level := 5
  source := 1223333
  destination := 7102
  witness := ⟨#[2, 4, 5, 0, 6, 1, 3], #[3, 5, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9660 in the degree row witness data. -/
noncomputable def m9660 : CheckedMaskMove where
  level := 5
  source := 1223337
  destination := 15804
  witness := ⟨#[1, 3, 5, 0, 6, 2, 4], #[3, 0, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9661 in the degree row witness data. -/
noncomputable def m9661 : CheckedMaskMove where
  level := 5
  source := 1223337
  destination := 15804
  witness := ⟨#[1, 4, 5, 0, 6, 2, 3], #[3, 0, 5, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9662 in the degree row witness data. -/
noncomputable def m9662 : CheckedMaskMove where
  level := 5
  source := 1223337
  destination := 15804
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9663 in the degree row witness data. -/
noncomputable def m9663 : CheckedMaskMove where
  level := 5
  source := 1223337
  destination := 15804
  witness := ⟨#[2, 4, 6, 0, 5, 1, 3], #[3, 5, 0, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9664 in the degree row witness data. -/
noncomputable def m9664 : CheckedMaskMove where
  level := 5
  source := 1223809
  destination := 6829
  witness := ⟨#[5, 1, 4, 0, 6, 2, 3], #[3, 1, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9665 in the degree row witness data. -/
noncomputable def m9665 : CheckedMaskMove where
  level := 5
  source := 1223813
  destination := 6845
  witness := ⟨#[5, 1, 4, 0, 6, 2, 3], #[3, 1, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9666 in the degree row witness data. -/
noncomputable def m9666 : CheckedMaskMove where
  level := 5
  source := 1223817
  destination := 44348
  witness := ⟨#[1, 4, 5, 0, 6, 2, 3], #[3, 0, 5, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9667 in the degree row witness data. -/
noncomputable def m9667 : CheckedMaskMove where
  level := 5
  source := 1223817
  destination := 44348
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9668 in the degree row witness data. -/
noncomputable def m9668 : CheckedMaskMove where
  level := 5
  source := 1223825
  destination := 7094
  witness := ⟨#[4, 2, 5, 0, 6, 1, 3], #[3, 5, 1, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9669 in the degree row witness data. -/
noncomputable def m9669 : CheckedMaskMove where
  level := 5
  source := 1223829
  destination := 7102
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9670 in the degree row witness data. -/
noncomputable def m9670 : CheckedMaskMove where
  level := 5
  source := 1223833
  destination := 44412
  witness := ⟨#[1, 4, 5, 0, 6, 2, 3], #[3, 0, 5, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9671 in the degree row witness data. -/
noncomputable def m9671 : CheckedMaskMove where
  level := 5
  source := 1223833
  destination := 44412
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9672 in the degree row witness data. -/
noncomputable def m9672 : CheckedMaskMove where
  level := 5
  source := 1223937
  destination := 7092
  witness := ⟨#[6, 0, 4, 1, 5, 2, 3], #[1, 3, 5, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9673 in the degree row witness data. -/
noncomputable def m9673 : CheckedMaskMove where
  level := 5
  source := 1223953
  destination := 15796
  witness := ⟨#[5, 0, 4, 1, 6, 2, 3], #[1, 3, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9674 in the degree row witness data. -/
noncomputable def m9674 : CheckedMaskMove where
  level := 5
  source := 1223957
  destination := 15804
  witness := ⟨#[3, 1, 5, 0, 6, 2, 4], #[3, 1, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9675 in the degree row witness data. -/
noncomputable def m9675 : CheckedMaskMove where
  level := 5
  source := 1288833
  destination := 2939
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9676 in the degree row witness data. -/
noncomputable def m9676 : CheckedMaskMove where
  level := 5
  source := 1288833
  destination := 2939
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9677 in the degree row witness data. -/
noncomputable def m9677 : CheckedMaskMove where
  level := 5
  source := 1288849
  destination := 3067
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9678 in the degree row witness data. -/
noncomputable def m9678 : CheckedMaskMove where
  level := 5
  source := 1288849
  destination := 3067
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9679 in the degree row witness data. -/
noncomputable def m9679 : CheckedMaskMove where
  level := 5
  source := 1288853
  destination := 3071
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9680 in the degree row witness data. -/
noncomputable def m9680 : CheckedMaskMove where
  level := 5
  source := 1288853
  destination := 3071
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9681 in the degree row witness data. -/
noncomputable def m9681 : CheckedMaskMove where
  level := 5
  source := 1288853
  destination := 3071
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9682 in the degree row witness data. -/
noncomputable def m9682 : CheckedMaskMove where
  level := 5
  source := 1288853
  destination := 3071
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9683 in the degree row witness data. -/
noncomputable def m9683 : CheckedMaskMove where
  level := 5
  source := 1288865
  destination := 7101
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9684 in the degree row witness data. -/
noncomputable def m9684 : CheckedMaskMove where
  level := 5
  source := 1288865
  destination := 7101
  witness := ⟨#[2, 4, 5, 0, 6, 1, 3], #[3, 5, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9685 in the degree row witness data. -/
noncomputable def m9685 : CheckedMaskMove where
  level := 5
  source := 1288869
  destination := 7103
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9686 in the degree row witness data. -/
noncomputable def m9686 : CheckedMaskMove where
  level := 5
  source := 1288869
  destination := 7103
  witness := ⟨#[2, 4, 5, 0, 6, 1, 3], #[3, 5, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9687 in the degree row witness data. -/
noncomputable def m9687 : CheckedMaskMove where
  level := 5
  source := 1288873
  destination := 15805
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9688 in the degree row witness data. -/
noncomputable def m9688 : CheckedMaskMove where
  level := 5
  source := 1288873
  destination := 15805
  witness := ⟨#[2, 4, 6, 0, 5, 1, 3], #[3, 5, 0, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9689 in the degree row witness data. -/
noncomputable def m9689 : CheckedMaskMove where
  level := 5
  source := 1289345
  destination := 6831
  witness := ⟨#[5, 1, 4, 0, 6, 2, 3], #[3, 1, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9690 in the degree row witness data. -/
noncomputable def m9690 : CheckedMaskMove where
  level := 5
  source := 1289349
  destination := 6847
  witness := ⟨#[4, 2, 5, 0, 6, 1, 3], #[3, 5, 1, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9691 in the degree row witness data. -/
noncomputable def m9691 : CheckedMaskMove where
  level := 5
  source := 1289349
  destination := 6847
  witness := ⟨#[5, 1, 4, 0, 6, 2, 3], #[3, 1, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9692 in the degree row witness data. -/
noncomputable def m9692 : CheckedMaskMove where
  level := 5
  source := 1289353
  destination := 44349
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9693 in the degree row witness data. -/
noncomputable def m9693 : CheckedMaskMove where
  level := 5
  source := 1289361
  destination := 7095
  witness := ⟨#[4, 2, 5, 0, 6, 1, 3], #[3, 5, 1, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9694 in the degree row witness data. -/
noncomputable def m9694 : CheckedMaskMove where
  level := 5
  source := 1289365
  destination := 7103
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9695 in the degree row witness data. -/
noncomputable def m9695 : CheckedMaskMove where
  level := 5
  source := 1289369
  destination := 44413
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9696 in the degree row witness data. -/
noncomputable def m9696 : CheckedMaskMove where
  level := 5
  source := 1289473
  destination := 7156
  witness := ⟨#[6, 0, 4, 1, 5, 2, 3], #[1, 3, 5, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9697 in the degree row witness data. -/
noncomputable def m9697 : CheckedMaskMove where
  level := 5
  source := 1289489
  destination := 15797
  witness := ⟨#[4, 2, 6, 0, 5, 1, 3], #[3, 5, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9698 in the degree row witness data. -/
noncomputable def m9698 : CheckedMaskMove where
  level := 5
  source := 1289493
  destination := 15805
  witness := ⟨#[3, 2, 6, 0, 5, 1, 4], #[3, 5, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9699 in the degree row witness data. -/
noncomputable def m9699 : CheckedMaskMove where
  level := 5
  source := 1354369
  destination := 2938
  witness := ⟨#[3, 2, 4, 1, 5, 0, 6], #[5, 3, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9700 in the degree row witness data. -/
noncomputable def m9700 : CheckedMaskMove where
  level := 5
  source := 1354369
  destination := 2938
  witness := ⟨#[3, 2, 5, 1, 4, 0, 6], #[5, 3, 1, 0, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9701 in the degree row witness data. -/
noncomputable def m9701 : CheckedMaskMove where
  level := 5
  source := 1354385
  destination := 2942
  witness := ⟨#[3, 2, 4, 1, 5, 0, 6], #[5, 3, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9702 in the degree row witness data. -/
noncomputable def m9702 : CheckedMaskMove where
  level := 5
  source := 1354385
  destination := 2942
  witness := ⟨#[3, 2, 5, 1, 4, 0, 6], #[5, 3, 1, 0, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9703 in the degree row witness data. -/
noncomputable def m9703 : CheckedMaskMove where
  level := 5
  source := 1354389
  destination := 3070
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9704 in the degree row witness data. -/
noncomputable def m9704 : CheckedMaskMove where
  level := 5
  source := 1354389
  destination := 3070
  witness := ⟨#[2, 3, 5, 1, 4, 0, 6], #[5, 3, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9705 in the degree row witness data. -/
noncomputable def m9705 : CheckedMaskMove where
  level := 5
  source := 1354389
  destination := 3070
  witness := ⟨#[3, 2, 4, 1, 5, 0, 6], #[5, 3, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9706 in the degree row witness data. -/
noncomputable def m9706 : CheckedMaskMove where
  level := 5
  source := 1354401
  destination := 7868
  witness := ⟨#[2, 3, 5, 1, 6, 0, 4], #[5, 3, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9707 in the degree row witness data. -/
noncomputable def m9707 : CheckedMaskMove where
  level := 5
  source := 1354401
  destination := 7868
  witness := ⟨#[2, 3, 6, 1, 5, 0, 4], #[5, 3, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9708 in the degree row witness data. -/
noncomputable def m9708 : CheckedMaskMove where
  level := 5
  source := 1354405
  destination := 7932
  witness := ⟨#[2, 3, 5, 1, 6, 0, 4], #[5, 3, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9709 in the degree row witness data. -/
noncomputable def m9709 : CheckedMaskMove where
  level := 5
  source := 1354405
  destination := 7932
  witness := ⟨#[2, 3, 6, 1, 5, 0, 4], #[5, 3, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9710 in the degree row witness data. -/
noncomputable def m9710 : CheckedMaskMove where
  level := 5
  source := 1354409
  destination := 15804
  witness := ⟨#[1, 3, 5, 2, 4, 0, 6], #[5, 0, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9711 in the degree row witness data. -/
noncomputable def m9711 : CheckedMaskMove where
  level := 5
  source := 1354409
  destination := 15804
  witness := ⟨#[1, 4, 5, 2, 3, 0, 6], #[5, 0, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9712 in the degree row witness data. -/
noncomputable def m9712 : CheckedMaskMove where
  level := 5
  source := 1354409
  destination := 15804
  witness := ⟨#[2, 3, 6, 1, 4, 0, 5], #[5, 3, 0, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9713 in the degree row witness data. -/
noncomputable def m9713 : CheckedMaskMove where
  level := 5
  source := 1354409
  destination := 15804
  witness := ⟨#[2, 4, 6, 1, 3, 0, 5], #[5, 3, 0, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9714 in the degree row witness data. -/
noncomputable def m9714 : CheckedMaskMove where
  level := 5
  source := 1354881
  destination := 7090
  witness := ⟨#[6, 0, 3, 2, 4, 1, 5], #[1, 5, 3, 2, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9715 in the degree row witness data. -/
noncomputable def m9715 : CheckedMaskMove where
  level := 5
  source := 1354881
  destination := 7090
  witness := ⟨#[6, 0, 4, 2, 3, 1, 5], #[1, 5, 3, 4, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9716 in the degree row witness data. -/
noncomputable def m9716 : CheckedMaskMove where
  level := 5
  source := 1354885
  destination := 7866
  witness := ⟨#[4, 2, 5, 0, 6, 1, 3], #[3, 5, 1, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9717 in the degree row witness data. -/
noncomputable def m9717 : CheckedMaskMove where
  level := 5
  source := 1354885
  destination := 7866
  witness := ⟨#[4, 2, 6, 0, 5, 1, 3], #[3, 5, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9718 in the degree row witness data. -/
noncomputable def m9718 : CheckedMaskMove where
  level := 5
  source := 1354889
  destination := 44404
  witness := ⟨#[4, 1, 5, 2, 3, 0, 6], #[5, 1, 3, 4, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9719 in the degree row witness data. -/
noncomputable def m9719 : CheckedMaskMove where
  level := 5
  source := 1354889
  destination := 44404
  witness := ⟨#[5, 0, 4, 3, 2, 1, 6], #[1, 5, 4, 3, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9720 in the degree row witness data. -/
noncomputable def m9720 : CheckedMaskMove where
  level := 5
  source := 1354897
  destination := 7804
  witness := ⟨#[3, 2, 5, 1, 6, 0, 4], #[5, 3, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9721 in the degree row witness data. -/
noncomputable def m9721 : CheckedMaskMove where
  level := 5
  source := 1354897
  destination := 7804
  witness := ⟨#[3, 2, 6, 1, 5, 0, 4], #[5, 3, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9722 in the degree row witness data. -/
noncomputable def m9722 : CheckedMaskMove where
  level := 5
  source := 1354897
  destination := 7804
  witness := ⟨#[5, 1, 3, 2, 4, 0, 6], #[5, 1, 3, 2, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9723 in the degree row witness data. -/
noncomputable def m9723 : CheckedMaskMove where
  level := 5
  source := 1354901
  destination := 7932
  witness := ⟨#[3, 2, 5, 1, 6, 0, 4], #[5, 3, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9724 in the degree row witness data. -/
noncomputable def m9724 : CheckedMaskMove where
  level := 5
  source := 1354901
  destination := 7932
  witness := ⟨#[3, 2, 6, 1, 5, 0, 4], #[5, 3, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9725 in the degree row witness data. -/
noncomputable def m9725 : CheckedMaskMove where
  level := 5
  source := 1354905
  destination := 44412
  witness := ⟨#[3, 2, 6, 1, 4, 0, 5], #[5, 3, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9726 in the degree row witness data. -/
noncomputable def m9726 : CheckedMaskMove where
  level := 5
  source := 1354905
  destination := 44412
  witness := ⟨#[4, 1, 5, 2, 3, 0, 6], #[5, 1, 3, 4, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9727 in the degree row witness data. -/
noncomputable def m9727 : CheckedMaskMove where
  level := 5
  source := 1355009
  destination := 7092
  witness := ⟨#[6, 0, 4, 2, 3, 1, 5], #[1, 5, 3, 4, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9728 in the degree row witness data. -/
noncomputable def m9728 : CheckedMaskMove where
  level := 5
  source := 1355025
  destination := 7868
  witness := ⟨#[5, 1, 4, 2, 3, 0, 6], #[5, 1, 3, 4, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9729 in the degree row witness data. -/
noncomputable def m9729 : CheckedMaskMove where
  level := 5
  source := 1355029
  destination := 15804
  witness := ⟨#[3, 1, 5, 2, 4, 0, 6], #[5, 1, 3, 0, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9730 in the degree row witness data. -/
noncomputable def m9730 : CheckedMaskMove where
  level := 5
  source := 1419905
  destination := 2939
  witness := ⟨#[3, 2, 4, 1, 5, 0, 6], #[5, 3, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9731 in the degree row witness data. -/
noncomputable def m9731 : CheckedMaskMove where
  level := 5
  source := 1419905
  destination := 2939
  witness := ⟨#[3, 2, 5, 1, 4, 0, 6], #[5, 3, 1, 0, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9732 in the degree row witness data. -/
noncomputable def m9732 : CheckedMaskMove where
  level := 5
  source := 1419921
  destination := 2943
  witness := ⟨#[3, 2, 4, 1, 5, 0, 6], #[5, 3, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9733 in the degree row witness data. -/
noncomputable def m9733 : CheckedMaskMove where
  level := 5
  source := 1419921
  destination := 2943
  witness := ⟨#[3, 2, 5, 1, 4, 0, 6], #[5, 3, 1, 0, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9734 in the degree row witness data. -/
noncomputable def m9734 : CheckedMaskMove where
  level := 5
  source := 1419925
  destination := 3071
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9735 in the degree row witness data. -/
noncomputable def m9735 : CheckedMaskMove where
  level := 5
  source := 1419925
  destination := 3071
  witness := ⟨#[2, 3, 5, 1, 4, 0, 6], #[5, 3, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9736 in the degree row witness data. -/
noncomputable def m9736 : CheckedMaskMove where
  level := 5
  source := 1419925
  destination := 3071
  witness := ⟨#[3, 2, 4, 1, 5, 0, 6], #[5, 3, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9737 in the degree row witness data. -/
noncomputable def m9737 : CheckedMaskMove where
  level := 5
  source := 1419937
  destination := 7869
  witness := ⟨#[2, 3, 5, 1, 6, 0, 4], #[5, 3, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9738 in the degree row witness data. -/
noncomputable def m9738 : CheckedMaskMove where
  level := 5
  source := 1419937
  destination := 7869
  witness := ⟨#[2, 3, 6, 1, 5, 0, 4], #[5, 3, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9739 in the degree row witness data. -/
noncomputable def m9739 : CheckedMaskMove where
  level := 5
  source := 1419941
  destination := 7933
  witness := ⟨#[2, 3, 5, 1, 6, 0, 4], #[5, 3, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9740 in the degree row witness data. -/
noncomputable def m9740 : CheckedMaskMove where
  level := 5
  source := 1419941
  destination := 7933
  witness := ⟨#[2, 3, 6, 1, 5, 0, 4], #[5, 3, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9741 in the degree row witness data. -/
noncomputable def m9741 : CheckedMaskMove where
  level := 5
  source := 1419945
  destination := 15805
  witness := ⟨#[2, 3, 6, 1, 4, 0, 5], #[5, 3, 0, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9742 in the degree row witness data. -/
noncomputable def m9742 : CheckedMaskMove where
  level := 5
  source := 1419945
  destination := 15805
  witness := ⟨#[2, 4, 6, 1, 3, 0, 5], #[5, 3, 0, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9743 in the degree row witness data. -/
noncomputable def m9743 : CheckedMaskMove where
  level := 5
  source := 1420417
  destination := 7154
  witness := ⟨#[6, 0, 3, 2, 4, 1, 5], #[1, 5, 3, 2, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9744 in the degree row witness data. -/
noncomputable def m9744 : CheckedMaskMove where
  level := 5
  source := 1420417
  destination := 7154
  witness := ⟨#[6, 0, 4, 2, 3, 1, 5], #[1, 5, 3, 4, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9745 in the degree row witness data. -/
noncomputable def m9745 : CheckedMaskMove where
  level := 5
  source := 1420421
  destination := 7867
  witness := ⟨#[4, 2, 5, 0, 6, 1, 3], #[3, 5, 1, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9746 in the degree row witness data. -/
noncomputable def m9746 : CheckedMaskMove where
  level := 5
  source := 1420421
  destination := 7867
  witness := ⟨#[4, 2, 6, 0, 5, 1, 3], #[3, 5, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9747 in the degree row witness data. -/
noncomputable def m9747 : CheckedMaskMove where
  level := 5
  source := 1420425
  destination := 44406
  witness := ⟨#[4, 1, 5, 2, 3, 0, 6], #[5, 1, 3, 4, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9748 in the degree row witness data. -/
noncomputable def m9748 : CheckedMaskMove where
  level := 5
  source := 1420433
  destination := 7805
  witness := ⟨#[3, 2, 5, 1, 6, 0, 4], #[5, 3, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9749 in the degree row witness data. -/
noncomputable def m9749 : CheckedMaskMove where
  level := 5
  source := 1420433
  destination := 7805
  witness := ⟨#[3, 2, 6, 1, 5, 0, 4], #[5, 3, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9750 in the degree row witness data. -/
noncomputable def m9750 : CheckedMaskMove where
  level := 5
  source := 1420437
  destination := 7933
  witness := ⟨#[3, 2, 5, 1, 6, 0, 4], #[5, 3, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9751 in the degree row witness data. -/
noncomputable def m9751 : CheckedMaskMove where
  level := 5
  source := 1420437
  destination := 7933
  witness := ⟨#[3, 2, 6, 1, 5, 0, 4], #[5, 3, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9752 in the degree row witness data. -/
noncomputable def m9752 : CheckedMaskMove where
  level := 5
  source := 1420441
  destination := 44413
  witness := ⟨#[3, 2, 6, 1, 4, 0, 5], #[5, 3, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9753 in the degree row witness data. -/
noncomputable def m9753 : CheckedMaskMove where
  level := 5
  source := 1420545
  destination := 7156
  witness := ⟨#[6, 0, 4, 2, 3, 1, 5], #[1, 5, 3, 4, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9754 in the degree row witness data. -/
noncomputable def m9754 : CheckedMaskMove where
  level := 5
  source := 1420561
  destination := 7870
  witness := ⟨#[5, 1, 4, 2, 3, 0, 6], #[5, 1, 3, 4, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9755 in the degree row witness data. -/
noncomputable def m9755 : CheckedMaskMove where
  level := 5
  source := 1420565
  destination := 15805
  witness := ⟨#[3, 2, 6, 1, 4, 0, 5], #[5, 3, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9756 in the degree row witness data. -/
noncomputable def m9756 : CheckedMaskMove where
  level := 5
  source := 1485441
  destination := 3962
  witness := ⟨#[3, 2, 4, 0, 5, 1, 6], #[3, 5, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9757 in the degree row witness data. -/
noncomputable def m9757 : CheckedMaskMove where
  level := 5
  source := 1485441
  destination := 3962
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9758 in the degree row witness data. -/
noncomputable def m9758 : CheckedMaskMove where
  level := 5
  source := 1485441
  destination := 3962
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9759 in the degree row witness data. -/
noncomputable def m9759 : CheckedMaskMove where
  level := 5
  source := 1485441
  destination := 3962
  witness := ⟨#[3, 2, 6, 0, 4, 1, 5], #[3, 5, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9760 in the degree row witness data. -/
noncomputable def m9760 : CheckedMaskMove where
  level := 5
  source := 1485457
  destination := 3966
  witness := ⟨#[3, 2, 4, 1, 5, 0, 6], #[5, 3, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9761 in the degree row witness data. -/
noncomputable def m9761 : CheckedMaskMove where
  level := 5
  source := 1485457
  destination := 3966
  witness := ⟨#[3, 2, 5, 1, 4, 0, 6], #[5, 3, 1, 0, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9762 in the degree row witness data. -/
noncomputable def m9762 : CheckedMaskMove where
  level := 5
  source := 1485457
  destination := 3966
  witness := ⟨#[3, 2, 5, 1, 6, 0, 4], #[5, 3, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9763 in the degree row witness data. -/
noncomputable def m9763 : CheckedMaskMove where
  level := 5
  source := 1485457
  destination := 3966
  witness := ⟨#[3, 2, 6, 1, 5, 0, 4], #[5, 3, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9764 in the degree row witness data. -/
noncomputable def m9764 : CheckedMaskMove where
  level := 5
  source := 1485461
  destination := 4094
  witness := ⟨#[2, 3, 4, 0, 5, 1, 6], #[3, 5, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9765 in the degree row witness data. -/
noncomputable def m9765 : CheckedMaskMove where
  level := 5
  source := 1485461
  destination := 4094
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9766 in the degree row witness data. -/
noncomputable def m9766 : CheckedMaskMove where
  level := 5
  source := 1485461
  destination := 4094
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9767 in the degree row witness data. -/
noncomputable def m9767 : CheckedMaskMove where
  level := 5
  source := 1485461
  destination := 4094
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9768 in the degree row witness data. -/
noncomputable def m9768 : CheckedMaskMove where
  level := 5
  source := 1485461
  destination := 4094
  witness := ⟨#[2, 3, 5, 1, 6, 0, 4], #[5, 3, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9769 in the degree row witness data. -/
noncomputable def m9769 : CheckedMaskMove where
  level := 5
  source := 1485461
  destination := 4094
  witness := ⟨#[2, 3, 6, 0, 4, 1, 5], #[3, 5, 0, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9770 in the degree row witness data. -/
noncomputable def m9770 : CheckedMaskMove where
  level := 5
  source := 1485461
  destination := 4094
  witness := ⟨#[3, 2, 4, 0, 5, 1, 6], #[3, 5, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9771 in the degree row witness data. -/
noncomputable def m9771 : CheckedMaskMove where
  level := 5
  source := 1485461
  destination := 4094
  witness := ⟨#[3, 2, 4, 1, 5, 0, 6], #[5, 3, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9772 in the degree row witness data. -/
noncomputable def m9772 : CheckedMaskMove where
  level := 5
  source := 1485461
  destination := 4094
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9773 in the degree row witness data. -/
noncomputable def m9773 : CheckedMaskMove where
  level := 5
  source := 1485473
  destination := 8124
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9774 in the degree row witness data. -/
noncomputable def m9774 : CheckedMaskMove where
  level := 5
  source := 1485473
  destination := 8124
  witness := ⟨#[2, 3, 5, 1, 6, 0, 4], #[5, 3, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9775 in the degree row witness data. -/
noncomputable def m9775 : CheckedMaskMove where
  level := 5
  source := 1485473
  destination := 8124
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9776 in the degree row witness data. -/
noncomputable def m9776 : CheckedMaskMove where
  level := 5
  source := 1485473
  destination := 8124
  witness := ⟨#[2, 3, 6, 1, 5, 0, 4], #[5, 3, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9777 in the degree row witness data. -/
noncomputable def m9777 : CheckedMaskMove where
  level := 5
  source := 1485473
  destination := 8124
  witness := ⟨#[2, 4, 5, 0, 6, 1, 3], #[3, 5, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9778 in the degree row witness data. -/
noncomputable def m9778 : CheckedMaskMove where
  level := 5
  source := 1485473
  destination := 8124
  witness := ⟨#[2, 4, 5, 1, 6, 0, 3], #[5, 3, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9779 in the degree row witness data. -/
noncomputable def m9779 : CheckedMaskMove where
  level := 5
  source := 1485473
  destination := 8124
  witness := ⟨#[2, 4, 6, 0, 5, 1, 3], #[3, 5, 0, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9780 in the degree row witness data. -/
noncomputable def m9780 : CheckedMaskMove where
  level := 5
  source := 1485473
  destination := 8124
  witness := ⟨#[2, 4, 6, 1, 5, 0, 3], #[5, 3, 0, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9781 in the degree row witness data. -/
noncomputable def m9781 : CheckedMaskMove where
  level := 5
  source := 1485477
  destination := 8126
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9782 in the degree row witness data. -/
noncomputable def m9782 : CheckedMaskMove where
  level := 5
  source := 1485477
  destination := 8126
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9783 in the degree row witness data. -/
noncomputable def m9783 : CheckedMaskMove where
  level := 5
  source := 1485477
  destination := 8126
  witness := ⟨#[2, 4, 5, 0, 6, 1, 3], #[3, 5, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9784 in the degree row witness data. -/
noncomputable def m9784 : CheckedMaskMove where
  level := 5
  source := 1485477
  destination := 8126
  witness := ⟨#[2, 4, 6, 0, 5, 1, 3], #[3, 5, 0, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9785 in the degree row witness data. -/
noncomputable def m9785 : CheckedMaskMove where
  level := 5
  source := 1485481
  destination := 16316
  witness := ⟨#[2, 3, 6, 0, 4, 1, 5], #[3, 5, 0, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9786 in the degree row witness data. -/
noncomputable def m9786 : CheckedMaskMove where
  level := 5
  source := 1485481
  destination := 16316
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9787 in the degree row witness data. -/
noncomputable def m9787 : CheckedMaskMove where
  level := 5
  source := 1485481
  destination := 16316
  witness := ⟨#[2, 3, 6, 1, 4, 0, 5], #[5, 3, 0, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9788 in the degree row witness data. -/
noncomputable def m9788 : CheckedMaskMove where
  level := 5
  source := 1485481
  destination := 16316
  witness := ⟨#[2, 4, 6, 1, 3, 0, 5], #[5, 3, 0, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9789 in the degree row witness data. -/
noncomputable def m9789 : CheckedMaskMove where
  level := 5
  source := 1485481
  destination := 16316
  witness := ⟨#[2, 4, 6, 1, 5, 0, 3], #[5, 3, 0, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9790 in the degree row witness data. -/
noncomputable def m9790 : CheckedMaskMove where
  level := 5
  source := 1485481
  destination := 16316
  witness := ⟨#[2, 5, 6, 0, 3, 1, 4], #[3, 5, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9791 in the degree row witness data. -/
noncomputable def m9791 : CheckedMaskMove where
  level := 5
  source := 1485481
  destination := 16316
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9792 in the degree row witness data. -/
noncomputable def m9792 : CheckedMaskMove where
  level := 5
  source := 1485481
  destination := 16316
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9793 in the degree row witness data. -/
noncomputable def m9793 : CheckedMaskMove where
  level := 5
  source := 1485953
  destination := 7862
  witness := ⟨#[4, 2, 5, 0, 6, 1, 3], #[3, 5, 1, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9794 in the degree row witness data. -/
noncomputable def m9794 : CheckedMaskMove where
  level := 5
  source := 1485953
  destination := 7862
  witness := ⟨#[4, 2, 6, 0, 5, 1, 3], #[3, 5, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9795 in the degree row witness data. -/
noncomputable def m9795 : CheckedMaskMove where
  level := 5
  source := 1485957
  destination := 7870
  witness := ⟨#[4, 2, 5, 0, 6, 1, 3], #[3, 5, 1, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9796 in the degree row witness data. -/
noncomputable def m9796 : CheckedMaskMove where
  level := 5
  source := 1485957
  destination := 7870
  witness := ⟨#[4, 2, 6, 0, 5, 1, 3], #[3, 5, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9797 in the degree row witness data. -/
noncomputable def m9797 : CheckedMaskMove where
  level := 5
  source := 1485961
  destination := 44858
  witness := ⟨#[3, 2, 6, 0, 4, 1, 5], #[3, 5, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9798 in the degree row witness data. -/
noncomputable def m9798 : CheckedMaskMove where
  level := 5
  source := 1485969
  destination := 7932
  witness := ⟨#[4, 2, 5, 1, 6, 0, 3], #[5, 3, 1, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9799 in the degree row witness data. -/
noncomputable def m9799 : CheckedMaskMove where
  level := 5
  source := 1485969
  destination := 7932
  witness := ⟨#[4, 2, 6, 1, 5, 0, 3], #[5, 3, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9800 in the degree row witness data. -/
noncomputable def m9800 : CheckedMaskMove where
  level := 5
  source := 1485973
  destination := 8126
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9801 in the degree row witness data. -/
noncomputable def m9801 : CheckedMaskMove where
  level := 5
  source := 1485973
  destination := 8126
  witness := ⟨#[3, 2, 6, 0, 5, 1, 4], #[3, 5, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9802 in the degree row witness data. -/
noncomputable def m9802 : CheckedMaskMove where
  level := 5
  source := 1485977
  destination := 44924
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9803 in the degree row witness data. -/
noncomputable def m9803 : CheckedMaskMove where
  level := 5
  source := 1486081
  destination := 15276
  witness := ⟨#[6, 0, 5, 1, 3, 2, 4], #[1, 3, 5, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9804 in the degree row witness data. -/
noncomputable def m9804 : CheckedMaskMove where
  level := 5
  source := 1486081
  destination := 15276
  witness := ⟨#[6, 0, 5, 1, 4, 2, 3], #[1, 3, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9805 in the degree row witness data. -/
noncomputable def m9805 : CheckedMaskMove where
  level := 5
  source := 1486081
  destination := 15276
  witness := ⟨#[6, 0, 5, 2, 3, 1, 4], #[1, 5, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9806 in the degree row witness data. -/
noncomputable def m9806 : CheckedMaskMove where
  level := 5
  source := 1486081
  destination := 15276
  witness := ⟨#[6, 0, 5, 2, 4, 1, 3], #[1, 5, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9807 in the degree row witness data. -/
noncomputable def m9807 : CheckedMaskMove where
  level := 5
  source := 1486097
  destination := 15804
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9808 in the degree row witness data. -/
noncomputable def m9808 : CheckedMaskMove where
  level := 5
  source := 1486097
  destination := 15804
  witness := ⟨#[6, 1, 5, 2, 3, 0, 4], #[5, 1, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9809 in the degree row witness data. -/
noncomputable def m9809 : CheckedMaskMove where
  level := 5
  source := 1486101
  destination := 16316
  witness := ⟨#[3, 2, 6, 0, 4, 1, 5], #[3, 5, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9810 in the degree row witness data. -/
noncomputable def m9810 : CheckedMaskMove where
  level := 5
  source := 1550977
  destination := 3963
  witness := ⟨#[3, 2, 4, 0, 5, 1, 6], #[3, 5, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9811 in the degree row witness data. -/
noncomputable def m9811 : CheckedMaskMove where
  level := 5
  source := 1550977
  destination := 3963
  witness := ⟨#[3, 2, 4, 0, 6, 1, 5], #[3, 5, 1, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9812 in the degree row witness data. -/
noncomputable def m9812 : CheckedMaskMove where
  level := 5
  source := 1550977
  destination := 3963
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9813 in the degree row witness data. -/
noncomputable def m9813 : CheckedMaskMove where
  level := 5
  source := 1550977
  destination := 3963
  witness := ⟨#[3, 2, 6, 0, 4, 1, 5], #[3, 5, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9814 in the degree row witness data. -/
noncomputable def m9814 : CheckedMaskMove where
  level := 5
  source := 1550993
  destination := 3967
  witness := ⟨#[3, 2, 4, 1, 5, 0, 6], #[5, 3, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9815 in the degree row witness data. -/
noncomputable def m9815 : CheckedMaskMove where
  level := 5
  source := 1550993
  destination := 3967
  witness := ⟨#[3, 2, 5, 1, 4, 0, 6], #[5, 3, 1, 0, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9816 in the degree row witness data. -/
noncomputable def m9816 : CheckedMaskMove where
  level := 5
  source := 1550993
  destination := 3967
  witness := ⟨#[3, 2, 5, 1, 6, 0, 4], #[5, 3, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9817 in the degree row witness data. -/
noncomputable def m9817 : CheckedMaskMove where
  level := 5
  source := 1550993
  destination := 3967
  witness := ⟨#[3, 2, 6, 1, 5, 0, 4], #[5, 3, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9818 in the degree row witness data. -/
noncomputable def m9818 : CheckedMaskMove where
  level := 5
  source := 1550997
  destination := 4095
  witness := ⟨#[2, 3, 4, 0, 5, 1, 6], #[3, 5, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9819 in the degree row witness data. -/
noncomputable def m9819 : CheckedMaskMove where
  level := 5
  source := 1550997
  destination := 4095
  witness := ⟨#[2, 3, 4, 0, 6, 1, 5], #[3, 5, 0, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9820 in the degree row witness data. -/
noncomputable def m9820 : CheckedMaskMove where
  level := 5
  source := 1550997
  destination := 4095
  witness := ⟨#[2, 3, 4, 1, 5, 0, 6], #[5, 3, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9821 in the degree row witness data. -/
noncomputable def m9821 : CheckedMaskMove where
  level := 5
  source := 1550997
  destination := 4095
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9822 in the degree row witness data. -/
noncomputable def m9822 : CheckedMaskMove where
  level := 5
  source := 1550997
  destination := 4095
  witness := ⟨#[2, 3, 5, 1, 6, 0, 4], #[5, 3, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9823 in the degree row witness data. -/
noncomputable def m9823 : CheckedMaskMove where
  level := 5
  source := 1550997
  destination := 4095
  witness := ⟨#[2, 3, 6, 0, 4, 1, 5], #[3, 5, 0, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9824 in the degree row witness data. -/
noncomputable def m9824 : CheckedMaskMove where
  level := 5
  source := 1550997
  destination := 4095
  witness := ⟨#[3, 2, 4, 0, 5, 1, 6], #[3, 5, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9825 in the degree row witness data. -/
noncomputable def m9825 : CheckedMaskMove where
  level := 5
  source := 1550997
  destination := 4095
  witness := ⟨#[3, 2, 4, 1, 5, 0, 6], #[5, 3, 1, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9826 in the degree row witness data. -/
noncomputable def m9826 : CheckedMaskMove where
  level := 5
  source := 1550997
  destination := 4095
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9827 in the degree row witness data. -/
noncomputable def m9827 : CheckedMaskMove where
  level := 5
  source := 1551009
  destination := 8125
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9828 in the degree row witness data. -/
noncomputable def m9828 : CheckedMaskMove where
  level := 5
  source := 1551009
  destination := 8125
  witness := ⟨#[2, 3, 5, 1, 6, 0, 4], #[5, 3, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9829 in the degree row witness data. -/
noncomputable def m9829 : CheckedMaskMove where
  level := 5
  source := 1551009
  destination := 8125
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9830 in the degree row witness data. -/
noncomputable def m9830 : CheckedMaskMove where
  level := 5
  source := 1551009
  destination := 8125
  witness := ⟨#[2, 3, 6, 1, 5, 0, 4], #[5, 3, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9831 in the degree row witness data. -/
noncomputable def m9831 : CheckedMaskMove where
  level := 5
  source := 1551009
  destination := 8125
  witness := ⟨#[2, 4, 5, 0, 6, 1, 3], #[3, 5, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9832 in the degree row witness data. -/
noncomputable def m9832 : CheckedMaskMove where
  level := 5
  source := 1551009
  destination := 8125
  witness := ⟨#[2, 4, 5, 1, 6, 0, 3], #[5, 3, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9833 in the degree row witness data. -/
noncomputable def m9833 : CheckedMaskMove where
  level := 5
  source := 1551009
  destination := 8125
  witness := ⟨#[2, 4, 6, 0, 5, 1, 3], #[3, 5, 0, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9834 in the degree row witness data. -/
noncomputable def m9834 : CheckedMaskMove where
  level := 5
  source := 1551009
  destination := 8125
  witness := ⟨#[2, 4, 6, 1, 5, 0, 3], #[5, 3, 0, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9835 in the degree row witness data. -/
noncomputable def m9835 : CheckedMaskMove where
  level := 5
  source := 1551013
  destination := 8127
  witness := ⟨#[2, 3, 5, 0, 6, 1, 4], #[3, 5, 0, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9836 in the degree row witness data. -/
noncomputable def m9836 : CheckedMaskMove where
  level := 5
  source := 1551013
  destination := 8127
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9837 in the degree row witness data. -/
noncomputable def m9837 : CheckedMaskMove where
  level := 5
  source := 1551013
  destination := 8127
  witness := ⟨#[2, 4, 5, 0, 6, 1, 3], #[3, 5, 0, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9838 in the degree row witness data. -/
noncomputable def m9838 : CheckedMaskMove where
  level := 5
  source := 1551013
  destination := 8127
  witness := ⟨#[2, 4, 6, 0, 5, 1, 3], #[3, 5, 0, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9839 in the degree row witness data. -/
noncomputable def m9839 : CheckedMaskMove where
  level := 5
  source := 1551017
  destination := 16317
  witness := ⟨#[2, 3, 6, 0, 4, 1, 5], #[3, 5, 0, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9840 in the degree row witness data. -/
noncomputable def m9840 : CheckedMaskMove where
  level := 5
  source := 1551017
  destination := 16317
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9841 in the degree row witness data. -/
noncomputable def m9841 : CheckedMaskMove where
  level := 5
  source := 1551017
  destination := 16317
  witness := ⟨#[2, 3, 6, 1, 4, 0, 5], #[5, 3, 0, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9842 in the degree row witness data. -/
noncomputable def m9842 : CheckedMaskMove where
  level := 5
  source := 1551017
  destination := 16317
  witness := ⟨#[2, 4, 6, 1, 3, 0, 5], #[5, 3, 0, 4, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9843 in the degree row witness data. -/
noncomputable def m9843 : CheckedMaskMove where
  level := 5
  source := 1551017
  destination := 16317
  witness := ⟨#[2, 4, 6, 1, 5, 0, 3], #[5, 3, 0, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9844 in the degree row witness data. -/
noncomputable def m9844 : CheckedMaskMove where
  level := 5
  source := 1551017
  destination := 16317
  witness := ⟨#[2, 5, 6, 0, 3, 1, 4], #[3, 5, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9845 in the degree row witness data. -/
noncomputable def m9845 : CheckedMaskMove where
  level := 5
  source := 1551017
  destination := 16317
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9846 in the degree row witness data. -/
noncomputable def m9846 : CheckedMaskMove where
  level := 5
  source := 1551017
  destination := 16317
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9847 in the degree row witness data. -/
noncomputable def m9847 : CheckedMaskMove where
  level := 5
  source := 1551489
  destination := 7863
  witness := ⟨#[4, 2, 5, 0, 6, 1, 3], #[3, 5, 1, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9848 in the degree row witness data. -/
noncomputable def m9848 : CheckedMaskMove where
  level := 5
  source := 1551489
  destination := 7863
  witness := ⟨#[4, 2, 6, 0, 5, 1, 3], #[3, 5, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9849 in the degree row witness data. -/
noncomputable def m9849 : CheckedMaskMove where
  level := 5
  source := 1551493
  destination := 7871
  witness := ⟨#[4, 2, 5, 0, 6, 1, 3], #[3, 5, 1, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9850 in the degree row witness data. -/
noncomputable def m9850 : CheckedMaskMove where
  level := 5
  source := 1551493
  destination := 7871
  witness := ⟨#[4, 2, 6, 0, 5, 1, 3], #[3, 5, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9851 in the degree row witness data. -/
noncomputable def m9851 : CheckedMaskMove where
  level := 5
  source := 1551497
  destination := 44859
  witness := ⟨#[3, 2, 6, 0, 4, 1, 5], #[3, 5, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9852 in the degree row witness data. -/
noncomputable def m9852 : CheckedMaskMove where
  level := 5
  source := 1551505
  destination := 7933
  witness := ⟨#[4, 2, 5, 1, 6, 0, 3], #[5, 3, 1, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9853 in the degree row witness data. -/
noncomputable def m9853 : CheckedMaskMove where
  level := 5
  source := 1551505
  destination := 7933
  witness := ⟨#[4, 2, 6, 1, 5, 0, 3], #[5, 3, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9854 in the degree row witness data. -/
noncomputable def m9854 : CheckedMaskMove where
  level := 5
  source := 1551509
  destination := 8127
  witness := ⟨#[3, 2, 5, 0, 6, 1, 4], #[3, 5, 1, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9855 in the degree row witness data. -/
noncomputable def m9855 : CheckedMaskMove where
  level := 5
  source := 1551509
  destination := 8127
  witness := ⟨#[3, 2, 6, 0, 5, 1, 4], #[3, 5, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9856 in the degree row witness data. -/
noncomputable def m9856 : CheckedMaskMove where
  level := 5
  source := 1551513
  destination := 44925
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9857 in the degree row witness data. -/
noncomputable def m9857 : CheckedMaskMove where
  level := 5
  source := 1551617
  destination := 15340
  witness := ⟨#[6, 0, 5, 1, 3, 2, 4], #[1, 3, 5, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9858 in the degree row witness data. -/
noncomputable def m9858 : CheckedMaskMove where
  level := 5
  source := 1551617
  destination := 15340
  witness := ⟨#[6, 0, 5, 1, 4, 2, 3], #[1, 3, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9859 in the degree row witness data. -/
noncomputable def m9859 : CheckedMaskMove where
  level := 5
  source := 1551617
  destination := 15340
  witness := ⟨#[6, 0, 5, 2, 3, 1, 4], #[1, 5, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9860 in the degree row witness data. -/
noncomputable def m9860 : CheckedMaskMove where
  level := 5
  source := 1551617
  destination := 15340
  witness := ⟨#[6, 0, 5, 2, 4, 1, 3], #[1, 5, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9861 in the degree row witness data. -/
noncomputable def m9861 : CheckedMaskMove where
  level := 5
  source := 1551633
  destination := 15805
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9862 in the degree row witness data. -/
noncomputable def m9862 : CheckedMaskMove where
  level := 5
  source := 1551637
  destination := 16317
  witness := ⟨#[3, 2, 6, 0, 4, 1, 5], #[3, 5, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9863 in the degree row witness data. -/
noncomputable def m9863 : CheckedMaskMove where
  level := 5
  source := 1616513
  destination := 42218
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9864 in the degree row witness data. -/
noncomputable def m9864 : CheckedMaskMove where
  level := 5
  source := 1616513
  destination := 42218
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9865 in the degree row witness data. -/
noncomputable def m9865 : CheckedMaskMove where
  level := 5
  source := 1616529
  destination := 42234
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9866 in the degree row witness data. -/
noncomputable def m9866 : CheckedMaskMove where
  level := 5
  source := 1616533
  destination := 42492
  witness := ⟨#[3, 4, 6, 0, 5, 1, 2], #[3, 5, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9867 in the degree row witness data. -/
noncomputable def m9867 : CheckedMaskMove where
  level := 5
  source := 1616533
  destination := 42492
  witness := ⟨#[3, 4, 6, 1, 2, 0, 5], #[5, 3, 4, 0, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9868 in the degree row witness data. -/
noncomputable def m9868 : CheckedMaskMove where
  level := 5
  source := 1616533
  destination := 42492
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9869 in the degree row witness data. -/
noncomputable def m9869 : CheckedMaskMove where
  level := 5
  source := 1616533
  destination := 42492
  witness := ⟨#[4, 3, 6, 1, 2, 0, 5], #[5, 3, 4, 1, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9870 in the degree row witness data. -/
noncomputable def m9870 : CheckedMaskMove where
  level := 5
  source := 1616545
  destination := 44404
  witness := ⟨#[4, 3, 5, 0, 6, 2, 1], #[3, 6, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9871 in the degree row witness data. -/
noncomputable def m9871 : CheckedMaskMove where
  level := 5
  source := 1616545
  destination := 44404
  witness := ⟨#[5, 2, 4, 1, 6, 3, 0], #[6, 3, 1, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9872 in the degree row witness data. -/
noncomputable def m9872 : CheckedMaskMove where
  level := 5
  source := 1616549
  destination := 44412
  witness := ⟨#[3, 4, 6, 0, 5, 1, 2], #[3, 5, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9873 in the degree row witness data. -/
noncomputable def m9873 : CheckedMaskMove where
  level := 5
  source := 1616549
  destination := 44412
  witness := ⟨#[4, 3, 5, 0, 6, 2, 1], #[3, 6, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9874 in the degree row witness data. -/
noncomputable def m9874 : CheckedMaskMove where
  level := 5
  source := 1616553
  destination := 48824
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9875 in the degree row witness data. -/
noncomputable def m9875 : CheckedMaskMove where
  level := 5
  source := 1616553
  destination := 48824
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9876 in the degree row witness data. -/
noncomputable def m9876 : CheckedMaskMove where
  level := 5
  source := 1617025
  destination := 42218
  witness := ⟨#[5, 2, 3, 1, 6, 4, 0], #[6, 3, 1, 2, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9877 in the degree row witness data. -/
noncomputable def m9877 : CheckedMaskMove where
  level := 5
  source := 1617025
  destination := 42218
  witness := ⟨#[5, 2, 4, 0, 6, 3, 1], #[3, 6, 1, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9878 in the degree row witness data. -/
noncomputable def m9878 : CheckedMaskMove where
  level := 5
  source := 1617029
  destination := 42234
  witness := ⟨#[5, 2, 4, 0, 6, 3, 1], #[3, 6, 1, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9879 in the degree row witness data. -/
noncomputable def m9879 : CheckedMaskMove where
  level := 5
  source := 1617033
  destination := 44856
  witness := ⟨#[6, 0, 2, 5, 1, 3, 4], #[1, 4, 2, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9880 in the degree row witness data. -/
noncomputable def m9880 : CheckedMaskMove where
  level := 5
  source := 1617033
  destination := 44856
  witness := ⟨#[6, 0, 3, 4, 1, 2, 5], #[1, 4, 5, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9881 in the degree row witness data. -/
noncomputable def m9881 : CheckedMaskMove where
  level := 5
  source := 1617033
  destination := 44856
  witness := ⟨#[6, 1, 2, 5, 0, 3, 4], #[4, 1, 2, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9882 in the degree row witness data. -/
noncomputable def m9882 : CheckedMaskMove where
  level := 5
  source := 1617033
  destination := 44856
  witness := ⟨#[6, 1, 3, 4, 0, 2, 5], #[4, 1, 5, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9883 in the degree row witness data. -/
noncomputable def m9883 : CheckedMaskMove where
  level := 5
  source := 1617041
  destination := 44404
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9884 in the degree row witness data. -/
noncomputable def m9884 : CheckedMaskMove where
  level := 5
  source := 1617045
  destination := 44412
  witness := ⟨#[3, 4, 5, 0, 6, 2, 1], #[3, 6, 5, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9885 in the degree row witness data. -/
noncomputable def m9885 : CheckedMaskMove where
  level := 5
  source := 1617045
  destination := 44412
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9886 in the degree row witness data. -/
noncomputable def m9886 : CheckedMaskMove where
  level := 5
  source := 1617049
  destination := 61112
  witness := ⟨#[1, 5, 4, 0, 6, 3, 2], #[3, 0, 6, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9887 in the degree row witness data. -/
noncomputable def m9887 : CheckedMaskMove where
  level := 5
  source := 1617049
  destination := 61112
  witness := ⟨#[1, 6, 4, 0, 5, 3, 2], #[3, 0, 6, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9888 in the degree row witness data. -/
noncomputable def m9888 : CheckedMaskMove where
  level := 5
  source := 1617049
  destination := 61112
  witness := ⟨#[5, 1, 4, 3, 2, 0, 6], #[5, 1, 4, 3, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9889 in the degree row witness data. -/
noncomputable def m9889 : CheckedMaskMove where
  level := 5
  source := 1617153
  destination := 43814
  witness := ⟨#[6, 0, 1, 4, 3, 5, 2], #[1, 2, 6, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9890 in the degree row witness data. -/
noncomputable def m9890 : CheckedMaskMove where
  level := 5
  source := 1617153
  destination := 43814
  witness := ⟨#[6, 0, 1, 5, 2, 4, 3], #[1, 2, 4, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9891 in the degree row witness data. -/
noncomputable def m9891 : CheckedMaskMove where
  level := 5
  source := 1617169
  destination := 44472
  witness := ⟨#[6, 1, 5, 2, 3, 0, 4], #[5, 1, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9892 in the degree row witness data. -/
noncomputable def m9892 : CheckedMaskMove where
  level := 5
  source := 1617173
  destination := 48824
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9893 in the degree row witness data. -/
noncomputable def m9893 : CheckedMaskMove where
  level := 5
  source := 1682049
  destination := 42219
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9894 in the degree row witness data. -/
noncomputable def m9894 : CheckedMaskMove where
  level := 5
  source := 1682049
  destination := 42219
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9895 in the degree row witness data. -/
noncomputable def m9895 : CheckedMaskMove where
  level := 5
  source := 1682065
  destination := 42235
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9896 in the degree row witness data. -/
noncomputable def m9896 : CheckedMaskMove where
  level := 5
  source := 1682069
  destination := 42493
  witness := ⟨#[3, 4, 6, 0, 5, 1, 2], #[3, 5, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9897 in the degree row witness data. -/
noncomputable def m9897 : CheckedMaskMove where
  level := 5
  source := 1682069
  destination := 42493
  witness := ⟨#[3, 4, 6, 1, 2, 0, 5], #[5, 3, 4, 0, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9898 in the degree row witness data. -/
noncomputable def m9898 : CheckedMaskMove where
  level := 5
  source := 1682069
  destination := 42493
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9899 in the degree row witness data. -/
noncomputable def m9899 : CheckedMaskMove where
  level := 5
  source := 1682069
  destination := 42493
  witness := ⟨#[4, 3, 6, 1, 2, 0, 5], #[5, 3, 4, 1, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9900 in the degree row witness data. -/
noncomputable def m9900 : CheckedMaskMove where
  level := 5
  source := 1682081
  destination := 44406
  witness := ⟨#[4, 3, 5, 0, 6, 2, 1], #[3, 6, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9901 in the degree row witness data. -/
noncomputable def m9901 : CheckedMaskMove where
  level := 5
  source := 1682085
  destination := 44413
  witness := ⟨#[3, 4, 6, 0, 5, 1, 2], #[3, 5, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9902 in the degree row witness data. -/
noncomputable def m9902 : CheckedMaskMove where
  level := 5
  source := 1682089
  destination := 48825
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9903 in the degree row witness data. -/
noncomputable def m9903 : CheckedMaskMove where
  level := 5
  source := 1682089
  destination := 48825
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9904 in the degree row witness data. -/
noncomputable def m9904 : CheckedMaskMove where
  level := 5
  source := 1682561
  destination := 42222
  witness := ⟨#[5, 2, 4, 0, 6, 3, 1], #[3, 6, 1, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9905 in the degree row witness data. -/
noncomputable def m9905 : CheckedMaskMove where
  level := 5
  source := 1682565
  destination := 42238
  witness := ⟨#[4, 3, 5, 0, 6, 2, 1], #[3, 6, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9906 in the degree row witness data. -/
noncomputable def m9906 : CheckedMaskMove where
  level := 5
  source := 1682565
  destination := 42238
  witness := ⟨#[5, 2, 4, 0, 6, 3, 1], #[3, 6, 1, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9907 in the degree row witness data. -/
noncomputable def m9907 : CheckedMaskMove where
  level := 5
  source := 1682569
  destination := 48820
  witness := ⟨#[6, 0, 4, 3, 1, 2, 5], #[1, 4, 5, 3, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9908 in the degree row witness data. -/
noncomputable def m9908 : CheckedMaskMove where
  level := 5
  source := 1682569
  destination := 48820
  witness := ⟨#[6, 1, 4, 3, 0, 2, 5], #[4, 1, 5, 3, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9909 in the degree row witness data. -/
noncomputable def m9909 : CheckedMaskMove where
  level := 5
  source := 1682577
  destination := 44405
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9910 in the degree row witness data. -/
noncomputable def m9910 : CheckedMaskMove where
  level := 5
  source := 1682581
  destination := 44413
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9911 in the degree row witness data. -/
noncomputable def m9911 : CheckedMaskMove where
  level := 5
  source := 1682585
  destination := 61116
  witness := ⟨#[1, 5, 4, 0, 6, 3, 2], #[3, 0, 6, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9912 in the degree row witness data. -/
noncomputable def m9912 : CheckedMaskMove where
  level := 5
  source := 1682585
  destination := 61116
  witness := ⟨#[1, 6, 4, 0, 5, 3, 2], #[3, 0, 6, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9913 in the degree row witness data. -/
noncomputable def m9913 : CheckedMaskMove where
  level := 5
  source := 1682585
  destination := 61116
  witness := ⟨#[5, 1, 4, 3, 2, 0, 6], #[5, 1, 4, 3, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9914 in the degree row witness data. -/
noncomputable def m9914 : CheckedMaskMove where
  level := 5
  source := 1682689
  destination := 43884
  witness := ⟨#[6, 0, 5, 1, 4, 2, 3], #[1, 3, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9915 in the degree row witness data. -/
noncomputable def m9915 : CheckedMaskMove where
  level := 5
  source := 1682689
  destination := 43884
  witness := ⟨#[6, 0, 5, 2, 3, 1, 4], #[1, 5, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9916 in the degree row witness data. -/
noncomputable def m9916 : CheckedMaskMove where
  level := 5
  source := 1682705
  destination := 44474
  witness := ⟨#[6, 1, 5, 2, 3, 0, 4], #[5, 1, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9917 in the degree row witness data. -/
noncomputable def m9917 : CheckedMaskMove where
  level := 5
  source := 1682709
  destination := 48825
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9918 in the degree row witness data. -/
noncomputable def m9918 : CheckedMaskMove where
  level := 5
  source := 1747585
  destination := 42222
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9919 in the degree row witness data. -/
noncomputable def m9919 : CheckedMaskMove where
  level := 5
  source := 1747601
  destination := 42486
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9920 in the degree row witness data. -/
noncomputable def m9920 : CheckedMaskMove where
  level := 5
  source := 1747601
  destination := 42486
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9921 in the degree row witness data. -/
noncomputable def m9921 : CheckedMaskMove where
  level := 5
  source := 1747605
  destination := 42494
  witness := ⟨#[3, 4, 6, 0, 5, 1, 2], #[3, 5, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9922 in the degree row witness data. -/
noncomputable def m9922 : CheckedMaskMove where
  level := 5
  source := 1747605
  destination := 42494
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9923 in the degree row witness data. -/
noncomputable def m9923 : CheckedMaskMove where
  level := 5
  source := 1747617
  destination := 44405
  witness := ⟨#[4, 3, 5, 0, 6, 2, 1], #[3, 6, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9924 in the degree row witness data. -/
noncomputable def m9924 : CheckedMaskMove where
  level := 5
  source := 1747617
  destination := 44405
  witness := ⟨#[5, 2, 4, 1, 6, 3, 0], #[6, 3, 1, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9925 in the degree row witness data. -/
noncomputable def m9925 : CheckedMaskMove where
  level := 5
  source := 1747621
  destination := 44413
  witness := ⟨#[4, 3, 5, 0, 6, 2, 1], #[3, 6, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9926 in the degree row witness data. -/
noncomputable def m9926 : CheckedMaskMove where
  level := 5
  source := 1747625
  destination := 48828
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9927 in the degree row witness data. -/
noncomputable def m9927 : CheckedMaskMove where
  level := 5
  source := 1748097
  destination := 42219
  witness := ⟨#[5, 2, 3, 1, 6, 4, 0], #[6, 3, 1, 2, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9928 in the degree row witness data. -/
noncomputable def m9928 : CheckedMaskMove where
  level := 5
  source := 1748097
  destination := 42219
  witness := ⟨#[5, 2, 4, 0, 6, 3, 1], #[3, 6, 1, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9929 in the degree row witness data. -/
noncomputable def m9929 : CheckedMaskMove where
  level := 5
  source := 1748101
  destination := 42235
  witness := ⟨#[5, 2, 4, 0, 6, 3, 1], #[3, 6, 1, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9930 in the degree row witness data. -/
noncomputable def m9930 : CheckedMaskMove where
  level := 5
  source := 1748105
  destination := 59065
  witness := ⟨#[2, 5, 3, 1, 6, 4, 0], #[6, 3, 0, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9931 in the degree row witness data. -/
noncomputable def m9931 : CheckedMaskMove where
  level := 5
  source := 1748105
  destination := 59065
  witness := ⟨#[2, 5, 4, 0, 6, 3, 1], #[3, 6, 0, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9932 in the degree row witness data. -/
noncomputable def m9932 : CheckedMaskMove where
  level := 5
  source := 1748105
  destination := 59065
  witness := ⟨#[2, 6, 3, 1, 5, 4, 0], #[6, 3, 0, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9933 in the degree row witness data. -/
noncomputable def m9933 : CheckedMaskMove where
  level := 5
  source := 1748105
  destination := 59065
  witness := ⟨#[2, 6, 4, 0, 5, 3, 1], #[3, 6, 0, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9934 in the degree row witness data. -/
noncomputable def m9934 : CheckedMaskMove where
  level := 5
  source := 1748113
  destination := 44406
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9935 in the degree row witness data. -/
noncomputable def m9935 : CheckedMaskMove where
  level := 5
  source := 1748117
  destination := 44413
  witness := ⟨#[3, 4, 5, 0, 6, 2, 1], #[3, 6, 5, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9936 in the degree row witness data. -/
noncomputable def m9936 : CheckedMaskMove where
  level := 5
  source := 1748121
  destination := 61113
  witness := ⟨#[2, 5, 4, 0, 6, 3, 1], #[3, 6, 0, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9937 in the degree row witness data. -/
noncomputable def m9937 : CheckedMaskMove where
  level := 5
  source := 1748121
  destination := 61113
  witness := ⟨#[2, 6, 4, 0, 5, 3, 1], #[3, 6, 0, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9938 in the degree row witness data. -/
noncomputable def m9938 : CheckedMaskMove where
  level := 5
  source := 1748225
  destination := 43889
  witness := ⟨#[6, 0, 3, 2, 5, 4, 1], #[1, 6, 3, 2, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9939 in the degree row witness data. -/
noncomputable def m9939 : CheckedMaskMove where
  level := 5
  source := 1748241
  destination := 48564
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9940 in the degree row witness data. -/
noncomputable def m9940 : CheckedMaskMove where
  level := 5
  source := 1748241
  destination := 48564
  witness := ⟨#[6, 1, 5, 2, 4, 0, 3], #[5, 1, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9941 in the degree row witness data. -/
noncomputable def m9941 : CheckedMaskMove where
  level := 5
  source := 1748245
  destination := 48828
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9942 in the degree row witness data. -/
noncomputable def m9942 : CheckedMaskMove where
  level := 5
  source := 1813121
  destination := 42223
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9943 in the degree row witness data. -/
noncomputable def m9943 : CheckedMaskMove where
  level := 5
  source := 1813137
  destination := 42487
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9944 in the degree row witness data. -/
noncomputable def m9944 : CheckedMaskMove where
  level := 5
  source := 1813137
  destination := 42487
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9945 in the degree row witness data. -/
noncomputable def m9945 : CheckedMaskMove where
  level := 5
  source := 1813141
  destination := 42495
  witness := ⟨#[3, 4, 6, 0, 5, 1, 2], #[3, 5, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9946 in the degree row witness data. -/
noncomputable def m9946 : CheckedMaskMove where
  level := 5
  source := 1813141
  destination := 42495
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9947 in the degree row witness data. -/
noncomputable def m9947 : CheckedMaskMove where
  level := 5
  source := 1813153
  destination := 44407
  witness := ⟨#[4, 3, 5, 0, 6, 2, 1], #[3, 6, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9948 in the degree row witness data. -/
noncomputable def m9948 : CheckedMaskMove where
  level := 5
  source := 1813157
  destination := 44415
  witness := ⟨#[3, 4, 6, 0, 5, 1, 2], #[3, 5, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9949 in the degree row witness data. -/
noncomputable def m9949 : CheckedMaskMove where
  level := 5
  source := 1813157
  destination := 44415
  witness := ⟨#[4, 3, 5, 0, 6, 2, 1], #[3, 6, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9950 in the degree row witness data. -/
noncomputable def m9950 : CheckedMaskMove where
  level := 5
  source := 1813161
  destination := 48829
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9951 in the degree row witness data. -/
noncomputable def m9951 : CheckedMaskMove where
  level := 5
  source := 1813633
  destination := 42223
  witness := ⟨#[5, 2, 4, 0, 6, 3, 1], #[3, 6, 1, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9952 in the degree row witness data. -/
noncomputable def m9952 : CheckedMaskMove where
  level := 5
  source := 1813637
  destination := 42239
  witness := ⟨#[4, 3, 5, 0, 6, 2, 1], #[3, 6, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9953 in the degree row witness data. -/
noncomputable def m9953 : CheckedMaskMove where
  level := 5
  source := 1813637
  destination := 42239
  witness := ⟨#[5, 2, 4, 0, 6, 3, 1], #[3, 6, 1, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9954 in the degree row witness data. -/
noncomputable def m9954 : CheckedMaskMove where
  level := 5
  source := 1813641
  destination := 59069
  witness := ⟨#[2, 5, 4, 0, 6, 3, 1], #[3, 6, 0, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9955 in the degree row witness data. -/
noncomputable def m9955 : CheckedMaskMove where
  level := 5
  source := 1813641
  destination := 59069
  witness := ⟨#[2, 6, 4, 0, 5, 3, 1], #[3, 6, 0, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9956 in the degree row witness data. -/
noncomputable def m9956 : CheckedMaskMove where
  level := 5
  source := 1813649
  destination := 44407
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9957 in the degree row witness data. -/
noncomputable def m9957 : CheckedMaskMove where
  level := 5
  source := 1813653
  destination := 44415
  witness := ⟨#[3, 4, 5, 0, 6, 2, 1], #[3, 6, 5, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9958 in the degree row witness data. -/
noncomputable def m9958 : CheckedMaskMove where
  level := 5
  source := 1813653
  destination := 44415
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9959 in the degree row witness data. -/
noncomputable def m9959 : CheckedMaskMove where
  level := 5
  source := 1813657
  destination := 61117
  witness := ⟨#[2, 5, 4, 0, 6, 3, 1], #[3, 6, 0, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9960 in the degree row witness data. -/
noncomputable def m9960 : CheckedMaskMove where
  level := 5
  source := 1813657
  destination := 61117
  witness := ⟨#[2, 6, 4, 0, 5, 3, 1], #[3, 6, 0, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9961 in the degree row witness data. -/
noncomputable def m9961 : CheckedMaskMove where
  level := 5
  source := 1813761
  destination := 44012
  witness := ⟨#[6, 0, 5, 1, 4, 2, 3], #[1, 3, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9962 in the degree row witness data. -/
noncomputable def m9962 : CheckedMaskMove where
  level := 5
  source := 1813777
  destination := 48565
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9963 in the degree row witness data. -/
noncomputable def m9963 : CheckedMaskMove where
  level := 5
  source := 1813781
  destination := 48829
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9964 in the degree row witness data. -/
noncomputable def m9964 : CheckedMaskMove where
  level := 5
  source := 1878657
  destination := 42222
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9965 in the degree row witness data. -/
noncomputable def m9965 : CheckedMaskMove where
  level := 5
  source := 1878673
  destination := 42238
  witness := ⟨#[4, 3, 6, 1, 2, 0, 5], #[5, 3, 4, 1, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9966 in the degree row witness data. -/
noncomputable def m9966 : CheckedMaskMove where
  level := 5
  source := 1878673
  destination := 42238
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9967 in the degree row witness data. -/
noncomputable def m9967 : CheckedMaskMove where
  level := 5
  source := 1878677
  destination := 42494
  witness := ⟨#[3, 4, 6, 1, 2, 0, 5], #[5, 3, 4, 0, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9968 in the degree row witness data. -/
noncomputable def m9968 : CheckedMaskMove where
  level := 5
  source := 1878677
  destination := 42494
  witness := ⟨#[4, 3, 6, 1, 2, 0, 5], #[5, 3, 4, 1, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9969 in the degree row witness data. -/
noncomputable def m9969 : CheckedMaskMove where
  level := 5
  source := 1878689
  destination := 44858
  witness := ⟨#[3, 4, 6, 1, 5, 0, 2], #[5, 3, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9970 in the degree row witness data. -/
noncomputable def m9970 : CheckedMaskMove where
  level := 5
  source := 1878693
  destination := 44924
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9971 in the degree row witness data. -/
noncomputable def m9971 : CheckedMaskMove where
  level := 5
  source := 1878693
  destination := 44924
  witness := ⟨#[3, 4, 6, 0, 5, 1, 2], #[3, 5, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9972 in the degree row witness data. -/
noncomputable def m9972 : CheckedMaskMove where
  level := 5
  source := 1878697
  destination := 48828
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9973 in the degree row witness data. -/
noncomputable def m9973 : CheckedMaskMove where
  level := 5
  source := 1879169
  destination := 43892
  witness := ⟨#[6, 0, 4, 3, 2, 1, 5], #[1, 5, 4, 3, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9974 in the degree row witness data. -/
noncomputable def m9974 : CheckedMaskMove where
  level := 5
  source := 1879173
  destination := 44474
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9975 in the degree row witness data. -/
noncomputable def m9975 : CheckedMaskMove where
  level := 5
  source := 1879177
  destination := 44858
  witness := ⟨#[6, 1, 3, 4, 0, 2, 5], #[4, 1, 5, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9976 in the degree row witness data. -/
noncomputable def m9976 : CheckedMaskMove where
  level := 5
  source := 1879185
  destination := 44412
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9977 in the degree row witness data. -/
noncomputable def m9977 : CheckedMaskMove where
  level := 5
  source := 1879185
  destination := 44412
  witness := ⟨#[6, 1, 5, 2, 3, 0, 4], #[5, 1, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9978 in the degree row witness data. -/
noncomputable def m9978 : CheckedMaskMove where
  level := 5
  source := 1879189
  destination := 44924
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9979 in the degree row witness data. -/
noncomputable def m9979 : CheckedMaskMove where
  level := 5
  source := 1879189
  destination := 44924
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9980 in the degree row witness data. -/
noncomputable def m9980 : CheckedMaskMove where
  level := 5
  source := 1879193
  destination := 61113
  witness := ⟨#[5, 2, 4, 3, 1, 0, 6], #[5, 4, 1, 3, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9981 in the degree row witness data. -/
noncomputable def m9981 : CheckedMaskMove where
  level := 5
  source := 1879297
  destination := 43889
  witness := ⟨#[6, 0, 3, 4, 1, 2, 5], #[1, 4, 5, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9982 in the degree row witness data. -/
noncomputable def m9982 : CheckedMaskMove where
  level := 5
  source := 1879313
  destination := 44476
  witness := ⟨#[6, 1, 5, 2, 3, 0, 4], #[5, 1, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9983 in the degree row witness data. -/
noncomputable def m9983 : CheckedMaskMove where
  level := 5
  source := 1879317
  destination := 48828
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9984 in the degree row witness data. -/
noncomputable def m9984 : CheckedMaskMove where
  level := 5
  source := 1944193
  destination := 42223
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9985 in the degree row witness data. -/
noncomputable def m9985 : CheckedMaskMove where
  level := 5
  source := 1944209
  destination := 42239
  witness := ⟨#[4, 3, 6, 1, 2, 0, 5], #[5, 3, 4, 1, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9986 in the degree row witness data. -/
noncomputable def m9986 : CheckedMaskMove where
  level := 5
  source := 1944209
  destination := 42239
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9987 in the degree row witness data. -/
noncomputable def m9987 : CheckedMaskMove where
  level := 5
  source := 1944213
  destination := 42495
  witness := ⟨#[3, 4, 6, 1, 2, 0, 5], #[5, 3, 4, 0, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9988 in the degree row witness data. -/
noncomputable def m9988 : CheckedMaskMove where
  level := 5
  source := 1944213
  destination := 42495
  witness := ⟨#[4, 3, 6, 1, 2, 0, 5], #[5, 3, 4, 1, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9989 in the degree row witness data. -/
noncomputable def m9989 : CheckedMaskMove where
  level := 5
  source := 1944225
  destination := 44859
  witness := ⟨#[3, 4, 6, 1, 5, 0, 2], #[5, 3, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9990 in the degree row witness data. -/
noncomputable def m9990 : CheckedMaskMove where
  level := 5
  source := 1944229
  destination := 44925
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9991 in the degree row witness data. -/
noncomputable def m9991 : CheckedMaskMove where
  level := 5
  source := 1944229
  destination := 44925
  witness := ⟨#[3, 4, 6, 0, 5, 1, 2], #[3, 5, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9992 in the degree row witness data. -/
noncomputable def m9992 : CheckedMaskMove where
  level := 5
  source := 1944233
  destination := 48829
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9993 in the degree row witness data. -/
noncomputable def m9993 : CheckedMaskMove where
  level := 5
  source := 1944705
  destination := 44010
  witness := ⟨#[6, 0, 5, 2, 3, 1, 4], #[1, 5, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9994 in the degree row witness data. -/
noncomputable def m9994 : CheckedMaskMove where
  level := 5
  source := 1944709
  destination := 44475
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9995 in the degree row witness data. -/
noncomputable def m9995 : CheckedMaskMove where
  level := 5
  source := 1944713
  destination := 48822
  witness := ⟨#[6, 1, 4, 3, 0, 2, 5], #[4, 1, 5, 3, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9996 in the degree row witness data. -/
noncomputable def m9996 : CheckedMaskMove where
  level := 5
  source := 1944721
  destination := 44413
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9997 in the degree row witness data. -/
noncomputable def m9997 : CheckedMaskMove where
  level := 5
  source := 1944725
  destination := 44925
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9998 in the degree row witness data. -/
noncomputable def m9998 : CheckedMaskMove where
  level := 5
  source := 1944725
  destination := 44925
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9999 in the degree row witness data. -/
noncomputable def m9999 : CheckedMaskMove where
  level := 5
  source := 1944729
  destination := 61117
  witness := ⟨#[5, 2, 4, 3, 1, 0, 6], #[5, 4, 1, 3, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end

/- ENReplay.RowMoves000325.P025 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 10000 in the degree row witness data. -/
noncomputable def m10000 : CheckedMaskMove where
  level := 5
  source := 1944833
  destination := 44012
  witness := ⟨#[6, 0, 5, 2, 3, 1, 4], #[1, 5, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10001 in the degree row witness data. -/
noncomputable def m10001 : CheckedMaskMove where
  level := 5
  source := 1944849
  destination := 44478
  witness := ⟨#[6, 1, 5, 2, 3, 0, 4], #[5, 1, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10002 in the degree row witness data. -/
noncomputable def m10002 : CheckedMaskMove where
  level := 5
  source := 1944853
  destination := 48829
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10003 in the degree row witness data. -/
noncomputable def m10003 : CheckedMaskMove where
  level := 5
  source := 2009729
  destination := 42478
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10004 in the degree row witness data. -/
noncomputable def m10004 : CheckedMaskMove where
  level := 5
  source := 2009729
  destination := 42478
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10005 in the degree row witness data. -/
noncomputable def m10005 : CheckedMaskMove where
  level := 5
  source := 2009729
  destination := 42478
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10006 in the degree row witness data. -/
noncomputable def m10006 : CheckedMaskMove where
  level := 5
  source := 2009745
  destination := 42494
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10007 in the degree row witness data. -/
noncomputable def m10007 : CheckedMaskMove where
  level := 5
  source := 2009745
  destination := 42494
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10008 in the degree row witness data. -/
noncomputable def m10008 : CheckedMaskMove where
  level := 5
  source := 2009749
  destination := 43006
  witness := ⟨#[2, 5, 6, 0, 3, 1, 4], #[3, 5, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10009 in the degree row witness data. -/
noncomputable def m10009 : CheckedMaskMove where
  level := 5
  source := 2009749
  destination := 43006
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10010 in the degree row witness data. -/
noncomputable def m10010 : CheckedMaskMove where
  level := 5
  source := 2009749
  destination := 43006
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10011 in the degree row witness data. -/
noncomputable def m10011 : CheckedMaskMove where
  level := 5
  source := 2009749
  destination := 43006
  witness := ⟨#[3, 4, 6, 0, 2, 1, 5], #[3, 5, 4, 0, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10012 in the degree row witness data. -/
noncomputable def m10012 : CheckedMaskMove where
  level := 5
  source := 2009749
  destination := 43006
  witness := ⟨#[3, 4, 6, 1, 5, 0, 2], #[5, 3, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10013 in the degree row witness data. -/
noncomputable def m10013 : CheckedMaskMove where
  level := 5
  source := 2009749
  destination := 43006
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10014 in the degree row witness data. -/
noncomputable def m10014 : CheckedMaskMove where
  level := 5
  source := 2009749
  destination := 43006
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10015 in the degree row witness data. -/
noncomputable def m10015 : CheckedMaskMove where
  level := 5
  source := 2009749
  destination := 43006
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10016 in the degree row witness data. -/
noncomputable def m10016 : CheckedMaskMove where
  level := 5
  source := 2009761
  destination := 44922
  witness := ⟨#[3, 4, 6, 0, 5, 1, 2], #[3, 5, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10017 in the degree row witness data. -/
noncomputable def m10017 : CheckedMaskMove where
  level := 5
  source := 2009761
  destination := 44922
  witness := ⟨#[3, 4, 6, 1, 5, 0, 2], #[5, 3, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10018 in the degree row witness data. -/
noncomputable def m10018 : CheckedMaskMove where
  level := 5
  source := 2009765
  destination := 44926
  witness := ⟨#[3, 4, 6, 0, 5, 1, 2], #[3, 5, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10019 in the degree row witness data. -/
noncomputable def m10019 : CheckedMaskMove where
  level := 5
  source := 2009769
  destination := 49084
  witness := ⟨#[2, 5, 6, 0, 3, 1, 4], #[3, 5, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10020 in the degree row witness data. -/
noncomputable def m10020 : CheckedMaskMove where
  level := 5
  source := 2009769
  destination := 49084
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10021 in the degree row witness data. -/
noncomputable def m10021 : CheckedMaskMove where
  level := 5
  source := 2009769
  destination := 49084
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10022 in the degree row witness data. -/
noncomputable def m10022 : CheckedMaskMove where
  level := 5
  source := 2009769
  destination := 49084
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10023 in the degree row witness data. -/
noncomputable def m10023 : CheckedMaskMove where
  level := 5
  source := 2010241
  destination := 44462
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10024 in the degree row witness data. -/
noncomputable def m10024 : CheckedMaskMove where
  level := 5
  source := 2010245
  destination := 44478
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10025 in the degree row witness data. -/
noncomputable def m10025 : CheckedMaskMove where
  level := 5
  source := 2010249
  destination := 111982
  witness := ⟨#[5, 3, 6, 0, 2, 1, 4], #[3, 5, 4, 1, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10026 in the degree row witness data. -/
noncomputable def m10026 : CheckedMaskMove where
  level := 5
  source := 2010249
  destination := 111982
  witness := ⟨#[6, 1, 5, 2, 0, 3, 4], #[4, 1, 3, 5, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10027 in the degree row witness data. -/
noncomputable def m10027 : CheckedMaskMove where
  level := 5
  source := 2010257
  destination := 44540
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10028 in the degree row witness data. -/
noncomputable def m10028 : CheckedMaskMove where
  level := 5
  source := 2010261
  destination := 44926
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10029 in the degree row witness data. -/
noncomputable def m10029 : CheckedMaskMove where
  level := 5
  source := 2010265
  destination := 112122
  witness := ⟨#[3, 5, 6, 0, 4, 1, 2], #[3, 5, 6, 0, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10030 in the degree row witness data. -/
noncomputable def m10030 : CheckedMaskMove where
  level := 5
  source := 2010265
  destination := 112122
  witness := ⟨#[5, 3, 6, 1, 2, 0, 4], #[5, 3, 4, 1, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10031 in the degree row witness data. -/
noncomputable def m10031 : CheckedMaskMove where
  level := 5
  source := 2010369
  destination := 48044
  witness := ⟨#[6, 0, 5, 1, 3, 2, 4], #[1, 3, 5, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10032 in the degree row witness data. -/
noncomputable def m10032 : CheckedMaskMove where
  level := 5
  source := 2010369
  destination := 48044
  witness := ⟨#[6, 0, 5, 1, 4, 2, 3], #[1, 3, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10033 in the degree row witness data. -/
noncomputable def m10033 : CheckedMaskMove where
  level := 5
  source := 2010369
  destination := 48044
  witness := ⟨#[6, 0, 5, 2, 3, 1, 4], #[1, 5, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10034 in the degree row witness data. -/
noncomputable def m10034 : CheckedMaskMove where
  level := 5
  source := 2010369
  destination := 48044
  witness := ⟨#[6, 0, 5, 2, 4, 1, 3], #[1, 5, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10035 in the degree row witness data. -/
noncomputable def m10035 : CheckedMaskMove where
  level := 5
  source := 2010385
  destination := 48572
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10036 in the degree row witness data. -/
noncomputable def m10036 : CheckedMaskMove where
  level := 5
  source := 2010385
  destination := 48572
  witness := ⟨#[6, 1, 5, 2, 3, 0, 4], #[5, 1, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10037 in the degree row witness data. -/
noncomputable def m10037 : CheckedMaskMove where
  level := 5
  source := 2010389
  destination := 49084
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10038 in the degree row witness data. -/
noncomputable def m10038 : CheckedMaskMove where
  level := 5
  source := 2075265
  destination := 42479
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10039 in the degree row witness data. -/
noncomputable def m10039 : CheckedMaskMove where
  level := 5
  source := 2075265
  destination := 42479
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10040 in the degree row witness data. -/
noncomputable def m10040 : CheckedMaskMove where
  level := 5
  source := 2075265
  destination := 42479
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10041 in the degree row witness data. -/
noncomputable def m10041 : CheckedMaskMove where
  level := 5
  source := 2075281
  destination := 42495
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10042 in the degree row witness data. -/
noncomputable def m10042 : CheckedMaskMove where
  level := 5
  source := 2075281
  destination := 42495
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10043 in the degree row witness data. -/
noncomputable def m10043 : CheckedMaskMove where
  level := 5
  source := 2075285
  destination := 43007
  witness := ⟨#[2, 5, 6, 0, 3, 1, 4], #[3, 5, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10044 in the degree row witness data. -/
noncomputable def m10044 : CheckedMaskMove where
  level := 5
  source := 2075285
  destination := 43007
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10045 in the degree row witness data. -/
noncomputable def m10045 : CheckedMaskMove where
  level := 5
  source := 2075285
  destination := 43007
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10046 in the degree row witness data. -/
noncomputable def m10046 : CheckedMaskMove where
  level := 5
  source := 2075285
  destination := 43007
  witness := ⟨#[3, 4, 6, 0, 2, 1, 5], #[3, 5, 4, 0, 1, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10047 in the degree row witness data. -/
noncomputable def m10047 : CheckedMaskMove where
  level := 5
  source := 2075285
  destination := 43007
  witness := ⟨#[3, 4, 6, 1, 5, 0, 2], #[5, 3, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10048 in the degree row witness data. -/
noncomputable def m10048 : CheckedMaskMove where
  level := 5
  source := 2075285
  destination := 43007
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10049 in the degree row witness data. -/
noncomputable def m10049 : CheckedMaskMove where
  level := 5
  source := 2075285
  destination := 43007
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10050 in the degree row witness data. -/
noncomputable def m10050 : CheckedMaskMove where
  level := 5
  source := 2075285
  destination := 43007
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10051 in the degree row witness data. -/
noncomputable def m10051 : CheckedMaskMove where
  level := 5
  source := 2075297
  destination := 44923
  witness := ⟨#[3, 4, 6, 0, 5, 1, 2], #[3, 5, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10052 in the degree row witness data. -/
noncomputable def m10052 : CheckedMaskMove where
  level := 5
  source := 2075297
  destination := 44923
  witness := ⟨#[3, 4, 6, 1, 5, 0, 2], #[5, 3, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10053 in the degree row witness data. -/
noncomputable def m10053 : CheckedMaskMove where
  level := 5
  source := 2075301
  destination := 44927
  witness := ⟨#[3, 4, 6, 0, 5, 1, 2], #[3, 5, 6, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10054 in the degree row witness data. -/
noncomputable def m10054 : CheckedMaskMove where
  level := 5
  source := 2075305
  destination := 49085
  witness := ⟨#[2, 5, 6, 0, 3, 1, 4], #[3, 5, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10055 in the degree row witness data. -/
noncomputable def m10055 : CheckedMaskMove where
  level := 5
  source := 2075305
  destination := 49085
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10056 in the degree row witness data. -/
noncomputable def m10056 : CheckedMaskMove where
  level := 5
  source := 2075305
  destination := 49085
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10057 in the degree row witness data. -/
noncomputable def m10057 : CheckedMaskMove where
  level := 5
  source := 2075305
  destination := 49085
  witness := ⟨#[2, 5, 6, 1, 4, 0, 3], #[5, 3, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10058 in the degree row witness data. -/
noncomputable def m10058 : CheckedMaskMove where
  level := 5
  source := 2075777
  destination := 44463
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10059 in the degree row witness data. -/
noncomputable def m10059 : CheckedMaskMove where
  level := 5
  source := 2075781
  destination := 44479
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10060 in the degree row witness data. -/
noncomputable def m10060 : CheckedMaskMove where
  level := 5
  source := 2075785
  destination := 111983
  witness := ⟨#[5, 3, 6, 0, 2, 1, 4], #[3, 5, 4, 1, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10061 in the degree row witness data. -/
noncomputable def m10061 : CheckedMaskMove where
  level := 5
  source := 2075793
  destination := 44541
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10062 in the degree row witness data. -/
noncomputable def m10062 : CheckedMaskMove where
  level := 5
  source := 2075797
  destination := 44927
  witness := ⟨#[4, 3, 6, 0, 5, 1, 2], #[3, 5, 6, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10063 in the degree row witness data. -/
noncomputable def m10063 : CheckedMaskMove where
  level := 5
  source := 2075801
  destination := 112123
  witness := ⟨#[3, 5, 6, 0, 4, 1, 2], #[3, 5, 6, 0, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10064 in the degree row witness data. -/
noncomputable def m10064 : CheckedMaskMove where
  level := 5
  source := 2075801
  destination := 112123
  witness := ⟨#[5, 3, 6, 1, 2, 0, 4], #[5, 3, 4, 1, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10065 in the degree row witness data. -/
noncomputable def m10065 : CheckedMaskMove where
  level := 5
  source := 2075905
  destination := 48108
  witness := ⟨#[6, 0, 5, 1, 3, 2, 4], #[1, 3, 5, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10066 in the degree row witness data. -/
noncomputable def m10066 : CheckedMaskMove where
  level := 5
  source := 2075905
  destination := 48108
  witness := ⟨#[6, 0, 5, 1, 4, 2, 3], #[1, 3, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10067 in the degree row witness data. -/
noncomputable def m10067 : CheckedMaskMove where
  level := 5
  source := 2075905
  destination := 48108
  witness := ⟨#[6, 0, 5, 2, 3, 1, 4], #[1, 5, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10068 in the degree row witness data. -/
noncomputable def m10068 : CheckedMaskMove where
  level := 5
  source := 2075905
  destination := 48108
  witness := ⟨#[6, 0, 5, 2, 4, 1, 3], #[1, 5, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10069 in the degree row witness data. -/
noncomputable def m10069 : CheckedMaskMove where
  level := 5
  source := 2075921
  destination := 48573
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10070 in the degree row witness data. -/
noncomputable def m10070 : CheckedMaskMove where
  level := 5
  source := 2075925
  destination := 49085
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10071 in the degree row witness data. -/
noncomputable def m10071 : CheckedMaskMove where
  level := 1
  source := 5
  destination := 3
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10072 in the degree row witness data. -/
noncomputable def m10072 : CheckedMaskMove where
  level := 1
  source := 5
  destination := 3
  witness := ⟨#[2, 0, 1], #[1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10073 in the degree row witness data. -/
noncomputable def m10073 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10074 in the degree row witness data. -/
noncomputable def m10074 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10075 in the degree row witness data. -/
noncomputable def m10075 : CheckedMaskMove where
  level := 2
  source := 25
  destination := 7
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10076 in the degree row witness data. -/
noncomputable def m10076 : CheckedMaskMove where
  level := 2
  source := 25
  destination := 7
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10077 in the degree row witness data. -/
noncomputable def m10077 : CheckedMaskMove where
  level := 2
  source := 25
  destination := 7
  witness := ⟨#[2, 0, 3, 1], #[1, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10078 in the degree row witness data. -/
noncomputable def m10078 : CheckedMaskMove where
  level := 2
  source := 25
  destination := 7
  witness := ⟨#[3, 0, 1, 2], #[1, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10079 in the degree row witness data. -/
noncomputable def m10079 : CheckedMaskMove where
  level := 2
  source := 25
  destination := 7
  witness := ⟨#[3, 0, 2, 1], #[1, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10080 in the degree row witness data. -/
noncomputable def m10080 : CheckedMaskMove where
  level := 2
  source := 29
  destination := 15
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10081 in the degree row witness data. -/
noncomputable def m10081 : CheckedMaskMove where
  level := 2
  source := 29
  destination := 15
  witness := ⟨#[2, 0, 3, 1], #[1, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10082 in the degree row witness data. -/
noncomputable def m10082 : CheckedMaskMove where
  level := 2
  source := 41
  destination := 13
  witness := ⟨#[2, 1, 0, 3], #[2, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10083 in the degree row witness data. -/
noncomputable def m10083 : CheckedMaskMove where
  level := 2
  source := 41
  destination := 13
  witness := ⟨#[3, 0, 1, 2], #[1, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10084 in the degree row witness data. -/
noncomputable def m10084 : CheckedMaskMove where
  level := 2
  source := 45
  destination := 30
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10085 in the degree row witness data. -/
noncomputable def m10085 : CheckedMaskMove where
  level := 2
  source := 45
  destination := 30
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10086 in the degree row witness data. -/
noncomputable def m10086 : CheckedMaskMove where
  level := 2
  source := 45
  destination := 30
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10087 in the degree row witness data. -/
noncomputable def m10087 : CheckedMaskMove where
  level := 2
  source := 45
  destination := 30
  witness := ⟨#[1, 3, 0, 2], #[2, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10088 in the degree row witness data. -/
noncomputable def m10088 : CheckedMaskMove where
  level := 2
  source := 45
  destination := 30
  witness := ⟨#[2, 0, 3, 1], #[1, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10089 in the degree row witness data. -/
noncomputable def m10089 : CheckedMaskMove where
  level := 2
  source := 45
  destination := 30
  witness := ⟨#[3, 0, 2, 1], #[1, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10090 in the degree row witness data. -/
noncomputable def m10090 : CheckedMaskMove where
  level := 2
  source := 45
  destination := 30
  witness := ⟨#[3, 1, 2, 0], #[3, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10091 in the degree row witness data. -/
noncomputable def m10091 : CheckedMaskMove where
  level := 2
  source := 57
  destination := 15
  witness := ⟨#[3, 0, 1, 2], #[1, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10092 in the degree row witness data. -/
noncomputable def m10092 : CheckedMaskMove where
  level := 2
  source := 57
  destination := 15
  witness := ⟨#[3, 0, 2, 1], #[1, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10093 in the degree row witness data. -/
noncomputable def m10093 : CheckedMaskMove where
  level := 2
  source := 61
  destination := 31
  witness := ⟨#[2, 0, 3, 1], #[1, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10094 in the degree row witness data. -/
noncomputable def m10094 : CheckedMaskMove where
  level := 2
  source := 61
  destination := 31
  witness := ⟨#[2, 1, 3, 0], #[3, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10095 in the degree row witness data. -/
noncomputable def m10095 : CheckedMaskMove where
  level := 2
  source := 61
  destination := 31
  witness := ⟨#[3, 0, 2, 1], #[1, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10096 in the degree row witness data. -/
noncomputable def m10096 : CheckedMaskMove where
  level := 2
  source := 61
  destination := 31
  witness := ⟨#[3, 1, 2, 0], #[3, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10097 in the degree row witness data. -/
noncomputable def m10097 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10098 in the degree row witness data. -/
noncomputable def m10098 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10099 in the degree row witness data. -/
noncomputable def m10099 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10100 in the degree row witness data. -/
noncomputable def m10100 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10101 in the degree row witness data. -/
noncomputable def m10101 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10102 in the degree row witness data. -/
noncomputable def m10102 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10103 in the degree row witness data. -/
noncomputable def m10103 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10104 in the degree row witness data. -/
noncomputable def m10104 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10105 in the degree row witness data. -/
noncomputable def m10105 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10106 in the degree row witness data. -/
noncomputable def m10106 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10107 in the degree row witness data. -/
noncomputable def m10107 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10108 in the degree row witness data. -/
noncomputable def m10108 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10109 in the degree row witness data. -/
noncomputable def m10109 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10110 in the degree row witness data. -/
noncomputable def m10110 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10111 in the degree row witness data. -/
noncomputable def m10111 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10112 in the degree row witness data. -/
noncomputable def m10112 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10113 in the degree row witness data. -/
noncomputable def m10113 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10114 in the degree row witness data. -/
noncomputable def m10114 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[3, 0, 4, 1, 2], #[1, 3, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10115 in the degree row witness data. -/
noncomputable def m10115 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10116 in the degree row witness data. -/
noncomputable def m10116 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10117 in the degree row witness data. -/
noncomputable def m10117 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10118 in the degree row witness data. -/
noncomputable def m10118 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10119 in the degree row witness data. -/
noncomputable def m10119 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10120 in the degree row witness data. -/
noncomputable def m10120 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10121 in the degree row witness data. -/
noncomputable def m10121 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10122 in the degree row witness data. -/
noncomputable def m10122 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10123 in the degree row witness data. -/
noncomputable def m10123 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10124 in the degree row witness data. -/
noncomputable def m10124 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10125 in the degree row witness data. -/
noncomputable def m10125 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10126 in the degree row witness data. -/
noncomputable def m10126 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10127 in the degree row witness data. -/
noncomputable def m10127 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10128 in the degree row witness data. -/
noncomputable def m10128 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10129 in the degree row witness data. -/
noncomputable def m10129 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10130 in the degree row witness data. -/
noncomputable def m10130 : CheckedMaskMove where
  level := 2
  source := 25
  destination := 7
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10131 in the degree row witness data. -/
noncomputable def m10131 : CheckedMaskMove where
  level := 3
  source := 113
  destination := 15
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10132 in the degree row witness data. -/
noncomputable def m10132 : CheckedMaskMove where
  level := 3
  source := 113
  destination := 15
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10133 in the degree row witness data. -/
noncomputable def m10133 : CheckedMaskMove where
  level := 3
  source := 113
  destination := 15
  witness := ⟨#[2, 0, 3, 4, 1], #[1, 4, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10134 in the degree row witness data. -/
noncomputable def m10134 : CheckedMaskMove where
  level := 3
  source := 113
  destination := 15
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10135 in the degree row witness data. -/
noncomputable def m10135 : CheckedMaskMove where
  level := 3
  source := 113
  destination := 15
  witness := ⟨#[4, 0, 2, 3, 1], #[1, 4, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10136 in the degree row witness data. -/
noncomputable def m10136 : CheckedMaskMove where
  level := 3
  source := 113
  destination := 15
  witness := ⟨#[4, 0, 3, 2, 1], #[1, 4, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10137 in the degree row witness data. -/
noncomputable def m10137 : CheckedMaskMove where
  level := 3
  source := 121
  destination := 31
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10138 in the degree row witness data. -/
noncomputable def m10138 : CheckedMaskMove where
  level := 3
  source := 121
  destination := 31
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10139 in the degree row witness data. -/
noncomputable def m10139 : CheckedMaskMove where
  level := 3
  source := 121
  destination := 31
  witness := ⟨#[2, 0, 3, 4, 1], #[1, 4, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10140 in the degree row witness data. -/
noncomputable def m10140 : CheckedMaskMove where
  level := 3
  source := 121
  destination := 31
  witness := ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10141 in the degree row witness data. -/
noncomputable def m10141 : CheckedMaskMove where
  level := 3
  source := 125
  destination := 63
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10142 in the degree row witness data. -/
noncomputable def m10142 : CheckedMaskMove where
  level := 3
  source := 125
  destination := 63
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10143 in the degree row witness data. -/
noncomputable def m10143 : CheckedMaskMove where
  level := 3
  source := 305
  destination := 29
  witness := ⟨#[3, 0, 1, 4, 2], #[1, 2, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10144 in the degree row witness data. -/
noncomputable def m10144 : CheckedMaskMove where
  level := 3
  source := 305
  destination := 29
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10145 in the degree row witness data. -/
noncomputable def m10145 : CheckedMaskMove where
  level := 3
  source := 309
  destination := 185
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10146 in the degree row witness data. -/
noncomputable def m10146 : CheckedMaskMove where
  level := 3
  source := 309
  destination := 185
  witness := ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10147 in the degree row witness data. -/
noncomputable def m10147 : CheckedMaskMove where
  level := 3
  source := 313
  destination := 62
  witness := ⟨#[2, 0, 3, 4, 1], #[1, 4, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10148 in the degree row witness data. -/
noncomputable def m10148 : CheckedMaskMove where
  level := 3
  source := 313
  destination := 62
  witness := ⟨#[3, 0, 2, 4, 1], #[1, 4, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10149 in the degree row witness data. -/
noncomputable def m10149 : CheckedMaskMove where
  level := 3
  source := 317
  destination := 221
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10150 in the degree row witness data. -/
noncomputable def m10150 : CheckedMaskMove where
  level := 3
  source := 317
  destination := 221
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10151 in the degree row witness data. -/
noncomputable def m10151 : CheckedMaskMove where
  level := 3
  source := 369
  destination := 31
  witness := ⟨#[3, 0, 1, 4, 2], #[1, 2, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10152 in the degree row witness data. -/
noncomputable def m10152 : CheckedMaskMove where
  level := 3
  source := 369
  destination := 31
  witness := ⟨#[3, 0, 2, 4, 1], #[1, 4, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10153 in the degree row witness data. -/
noncomputable def m10153 : CheckedMaskMove where
  level := 3
  source := 369
  destination := 31
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10154 in the degree row witness data. -/
noncomputable def m10154 : CheckedMaskMove where
  level := 3
  source := 369
  destination := 31
  witness := ⟨#[4, 0, 2, 3, 1], #[1, 4, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10155 in the degree row witness data. -/
noncomputable def m10155 : CheckedMaskMove where
  level := 3
  source := 373
  destination := 207
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10156 in the degree row witness data. -/
noncomputable def m10156 : CheckedMaskMove where
  level := 3
  source := 373
  destination := 207
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10157 in the degree row witness data. -/
noncomputable def m10157 : CheckedMaskMove where
  level := 3
  source := 373
  destination := 207
  witness := ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10158 in the degree row witness data. -/
noncomputable def m10158 : CheckedMaskMove where
  level := 3
  source := 373
  destination := 207
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10159 in the degree row witness data. -/
noncomputable def m10159 : CheckedMaskMove where
  level := 3
  source := 373
  destination := 207
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10160 in the degree row witness data. -/
noncomputable def m10160 : CheckedMaskMove where
  level := 3
  source := 373
  destination := 207
  witness := ⟨#[4, 0, 2, 1, 3], #[1, 3, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10161 in the degree row witness data. -/
noncomputable def m10161 : CheckedMaskMove where
  level := 3
  source := 373
  destination := 207
  witness := ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10162 in the degree row witness data. -/
noncomputable def m10162 : CheckedMaskMove where
  level := 3
  source := 377
  destination := 63
  witness := ⟨#[2, 0, 3, 4, 1], #[1, 4, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10163 in the degree row witness data. -/
noncomputable def m10163 : CheckedMaskMove where
  level := 3
  source := 377
  destination := 63
  witness := ⟨#[3, 0, 2, 4, 1], #[1, 4, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10164 in the degree row witness data. -/
noncomputable def m10164 : CheckedMaskMove where
  level := 3
  source := 381
  destination := 223
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10165 in the degree row witness data. -/
noncomputable def m10165 : CheckedMaskMove where
  level := 3
  source := 381
  destination := 223
  witness := ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10166 in the degree row witness data. -/
noncomputable def m10166 : CheckedMaskMove where
  level := 3
  source := 625
  destination := 31
  witness := ⟨#[3, 0, 4, 1, 2], #[1, 3, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10167 in the degree row witness data. -/
noncomputable def m10167 : CheckedMaskMove where
  level := 3
  source := 625
  destination := 31
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10168 in the degree row witness data. -/
noncomputable def m10168 : CheckedMaskMove where
  level := 3
  source := 625
  destination := 31
  witness := ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10169 in the degree row witness data. -/
noncomputable def m10169 : CheckedMaskMove where
  level := 3
  source := 625
  destination := 31
  witness := ⟨#[4, 0, 3, 2, 1], #[1, 4, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10170 in the degree row witness data. -/
noncomputable def m10170 : CheckedMaskMove where
  level := 3
  source := 633
  destination := 63
  witness := ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10171 in the degree row witness data. -/
noncomputable def m10171 : CheckedMaskMove where
  level := 3
  source := 633
  destination := 63
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10172 in the degree row witness data. -/
noncomputable def m10172 : CheckedMaskMove where
  level := 3
  source := 637
  destination := 191
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10173 in the degree row witness data. -/
noncomputable def m10173 : CheckedMaskMove where
  level := 3
  source := 637
  destination := 191
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10174 in the degree row witness data. -/
noncomputable def m10174 : CheckedMaskMove where
  level := 3
  source := 637
  destination := 191
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10175 in the degree row witness data. -/
noncomputable def m10175 : CheckedMaskMove where
  level := 3
  source := 637
  destination := 191
  witness := ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10176 in the degree row witness data. -/
noncomputable def m10176 : CheckedMaskMove where
  level := 3
  source := 637
  destination := 191
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10177 in the degree row witness data. -/
noncomputable def m10177 : CheckedMaskMove where
  level := 3
  source := 817
  destination := 62
  witness := ⟨#[4, 0, 2, 3, 1], #[1, 4, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10178 in the degree row witness data. -/
noncomputable def m10178 : CheckedMaskMove where
  level := 3
  source := 817
  destination := 62
  witness := ⟨#[4, 0, 3, 2, 1], #[1, 4, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10179 in the degree row witness data. -/
noncomputable def m10179 : CheckedMaskMove where
  level := 3
  source := 821
  destination := 221
  witness := ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10180 in the degree row witness data. -/
noncomputable def m10180 : CheckedMaskMove where
  level := 3
  source := 821
  destination := 221
  witness := ⟨#[4, 1, 2, 0, 3], #[3, 1, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10181 in the degree row witness data. -/
noncomputable def m10181 : CheckedMaskMove where
  level := 3
  source := 825
  destination := 126
  witness := ⟨#[2, 0, 3, 4, 1], #[1, 4, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10182 in the degree row witness data. -/
noncomputable def m10182 : CheckedMaskMove where
  level := 3
  source := 825
  destination := 126
  witness := ⟨#[3, 0, 2, 4, 1], #[1, 4, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10183 in the degree row witness data. -/
noncomputable def m10183 : CheckedMaskMove where
  level := 3
  source := 825
  destination := 126
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10184 in the degree row witness data. -/
noncomputable def m10184 : CheckedMaskMove where
  level := 3
  source := 825
  destination := 126
  witness := ⟨#[3, 1, 2, 4, 0], #[4, 1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10185 in the degree row witness data. -/
noncomputable def m10185 : CheckedMaskMove where
  level := 3
  source := 825
  destination := 126
  witness := ⟨#[4, 0, 2, 3, 1], #[1, 4, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10186 in the degree row witness data. -/
noncomputable def m10186 : CheckedMaskMove where
  level := 3
  source := 825
  destination := 126
  witness := ⟨#[4, 0, 3, 2, 1], #[1, 4, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10187 in the degree row witness data. -/
noncomputable def m10187 : CheckedMaskMove where
  level := 3
  source := 829
  destination := 254
  witness := ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10188 in the degree row witness data. -/
noncomputable def m10188 : CheckedMaskMove where
  level := 3
  source := 829
  destination := 254
  witness := ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10189 in the degree row witness data. -/
noncomputable def m10189 : CheckedMaskMove where
  level := 3
  source := 829
  destination := 254
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10190 in the degree row witness data. -/
noncomputable def m10190 : CheckedMaskMove where
  level := 3
  source := 829
  destination := 254
  witness := ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10191 in the degree row witness data. -/
noncomputable def m10191 : CheckedMaskMove where
  level := 3
  source := 881
  destination := 63
  witness := ⟨#[4, 0, 2, 3, 1], #[1, 4, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10192 in the degree row witness data. -/
noncomputable def m10192 : CheckedMaskMove where
  level := 3
  source := 881
  destination := 63
  witness := ⟨#[4, 0, 3, 2, 1], #[1, 4, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10193 in the degree row witness data. -/
noncomputable def m10193 : CheckedMaskMove where
  level := 3
  source := 885
  destination := 223
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10194 in the degree row witness data. -/
noncomputable def m10194 : CheckedMaskMove where
  level := 3
  source := 885
  destination := 223
  witness := ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10195 in the degree row witness data. -/
noncomputable def m10195 : CheckedMaskMove where
  level := 3
  source := 889
  destination := 127
  witness := ⟨#[2, 0, 3, 4, 1], #[1, 4, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10196 in the degree row witness data. -/
noncomputable def m10196 : CheckedMaskMove where
  level := 3
  source := 889
  destination := 127
  witness := ⟨#[3, 0, 2, 4, 1], #[1, 4, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10197 in the degree row witness data. -/
noncomputable def m10197 : CheckedMaskMove where
  level := 3
  source := 889
  destination := 127
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10198 in the degree row witness data. -/
noncomputable def m10198 : CheckedMaskMove where
  level := 3
  source := 889
  destination := 127
  witness := ⟨#[3, 1, 2, 4, 0], #[4, 1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10199 in the degree row witness data. -/
noncomputable def m10199 : CheckedMaskMove where
  level := 3
  source := 889
  destination := 127
  witness := ⟨#[4, 0, 2, 3, 1], #[1, 4, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10200 in the degree row witness data. -/
noncomputable def m10200 : CheckedMaskMove where
  level := 3
  source := 889
  destination := 127
  witness := ⟨#[4, 0, 3, 2, 1], #[1, 4, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10201 in the degree row witness data. -/
noncomputable def m10201 : CheckedMaskMove where
  level := 3
  source := 893
  destination := 255
  witness := ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10202 in the degree row witness data. -/
noncomputable def m10202 : CheckedMaskMove where
  level := 3
  source := 893
  destination := 255
  witness := ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10203 in the degree row witness data. -/
noncomputable def m10203 : CheckedMaskMove where
  level := 3
  source := 893
  destination := 255
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10204 in the degree row witness data. -/
noncomputable def m10204 : CheckedMaskMove where
  level := 3
  source := 893
  destination := 255
  witness := ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10205 in the degree row witness data. -/
noncomputable def m10205 : CheckedMaskMove where
  level := 2
  source := 45
  destination := 30
  witness := ⟨#[2, 1, 3, 0], #[3, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10206 in the degree row witness data. -/
noncomputable def m10206 : CheckedMaskMove where
  level := 3
  source := 401
  destination := 29
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10207 in the degree row witness data. -/
noncomputable def m10207 : CheckedMaskMove where
  level := 3
  source := 401
  destination := 29
  witness := ⟨#[2, 1, 0, 4, 3], #[2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10208 in the degree row witness data. -/
noncomputable def m10208 : CheckedMaskMove where
  level := 3
  source := 409
  destination := 62
  witness := ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10209 in the degree row witness data. -/
noncomputable def m10209 : CheckedMaskMove where
  level := 3
  source := 409
  destination := 62
  witness := ⟨#[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10210 in the degree row witness data. -/
noncomputable def m10210 : CheckedMaskMove where
  level := 3
  source := 413
  destination := 126
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10211 in the degree row witness data. -/
noncomputable def m10211 : CheckedMaskMove where
  level := 3
  source := 413
  destination := 126
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10212 in the degree row witness data. -/
noncomputable def m10212 : CheckedMaskMove where
  level := 3
  source := 413
  destination := 126
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10213 in the degree row witness data. -/
noncomputable def m10213 : CheckedMaskMove where
  level := 3
  source := 413
  destination := 126
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10214 in the degree row witness data. -/
noncomputable def m10214 : CheckedMaskMove where
  level := 3
  source := 413
  destination := 126
  witness := ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10215 in the degree row witness data. -/
noncomputable def m10215 : CheckedMaskMove where
  level := 3
  source := 413
  destination := 126
  witness := ⟨#[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10216 in the degree row witness data. -/
noncomputable def m10216 : CheckedMaskMove where
  level := 3
  source := 413
  destination := 126
  witness := ⟨#[1, 4, 0, 3, 2], #[2, 0, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10217 in the degree row witness data. -/
noncomputable def m10217 : CheckedMaskMove where
  level := 3
  source := 465
  destination := 59
  witness := ⟨#[3, 1, 0, 4, 2], #[2, 1, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10218 in the degree row witness data. -/
noncomputable def m10218 : CheckedMaskMove where
  level := 3
  source := 465
  destination := 59
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10219 in the degree row witness data. -/
noncomputable def m10219 : CheckedMaskMove where
  level := 3
  source := 469
  destination := 221
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10220 in the degree row witness data. -/
noncomputable def m10220 : CheckedMaskMove where
  level := 3
  source := 469
  destination := 221
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10221 in the degree row witness data. -/
noncomputable def m10221 : CheckedMaskMove where
  level := 3
  source := 473
  destination := 187
  witness := ⟨#[3, 1, 0, 4, 2], #[2, 1, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10222 in the degree row witness data. -/
noncomputable def m10222 : CheckedMaskMove where
  level := 3
  source := 473
  destination := 187
  witness := ⟨#[3, 2, 0, 4, 1], #[2, 4, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10223 in the degree row witness data. -/
noncomputable def m10223 : CheckedMaskMove where
  level := 3
  source := 477
  destination := 254
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10224 in the degree row witness data. -/
noncomputable def m10224 : CheckedMaskMove where
  level := 3
  source := 477
  destination := 254
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10225 in the degree row witness data. -/
noncomputable def m10225 : CheckedMaskMove where
  level := 3
  source := 477
  destination := 254
  witness := ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10226 in the degree row witness data. -/
noncomputable def m10226 : CheckedMaskMove where
  level := 3
  source := 477
  destination := 254
  witness := ⟨#[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10227 in the degree row witness data. -/
noncomputable def m10227 : CheckedMaskMove where
  level := 3
  source := 913
  destination := 185
  witness := ⟨#[4, 0, 1, 2, 3], #[1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10228 in the degree row witness data. -/
noncomputable def m10228 : CheckedMaskMove where
  level := 3
  source := 913
  destination := 185
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10229 in the degree row witness data. -/
noncomputable def m10229 : CheckedMaskMove where
  level := 3
  source := 921
  destination := 221
  witness := ⟨#[2, 3, 0, 4, 1], #[2, 4, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10230 in the degree row witness data. -/
noncomputable def m10230 : CheckedMaskMove where
  level := 3
  source := 921
  destination := 221
  witness := ⟨#[3, 2, 1, 4, 0], #[4, 2, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10231 in the degree row witness data. -/
noncomputable def m10231 : CheckedMaskMove where
  level := 3
  source := 925
  destination := 254
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10232 in the degree row witness data. -/
noncomputable def m10232 : CheckedMaskMove where
  level := 3
  source := 925
  destination := 254
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10233 in the degree row witness data. -/
noncomputable def m10233 : CheckedMaskMove where
  level := 3
  source := 925
  destination := 254
  witness := ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10234 in the degree row witness data. -/
noncomputable def m10234 : CheckedMaskMove where
  level := 3
  source := 925
  destination := 254
  witness := ⟨#[1, 4, 0, 3, 2], #[2, 0, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10235 in the degree row witness data. -/
noncomputable def m10235 : CheckedMaskMove where
  level := 3
  source := 977
  destination := 187
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10236 in the degree row witness data. -/
noncomputable def m10236 : CheckedMaskMove where
  level := 3
  source := 977
  destination := 187
  witness := ⟨#[4, 0, 2, 3, 1], #[1, 4, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10237 in the degree row witness data. -/
noncomputable def m10237 : CheckedMaskMove where
  level := 3
  source := 981
  destination := 254
  witness := ⟨#[4, 0, 2, 1, 3], #[1, 3, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10238 in the degree row witness data. -/
noncomputable def m10238 : CheckedMaskMove where
  level := 3
  source := 981
  destination := 254
  witness := ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10239 in the degree row witness data. -/
noncomputable def m10239 : CheckedMaskMove where
  level := 3
  source := 981
  destination := 254
  witness := ⟨#[4, 1, 2, 0, 3], #[3, 1, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10240 in the degree row witness data. -/
noncomputable def m10240 : CheckedMaskMove where
  level := 3
  source := 985
  destination := 223
  witness := ⟨#[3, 2, 1, 4, 0], #[4, 2, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10241 in the degree row witness data. -/
noncomputable def m10241 : CheckedMaskMove where
  level := 3
  source := 985
  destination := 223
  witness := ⟨#[4, 1, 2, 3, 0], #[4, 1, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10242 in the degree row witness data. -/
noncomputable def m10242 : CheckedMaskMove where
  level := 3
  source := 989
  destination := 495
  witness := ⟨#[1, 3, 2, 4, 0], #[4, 0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10243 in the degree row witness data. -/
noncomputable def m10243 : CheckedMaskMove where
  level := 3
  source := 989
  destination := 495
  witness := ⟨#[1, 4, 2, 3, 0], #[4, 0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10244 in the degree row witness data. -/
noncomputable def m10244 : CheckedMaskMove where
  level := 3
  source := 989
  destination := 495
  witness := ⟨#[2, 3, 1, 4, 0], #[4, 2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10245 in the degree row witness data. -/
noncomputable def m10245 : CheckedMaskMove where
  level := 3
  source := 989
  destination := 495
  witness := ⟨#[2, 4, 1, 3, 0], #[4, 2, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10246 in the degree row witness data. -/
noncomputable def m10246 : CheckedMaskMove where
  level := 3
  source := 989
  destination := 495
  witness := ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10247 in the degree row witness data. -/
noncomputable def m10247 : CheckedMaskMove where
  level := 3
  source := 989
  destination := 495
  witness := ⟨#[4, 1, 3, 2, 0], #[4, 1, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10248 in the degree row witness data. -/
noncomputable def m10248 : CheckedMaskMove where
  level := 3
  source := 497
  destination := 63
  witness := ⟨#[4, 0, 1, 2, 3], #[1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10249 in the degree row witness data. -/
noncomputable def m10249 : CheckedMaskMove where
  level := 3
  source := 497
  destination := 63
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10250 in the degree row witness data. -/
noncomputable def m10250 : CheckedMaskMove where
  level := 3
  source := 505
  destination := 223
  witness := ⟨#[3, 0, 1, 4, 2], #[1, 2, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10251 in the degree row witness data. -/
noncomputable def m10251 : CheckedMaskMove where
  level := 3
  source := 505
  destination := 223
  witness := ⟨#[4, 0, 2, 3, 1], #[1, 4, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10252 in the degree row witness data. -/
noncomputable def m10252 : CheckedMaskMove where
  level := 3
  source := 509
  destination := 495
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10253 in the degree row witness data. -/
noncomputable def m10253 : CheckedMaskMove where
  level := 3
  source := 509
  destination := 495
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10254 in the degree row witness data. -/
noncomputable def m10254 : CheckedMaskMove where
  level := 3
  source := 509
  destination := 495
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10255 in the degree row witness data. -/
noncomputable def m10255 : CheckedMaskMove where
  level := 3
  source := 509
  destination := 495
  witness := ⟨#[2, 0, 1, 4, 3], #[1, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10256 in the degree row witness data. -/
noncomputable def m10256 : CheckedMaskMove where
  level := 3
  source := 509
  destination := 495
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10257 in the degree row witness data. -/
noncomputable def m10257 : CheckedMaskMove where
  level := 3
  source := 509
  destination := 495
  witness := ⟨#[4, 0, 3, 2, 1], #[1, 4, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10258 in the degree row witness data. -/
noncomputable def m10258 : CheckedMaskMove where
  level := 3
  source := 989
  destination := 495
  witness := ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10259 in the degree row witness data. -/
noncomputable def m10259 : CheckedMaskMove where
  level := 3
  source := 1009
  destination := 191
  witness := ⟨#[4, 0, 1, 2, 3], #[1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10260 in the degree row witness data. -/
noncomputable def m10260 : CheckedMaskMove where
  level := 3
  source := 1009
  destination := 191
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10261 in the degree row witness data. -/
noncomputable def m10261 : CheckedMaskMove where
  level := 3
  source := 1009
  destination := 191
  witness := ⟨#[4, 0, 2, 1, 3], #[1, 3, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10262 in the degree row witness data. -/
noncomputable def m10262 : CheckedMaskMove where
  level := 3
  source := 1009
  destination := 191
  witness := ⟨#[4, 0, 2, 3, 1], #[1, 4, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10263 in the degree row witness data. -/
noncomputable def m10263 : CheckedMaskMove where
  level := 3
  source := 1009
  destination := 191
  witness := ⟨#[4, 0, 3, 2, 1], #[1, 4, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10264 in the degree row witness data. -/
noncomputable def m10264 : CheckedMaskMove where
  level := 3
  source := 1017
  destination := 255
  witness := ⟨#[4, 0, 2, 3, 1], #[1, 4, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10265 in the degree row witness data. -/
noncomputable def m10265 : CheckedMaskMove where
  level := 3
  source := 1017
  destination := 255
  witness := ⟨#[4, 0, 3, 2, 1], #[1, 4, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10266 in the degree row witness data. -/
noncomputable def m10266 : CheckedMaskMove where
  level := 3
  source := 1017
  destination := 255
  witness := ⟨#[4, 1, 2, 3, 0], #[4, 1, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10267 in the degree row witness data. -/
noncomputable def m10267 : CheckedMaskMove where
  level := 3
  source := 1021
  destination := 511
  witness := ⟨#[3, 0, 4, 1, 2], #[1, 3, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10268 in the degree row witness data. -/
noncomputable def m10268 : CheckedMaskMove where
  level := 3
  source := 1021
  destination := 511
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10269 in the degree row witness data. -/
noncomputable def m10269 : CheckedMaskMove where
  level := 3
  source := 1021
  destination := 511
  witness := ⟨#[3, 2, 4, 1, 0], #[4, 3, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10270 in the degree row witness data. -/
noncomputable def m10270 : CheckedMaskMove where
  level := 3
  source := 1021
  destination := 511
  witness := ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10271 in the degree row witness data. -/
noncomputable def m10271 : CheckedMaskMove where
  level := 3
  source := 1021
  destination := 511
  witness := ⟨#[4, 0, 3, 2, 1], #[1, 4, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10272 in the degree row witness data. -/
noncomputable def m10272 : CheckedMaskMove where
  level := 3
  source := 1021
  destination := 511
  witness := ⟨#[4, 1, 3, 2, 0], #[4, 1, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10273 in the degree row witness data. -/
noncomputable def m10273 : CheckedMaskMove where
  level := 3
  source := 1021
  destination := 511
  witness := ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10274 in the degree row witness data. -/
noncomputable def m10274 : CheckedMaskMove where
  level := 3
  source := 509
  destination := 495
  witness := ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10275 in the degree row witness data. -/
noncomputable def m10275 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10276 in the degree row witness data. -/
noncomputable def m10276 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10277 in the degree row witness data. -/
noncomputable def m10277 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[1, 2, 4, 3, 0], #[4, 0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10278 in the degree row witness data. -/
noncomputable def m10278 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[1, 3, 2, 4, 0], #[4, 0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10279 in the degree row witness data. -/
noncomputable def m10279 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[1, 4, 2, 3, 0], #[4, 0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10280 in the degree row witness data. -/
noncomputable def m10280 : CheckedMaskMove where
  level := 3
  source := 879
  destination := 255
  witness := ⟨#[1, 3, 4, 2, 0], #[4, 0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10281 in the degree row witness data. -/
noncomputable def m10281 : CheckedMaskMove where
  level := 3
  source := 495
  destination := 495
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10282 in the degree row witness data. -/
noncomputable def m10282 : CheckedMaskMove where
  level := 3
  source := 1007
  destination := 511
  witness := ⟨#[1, 3, 4, 2, 0], #[4, 0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10283 in the degree row witness data. -/
noncomputable def m10283 : CheckedMaskMove where
  level := 3
  source := 1007
  destination := 511
  witness := ⟨#[1, 4, 3, 2, 0], #[4, 0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10284 in the degree row witness data. -/
noncomputable def m10284 : CheckedMaskMove where
  level := 3
  source := 495
  destination := 495
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10285 in the degree row witness data. -/
noncomputable def m10285 : CheckedMaskMove where
  level := 3
  source := 1007
  destination := 511
  witness := ⟨#[1, 3, 4, 0, 2], #[3, 0, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10286 in the degree row witness data. -/
noncomputable def m10286 : CheckedMaskMove where
  level := 3
  source := 1007
  destination := 511
  witness := ⟨#[1, 4, 3, 0, 2], #[3, 0, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10287 in the degree row witness data. -/
noncomputable def m10287 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10288 in the degree row witness data. -/
noncomputable def m10288 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10289 in the degree row witness data. -/
noncomputable def m10289 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[4, 1, 2, 0, 3], #[3, 1, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10290 in the degree row witness data. -/
noncomputable def m10290 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10291 in the degree row witness data. -/
noncomputable def m10291 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10292 in the degree row witness data. -/
noncomputable def m10292 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10293 in the degree row witness data. -/
noncomputable def m10293 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10294 in the degree row witness data. -/
noncomputable def m10294 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10295 in the degree row witness data. -/
noncomputable def m10295 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10296 in the degree row witness data. -/
noncomputable def m10296 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10297 in the degree row witness data. -/
noncomputable def m10297 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10298 in the degree row witness data. -/
noncomputable def m10298 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[1, 0, 4, 3, 2, 5], #[1, 0, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10299 in the degree row witness data. -/
noncomputable def m10299 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[1, 0, 5, 2, 3, 4], #[1, 0, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10300 in the degree row witness data. -/
noncomputable def m10300 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[1, 0, 5, 3, 2, 4], #[1, 0, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10301 in the degree row witness data. -/
noncomputable def m10301 : CheckedMaskMove where
  level := 4
  source := 317
  destination := 123
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10302 in the degree row witness data. -/
noncomputable def m10302 : CheckedMaskMove where
  level := 4
  source := 317
  destination := 123
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10303 in the degree row witness data. -/
noncomputable def m10303 : CheckedMaskMove where
  level := 4
  source := 2093
  destination := 122
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10304 in the degree row witness data. -/
noncomputable def m10304 : CheckedMaskMove where
  level := 4
  source := 2093
  destination := 122
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10305 in the degree row witness data. -/
noncomputable def m10305 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10306 in the degree row witness data. -/
noncomputable def m10306 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10307 in the degree row witness data. -/
noncomputable def m10307 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10308 in the degree row witness data. -/
noncomputable def m10308 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10309 in the degree row witness data. -/
noncomputable def m10309 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10310 in the degree row witness data. -/
noncomputable def m10310 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10311 in the degree row witness data. -/
noncomputable def m10311 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10312 in the degree row witness data. -/
noncomputable def m10312 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10313 in the degree row witness data. -/
noncomputable def m10313 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10314 in the degree row witness data. -/
noncomputable def m10314 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10315 in the degree row witness data. -/
noncomputable def m10315 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10316 in the degree row witness data. -/
noncomputable def m10316 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10317 in the degree row witness data. -/
noncomputable def m10317 : CheckedMaskMove where
  level := 4
  source := 8237
  destination := 659
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10318 in the degree row witness data. -/
noncomputable def m10318 : CheckedMaskMove where
  level := 4
  source := 8237
  destination := 659
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10319 in the degree row witness data. -/
noncomputable def m10319 : CheckedMaskMove where
  level := 4
  source := 8253
  destination := 663
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10320 in the degree row witness data. -/
noncomputable def m10320 : CheckedMaskMove where
  level := 4
  source := 8253
  destination := 663
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10321 in the degree row witness data. -/
noncomputable def m10321 : CheckedMaskMove where
  level := 4
  source := 8493
  destination := 693
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10322 in the degree row witness data. -/
noncomputable def m10322 : CheckedMaskMove where
  level := 4
  source := 8493
  destination := 693
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10323 in the degree row witness data. -/
noncomputable def m10323 : CheckedMaskMove where
  level := 4
  source := 8509
  destination := 695
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10324 in the degree row witness data. -/
noncomputable def m10324 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10325 in the degree row witness data. -/
noncomputable def m10325 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10326 in the degree row witness data. -/
noncomputable def m10326 : CheckedMaskMove where
  level := 4
  source := 10301
  destination := 701
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10327 in the degree row witness data. -/
noncomputable def m10327 : CheckedMaskMove where
  level := 4
  source := 10541
  destination := 762
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10328 in the degree row witness data. -/
noncomputable def m10328 : CheckedMaskMove where
  level := 4
  source := 10557
  destination := 763
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10329 in the degree row witness data. -/
noncomputable def m10329 : CheckedMaskMove where
  level := 4
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10330 in the degree row witness data. -/
noncomputable def m10330 : CheckedMaskMove where
  level := 4
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10331 in the degree row witness data. -/
noncomputable def m10331 : CheckedMaskMove where
  level := 4
  source := 16685
  destination := 693
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10332 in the degree row witness data. -/
noncomputable def m10332 : CheckedMaskMove where
  level := 4
  source := 16685
  destination := 693
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10333 in the degree row witness data. -/
noncomputable def m10333 : CheckedMaskMove where
  level := 4
  source := 16701
  destination := 695
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10334 in the degree row witness data. -/
noncomputable def m10334 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10335 in the degree row witness data. -/
noncomputable def m10335 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10336 in the degree row witness data. -/
noncomputable def m10336 : CheckedMaskMove where
  level := 4
  source := 18493
  destination := 701
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10337 in the degree row witness data. -/
noncomputable def m10337 : CheckedMaskMove where
  level := 4
  source := 18733
  destination := 762
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10338 in the degree row witness data. -/
noncomputable def m10338 : CheckedMaskMove where
  level := 4
  source := 18749
  destination := 763
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10339 in the degree row witness data. -/
noncomputable def m10339 : CheckedMaskMove where
  level := 4
  source := 24621
  destination := 922
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10340 in the degree row witness data. -/
noncomputable def m10340 : CheckedMaskMove where
  level := 4
  source := 24621
  destination := 922
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10341 in the degree row witness data. -/
noncomputable def m10341 : CheckedMaskMove where
  level := 4
  source := 24637
  destination := 923
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10342 in the degree row witness data. -/
noncomputable def m10342 : CheckedMaskMove where
  level := 4
  source := 24637
  destination := 923
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10343 in the degree row witness data. -/
noncomputable def m10343 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10344 in the degree row witness data. -/
noncomputable def m10344 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10345 in the degree row witness data. -/
noncomputable def m10345 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10346 in the degree row witness data. -/
noncomputable def m10346 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[1, 2, 3, 5, 4, 0], #[5, 0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10347 in the degree row witness data. -/
noncomputable def m10347 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10348 in the degree row witness data. -/
noncomputable def m10348 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10349 in the degree row witness data. -/
noncomputable def m10349 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10350 in the degree row witness data. -/
noncomputable def m10350 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[1, 2, 3, 5, 4, 0], #[5, 0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10351 in the degree row witness data. -/
noncomputable def m10351 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10352 in the degree row witness data. -/
noncomputable def m10352 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10353 in the degree row witness data. -/
noncomputable def m10353 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10354 in the degree row witness data. -/
noncomputable def m10354 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[1, 2, 3, 5, 4, 0], #[5, 0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10355 in the degree row witness data. -/
noncomputable def m10355 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10356 in the degree row witness data. -/
noncomputable def m10356 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10357 in the degree row witness data. -/
noncomputable def m10357 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10358 in the degree row witness data. -/
noncomputable def m10358 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[1, 2, 3, 5, 4, 0], #[5, 0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10359 in the degree row witness data. -/
noncomputable def m10359 : CheckedMaskMove where
  level := 4
  source := 26925
  destination := 958
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10360 in the degree row witness data. -/
noncomputable def m10360 : CheckedMaskMove where
  level := 4
  source := 26925
  destination := 958
  witness := ⟨#[1, 2, 3, 5, 4, 0], #[5, 0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10361 in the degree row witness data. -/
noncomputable def m10361 : CheckedMaskMove where
  level := 4
  source := 26941
  destination := 959
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10362 in the degree row witness data. -/
noncomputable def m10362 : CheckedMaskMove where
  level := 4
  source := 26941
  destination := 959
  witness := ⟨#[1, 2, 3, 5, 4, 0], #[5, 0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10363 in the degree row witness data. -/
noncomputable def m10363 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10364 in the degree row witness data. -/
noncomputable def m10364 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10365 in the degree row witness data. -/
noncomputable def m10365 : CheckedMaskMove where
  level := 4
  source := 421
  destination := 61
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10366 in the degree row witness data. -/
noncomputable def m10366 : CheckedMaskMove where
  level := 4
  source := 421
  destination := 61
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10367 in the degree row witness data. -/
noncomputable def m10367 : CheckedMaskMove where
  level := 4
  source := 421
  destination := 61
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10368 in the degree row witness data. -/
noncomputable def m10368 : CheckedMaskMove where
  level := 4
  source := 437
  destination := 123
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10369 in the degree row witness data. -/
noncomputable def m10369 : CheckedMaskMove where
  level := 4
  source := 2213
  destination := 659
  witness := ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10370 in the degree row witness data. -/
noncomputable def m10370 : CheckedMaskMove where
  level := 4
  source := 2213
  destination := 659
  witness := ⟨#[2, 0, 1, 3, 5, 4], #[1, 2, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10371 in the degree row witness data. -/
noncomputable def m10371 : CheckedMaskMove where
  level := 4
  source := 2229
  destination := 693
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10372 in the degree row witness data. -/
noncomputable def m10372 : CheckedMaskMove where
  level := 4
  source := 2229
  destination := 693
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10373 in the degree row witness data. -/
noncomputable def m10373 : CheckedMaskMove where
  level := 4
  source := 2469
  destination := 663
  witness := ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10374 in the degree row witness data. -/
noncomputable def m10374 : CheckedMaskMove where
  level := 4
  source := 2469
  destination := 663
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10375 in the degree row witness data. -/
noncomputable def m10375 : CheckedMaskMove where
  level := 4
  source := 2485
  destination := 695
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10376 in the degree row witness data. -/
noncomputable def m10376 : CheckedMaskMove where
  level := 4
  source := 8357
  destination := 122
  witness := ⟨#[2, 0, 4, 1, 5, 3], #[1, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10377 in the degree row witness data. -/
noncomputable def m10377 : CheckedMaskMove where
  level := 4
  source := 8373
  destination := 633
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10378 in the degree row witness data. -/
noncomputable def m10378 : CheckedMaskMove where
  level := 4
  source := 8373
  destination := 633
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10379 in the degree row witness data. -/
noncomputable def m10379 : CheckedMaskMove where
  level := 4
  source := 8613
  destination := 126
  witness := ⟨#[2, 0, 4, 1, 5, 3], #[1, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10380 in the degree row witness data. -/
noncomputable def m10380 : CheckedMaskMove where
  level := 4
  source := 8613
  destination := 126
  witness := ⟨#[3, 0, 4, 1, 5, 2], #[1, 3, 5, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10381 in the degree row witness data. -/
noncomputable def m10381 : CheckedMaskMove where
  level := 4
  source := 8629
  destination := 635
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10382 in the degree row witness data. -/
noncomputable def m10382 : CheckedMaskMove where
  level := 4
  source := 8629
  destination := 635
  witness := ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10383 in the degree row witness data. -/
noncomputable def m10383 : CheckedMaskMove where
  level := 4
  source := 10405
  destination := 700
  witness := ⟨#[3, 0, 4, 2, 5, 1], #[1, 5, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10384 in the degree row witness data. -/
noncomputable def m10384 : CheckedMaskMove where
  level := 4
  source := 10405
  destination := 700
  witness := ⟨#[4, 0, 3, 1, 5, 2], #[1, 3, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10385 in the degree row witness data. -/
noncomputable def m10385 : CheckedMaskMove where
  level := 4
  source := 10421
  destination := 762
  witness := ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10386 in the degree row witness data. -/
noncomputable def m10386 : CheckedMaskMove where
  level := 4
  source := 10661
  destination := 701
  witness := ⟨#[3, 0, 4, 2, 5, 1], #[1, 5, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10387 in the degree row witness data. -/
noncomputable def m10387 : CheckedMaskMove where
  level := 4
  source := 10677
  destination := 763
  witness := ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10388 in the degree row witness data. -/
noncomputable def m10388 : CheckedMaskMove where
  level := 4
  source := 16805
  destination := 663
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10389 in the degree row witness data. -/
noncomputable def m10389 : CheckedMaskMove where
  level := 4
  source := 16805
  destination := 663
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10390 in the degree row witness data. -/
noncomputable def m10390 : CheckedMaskMove where
  level := 4
  source := 16821
  destination := 695
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10391 in the degree row witness data. -/
noncomputable def m10391 : CheckedMaskMove where
  level := 4
  source := 18597
  destination := 922
  witness := ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10392 in the degree row witness data. -/
noncomputable def m10392 : CheckedMaskMove where
  level := 4
  source := 18613
  destination := 954
  witness := ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10393 in the degree row witness data. -/
noncomputable def m10393 : CheckedMaskMove where
  level := 4
  source := 18613
  destination := 954
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10394 in the degree row witness data. -/
noncomputable def m10394 : CheckedMaskMove where
  level := 4
  source := 18853
  destination := 923
  witness := ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10395 in the degree row witness data. -/
noncomputable def m10395 : CheckedMaskMove where
  level := 4
  source := 18869
  destination := 955
  witness := ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10396 in the degree row witness data. -/
noncomputable def m10396 : CheckedMaskMove where
  level := 4
  source := 18869
  destination := 955
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10397 in the degree row witness data. -/
noncomputable def m10397 : CheckedMaskMove where
  level := 4
  source := 24741
  destination := 700
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10398 in the degree row witness data. -/
noncomputable def m10398 : CheckedMaskMove where
  level := 4
  source := 24741
  destination := 700
  witness := ⟨#[4, 0, 5, 1, 3, 2], #[1, 3, 5, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10399 in the degree row witness data. -/
noncomputable def m10399 : CheckedMaskMove where
  level := 4
  source := 24757
  destination := 762
  witness := ⟨#[2, 0, 5, 3, 4, 1], #[1, 5, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end
