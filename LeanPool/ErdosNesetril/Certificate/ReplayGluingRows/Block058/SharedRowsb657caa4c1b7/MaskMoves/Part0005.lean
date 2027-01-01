/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 58. -/

@[expose] public section

namespace EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005


/-- The checked mask and mark relabeling witness at position 640. -/
def maskMove640 : CheckedMaskMove where
  level := 5
  source := 2030085
  destination := 375932
  witness := ⟨#[6, 1, 3, 0, 5, 2, 4], #[3, 1, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 641. -/
def maskMove641 : CheckedMaskMove where
  level := 5
  source := 2030085
  destination := 375932
  witness := ⟨#[6, 1, 4, 0, 3, 2, 5], #[3, 1, 5, 4, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 642. -/
def maskMove642 : CheckedMaskMove where
  level := 5
  source := 2030209
  destination := 113656
  witness := ⟨#[6, 0, 1, 4, 2, 5, 3], #[1, 2, 4, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 643. -/
def maskMove643 : CheckedMaskMove where
  level := 5
  source := 2030209
  destination := 113656
  witness := ⟨#[6, 0, 1, 4, 3, 5, 2], #[1, 2, 6, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 644. -/
def maskMove644 : CheckedMaskMove where
  level := 5
  source := 2030209
  destination := 113656
  witness := ⟨#[6, 0, 1, 5, 2, 4, 3], #[1, 2, 4, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 645. -/
def maskMove645 : CheckedMaskMove where
  level := 5
  source := 2030209
  destination := 113656
  witness := ⟨#[6, 0, 2, 4, 3, 5, 1], #[1, 6, 2, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 646. -/
def maskMove646 : CheckedMaskMove where
  level := 5
  source := 2030209
  destination := 113656
  witness := ⟨#[6, 0, 2, 5, 3, 4, 1], #[1, 6, 2, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 647. -/
def maskMove647 : CheckedMaskMove where
  level := 5
  source := 2030209
  destination := 113656
  witness := ⟨#[6, 0, 3, 5, 2, 4, 1], #[1, 6, 4, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 648. -/
def maskMove648 : CheckedMaskMove where
  level := 5
  source := 2075925
  destination := 49085
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 649. -/
def maskMove649 : CheckedMaskMove where
  level := 5
  source := 2075925
  destination := 49085
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 650. -/
def maskMove650 : CheckedMaskMove where
  level := 5
  source := 2075925
  destination := 49085
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 651. -/
def maskMove651 : CheckedMaskMove where
  level := 5
  source := 2075925
  destination := 49085
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 652. -/
def maskMove652 : CheckedMaskMove where
  level := 5
  source := 2075941
  destination := 114043
  witness := ⟨#[5, 3, 6, 0, 4, 1, 2], #[3, 5, 6, 1, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 653. -/
def maskMove653 : CheckedMaskMove where
  level := 5
  source := 2075945
  destination := 376039
  witness := ⟨#[4, 5, 6, 0, 2, 1, 3], #[3, 5, 4, 6, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 654. -/
def maskMove654 : CheckedMaskMove where
  level := 5
  source := 2075945
  destination := 376039
  witness := ⟨#[4, 5, 6, 0, 3, 1, 2], #[3, 5, 6, 4, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 655. -/
def maskMove655 : CheckedMaskMove where
  level := 5
  source := 2075945
  destination := 376039
  witness := ⟨#[4, 5, 6, 1, 2, 0, 3], #[5, 3, 4, 6, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 656. -/
def maskMove656 : CheckedMaskMove where
  level := 5
  source := 2075945
  destination := 376039
  witness := ⟨#[4, 5, 6, 1, 3, 0, 2], #[5, 3, 6, 4, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 657. -/
def maskMove657 : CheckedMaskMove where
  level := 5
  source := 2075945
  destination := 376039
  witness := ⟨#[5, 4, 6, 0, 2, 1, 3], #[3, 5, 4, 6, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 658. -/
def maskMove658 : CheckedMaskMove where
  level := 5
  source := 2075945
  destination := 376039
  witness := ⟨#[5, 4, 6, 0, 3, 1, 2], #[3, 5, 6, 4, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 659. -/
def maskMove659 : CheckedMaskMove where
  level := 5
  source := 2075945
  destination := 376039
  witness := ⟨#[5, 4, 6, 1, 2, 0, 3], #[5, 3, 4, 6, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 660. -/
def maskMove660 : CheckedMaskMove where
  level := 5
  source := 2075945
  destination := 376039
  witness := ⟨#[5, 4, 6, 1, 3, 0, 2], #[5, 3, 6, 4, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 661. -/
def maskMove661 : CheckedMaskMove where
  level := 5
  source := 2076421
  destination := 48637
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 662. -/
def maskMove662 : CheckedMaskMove where
  level := 5
  source := 2076421
  destination := 48637
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 663. -/
def maskMove663 : CheckedMaskMove where
  level := 5
  source := 2076425
  destination := 114031
  witness := ⟨#[5, 3, 6, 1, 2, 0, 4], #[5, 3, 4, 1, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 664. -/
def maskMove664 : CheckedMaskMove where
  level := 5
  source := 2076425
  destination := 114031
  witness := ⟨#[6, 1, 5, 3, 0, 2, 4], #[4, 1, 5, 3, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 665. -/
def maskMove665 : CheckedMaskMove where
  level := 5
  source := 2076545
  destination := 48111
  witness := ⟨#[6, 0, 5, 1, 3, 2, 4], #[1, 3, 5, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 666. -/
def maskMove666 : CheckedMaskMove where
  level := 5
  source := 2076545
  destination := 48111
  witness := ⟨#[6, 0, 5, 1, 4, 2, 3], #[1, 3, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 667. -/
def maskMove667 : CheckedMaskMove where
  level := 5
  source := 2076545
  destination := 48111
  witness := ⟨#[6, 0, 5, 2, 3, 1, 4], #[1, 5, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 668. -/
def maskMove668 : CheckedMaskMove where
  level := 5
  source := 2076545
  destination := 48111
  witness := ⟨#[6, 0, 5, 2, 4, 1, 3], #[1, 5, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 669. -/
def maskMove669 : CheckedMaskMove where
  level := 5
  source := 2091285
  destination := 120699
  witness := ⟨#[5, 3, 6, 0, 4, 1, 2], #[3, 5, 6, 1, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 670. -/
def maskMove670 : CheckedMaskMove where
  level := 5
  source := 2091285
  destination := 120699
  witness := ⟨#[5, 3, 6, 1, 4, 0, 2], #[5, 3, 6, 1, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 671. -/
def maskMove671 : CheckedMaskMove where
  level := 5
  source := 2091289
  destination := 375919
  witness := ⟨#[1, 6, 5, 3, 0, 2, 4], #[4, 0, 5, 3, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 672. -/
def maskMove672 : CheckedMaskMove where
  level := 5
  source := 2091289
  destination := 375919
  witness := ⟨#[1, 6, 5, 4, 0, 2, 3], #[4, 0, 5, 6, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 673. -/
def maskMove673 : CheckedMaskMove where
  level := 5
  source := 2091409
  destination := 114046
  witness := ⟨#[6, 1, 5, 2, 4, 0, 3], #[5, 1, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 674. -/
def maskMove674 : CheckedMaskMove where
  level := 5
  source := 2091781
  destination := 114046
  witness := ⟨#[6, 1, 5, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 675. -/
def maskMove675 : CheckedMaskMove where
  level := 5
  source := 2091785
  destination := 375919
  witness := ⟨#[6, 1, 5, 3, 0, 2, 4], #[4, 1, 5, 3, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 676. -/
def maskMove676 : CheckedMaskMove where
  level := 5
  source := 2091785
  destination := 375919
  witness := ⟨#[6, 1, 5, 4, 0, 2, 3], #[4, 1, 5, 6, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 677. -/
def maskMove677 : CheckedMaskMove where
  level := 5
  source := 2091905
  destination := 113643
  witness := ⟨#[6, 0, 5, 1, 4, 2, 3], #[1, 3, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 678. -/
def maskMove678 : CheckedMaskMove where
  level := 5
  source := 2091905
  destination := 113643
  witness := ⟨#[6, 0, 5, 2, 4, 1, 3], #[1, 5, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 679. -/
def maskMove679 : CheckedMaskMove where
  level := 5
  source := 2095125
  destination := 375779
  witness := ⟨#[0, 6, 3, 1, 4, 2, 5], #[0, 3, 5, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 680. -/
def maskMove680 : CheckedMaskMove where
  level := 5
  source := 2095125
  destination := 375779
  witness := ⟨#[0, 6, 3, 1, 5, 2, 4], #[0, 3, 5, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 681. -/
def maskMove681 : CheckedMaskMove where
  level := 5
  source := 2095125
  destination := 375779
  witness := ⟨#[0, 6, 3, 2, 4, 1, 5], #[0, 5, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 682. -/
def maskMove682 : CheckedMaskMove where
  level := 5
  source := 2095125
  destination := 375779
  witness := ⟨#[0, 6, 4, 1, 5, 2, 3], #[0, 3, 5, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 683. -/
def maskMove683 : CheckedMaskMove where
  level := 5
  source := 2095125
  destination := 375779
  witness := ⟨#[0, 6, 4, 2, 5, 1, 3], #[0, 5, 3, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 684. -/
def maskMove684 : CheckedMaskMove where
  level := 5
  source := 2095125
  destination := 375779
  witness := ⟨#[0, 6, 5, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 685. -/
def maskMove685 : CheckedMaskMove where
  level := 5
  source := 2095621
  destination := 375934
  witness := ⟨#[1, 6, 3, 2, 4, 0, 5], #[5, 0, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 686. -/
def maskMove686 : CheckedMaskMove where
  level := 5
  source := 2095621
  destination := 375934
  witness := ⟨#[1, 6, 3, 2, 5, 0, 4], #[5, 0, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 687. -/
def maskMove687 : CheckedMaskMove where
  level := 5
  source := 2095621
  destination := 375934
  witness := ⟨#[1, 6, 4, 2, 5, 0, 3], #[5, 0, 3, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 688. -/
def maskMove688 : CheckedMaskMove where
  level := 5
  source := 2095621
  destination := 375934
  witness := ⟨#[1, 6, 5, 2, 4, 0, 3], #[5, 0, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 689. -/
def maskMove689 : CheckedMaskMove where
  level := 5
  source := 2095621
  destination := 375934
  witness := ⟨#[6, 1, 3, 0, 4, 2, 5], #[3, 1, 5, 2, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 690. -/
def maskMove690 : CheckedMaskMove where
  level := 5
  source := 2095621
  destination := 375934
  witness := ⟨#[6, 1, 3, 0, 5, 2, 4], #[3, 1, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 691. -/
def maskMove691 : CheckedMaskMove where
  level := 5
  source := 2095621
  destination := 375934
  witness := ⟨#[6, 1, 4, 0, 3, 2, 5], #[3, 1, 5, 4, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 692. -/
def maskMove692 : CheckedMaskMove where
  level := 5
  source := 2095745
  destination := 375779
  witness := ⟨#[6, 0, 3, 1, 4, 2, 5], #[1, 3, 5, 2, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 693. -/
def maskMove693 : CheckedMaskMove where
  level := 5
  source := 2095745
  destination := 375779
  witness := ⟨#[6, 0, 3, 1, 5, 2, 4], #[1, 3, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 694. -/
def maskMove694 : CheckedMaskMove where
  level := 5
  source := 2095745
  destination := 375779
  witness := ⟨#[6, 0, 3, 2, 4, 1, 5], #[1, 5, 3, 2, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 695. -/
def maskMove695 : CheckedMaskMove where
  level := 5
  source := 2095745
  destination := 375779
  witness := ⟨#[6, 0, 4, 1, 5, 2, 3], #[1, 3, 5, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 696. -/
def maskMove696 : CheckedMaskMove where
  level := 5
  source := 2095745
  destination := 375779
  witness := ⟨#[6, 0, 4, 2, 5, 1, 3], #[1, 5, 3, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 697. -/
def maskMove697 : CheckedMaskMove where
  level := 5
  source := 2095745
  destination := 375779
  witness := ⟨#[6, 0, 5, 1, 3, 2, 4], #[1, 3, 5, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005
