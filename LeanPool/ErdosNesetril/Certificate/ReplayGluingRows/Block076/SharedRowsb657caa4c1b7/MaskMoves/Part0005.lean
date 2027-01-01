/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 76. -/

@[expose] public section

namespace EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005


/-- The checked mask and mark relabeling witness at position 640. -/
def maskMove640 : CheckedMaskMove where
  level := 5
  source := 2010922
  destination := 61373
  witness := ⟨#[5, 4, 2, 6, 0, 3, 1], #[4, 6, 2, 5, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 641. -/
def maskMove641 : CheckedMaskMove where
  level := 5
  source := 2010922
  destination := 61373
  witness := ⟨#[5, 4, 2, 6, 1, 3, 0], #[6, 4, 2, 5, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 642. -/
def maskMove642 : CheckedMaskMove where
  level := 5
  source := 2010922
  destination := 61373
  witness := ⟨#[6, 4, 2, 5, 0, 3, 1], #[4, 6, 2, 5, 1, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 643. -/
def maskMove643 : CheckedMaskMove where
  level := 5
  source := 2010922
  destination := 61373
  witness := ⟨#[6, 4, 2, 5, 1, 3, 0], #[6, 4, 2, 5, 1, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 644. -/
def maskMove644 : CheckedMaskMove where
  level := 5
  source := 2011010
  destination := 113656
  witness := ⟨#[6, 1, 0, 4, 2, 5, 3], #[2, 1, 4, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 645. -/
def maskMove645 : CheckedMaskMove where
  level := 5
  source := 2011010
  destination := 113656
  witness := ⟨#[6, 1, 0, 4, 3, 5, 2], #[2, 1, 6, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 646. -/
def maskMove646 : CheckedMaskMove where
  level := 5
  source := 2011010
  destination := 113656
  witness := ⟨#[6, 1, 0, 5, 2, 4, 3], #[2, 1, 4, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 647. -/
def maskMove647 : CheckedMaskMove where
  level := 5
  source := 2011010
  destination := 113656
  witness := ⟨#[6, 2, 0, 4, 3, 5, 1], #[2, 6, 1, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 648. -/
def maskMove648 : CheckedMaskMove where
  level := 5
  source := 2011010
  destination := 113656
  witness := ⟨#[6, 2, 0, 5, 3, 4, 1], #[2, 6, 1, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 649. -/
def maskMove649 : CheckedMaskMove where
  level := 5
  source := 2011010
  destination := 113656
  witness := ⟨#[6, 3, 0, 5, 2, 4, 1], #[2, 6, 4, 1, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 650. -/
def maskMove650 : CheckedMaskMove where
  level := 5
  source := 2011042
  destination := 114494
  witness := ⟨#[6, 2, 1, 4, 3, 5, 0], #[6, 2, 1, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 651. -/
def maskMove651 : CheckedMaskMove where
  level := 5
  source := 2011042
  destination := 114494
  witness := ⟨#[6, 2, 1, 5, 3, 4, 0], #[6, 2, 1, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 652. -/
def maskMove652 : CheckedMaskMove where
  level := 5
  source := 2011042
  destination := 114494
  witness := ⟨#[6, 3, 1, 4, 2, 5, 0], #[6, 2, 4, 1, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 653. -/
def maskMove653 : CheckedMaskMove where
  level := 5
  source := 2011042
  destination := 114494
  witness := ⟨#[6, 3, 1, 5, 2, 4, 0], #[6, 2, 4, 1, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 654. -/
def maskMove654 : CheckedMaskMove where
  level := 5
  source := 2011050
  destination := 128957
  witness := ⟨#[6, 3, 2, 4, 0, 5, 1], #[4, 6, 2, 1, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 655. -/
def maskMove655 : CheckedMaskMove where
  level := 5
  source := 2011050
  destination := 128957
  witness := ⟨#[6, 3, 2, 4, 1, 5, 0], #[6, 4, 2, 1, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 656. -/
def maskMove656 : CheckedMaskMove where
  level := 5
  source := 2011050
  destination := 128957
  witness := ⟨#[6, 3, 2, 5, 0, 4, 1], #[4, 6, 2, 1, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 657. -/
def maskMove657 : CheckedMaskMove where
  level := 5
  source := 2075906
  destination := 48108
  witness := ⟨#[6, 5, 0, 3, 1, 4, 2], #[2, 4, 6, 3, 5, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 658. -/
def maskMove658 : CheckedMaskMove where
  level := 5
  source := 2075906
  destination := 48108
  witness := ⟨#[6, 5, 0, 3, 2, 4, 1], #[2, 6, 4, 3, 5, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 659. -/
def maskMove659 : CheckedMaskMove where
  level := 5
  source := 2075906
  destination := 48108
  witness := ⟨#[6, 5, 0, 4, 1, 3, 2], #[2, 4, 6, 5, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 660. -/
def maskMove660 : CheckedMaskMove where
  level := 5
  source := 2075906
  destination := 48108
  witness := ⟨#[6, 5, 0, 4, 2, 3, 1], #[2, 6, 4, 5, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 661. -/
def maskMove661 : CheckedMaskMove where
  level := 5
  source := 2075922
  destination := 113967
  witness := ⟨#[6, 5, 1, 4, 2, 0, 3], #[5, 2, 4, 6, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 662. -/
def maskMove662 : CheckedMaskMove where
  level := 5
  source := 2075922
  destination := 113967
  witness := ⟨#[6, 5, 1, 4, 3, 0, 2], #[5, 2, 6, 4, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 663. -/
def maskMove663 : CheckedMaskMove where
  level := 5
  source := 2075926
  destination := 376039
  witness := ⟨#[4, 6, 5, 2, 0, 3, 1], #[4, 6, 3, 5, 0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 664. -/
def maskMove664 : CheckedMaskMove where
  level := 5
  source := 2075926
  destination := 376039
  witness := ⟨#[4, 6, 5, 2, 1, 3, 0], #[6, 4, 3, 5, 0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 665. -/
def maskMove665 : CheckedMaskMove where
  level := 5
  source := 2075926
  destination := 376039
  witness := ⟨#[4, 6, 5, 3, 0, 2, 1], #[4, 6, 5, 3, 0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 666. -/
def maskMove666 : CheckedMaskMove where
  level := 5
  source := 2075926
  destination := 376039
  witness := ⟨#[4, 6, 5, 3, 1, 2, 0], #[6, 4, 5, 3, 0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 667. -/
def maskMove667 : CheckedMaskMove where
  level := 5
  source := 2075926
  destination := 376039
  witness := ⟨#[5, 6, 4, 2, 0, 3, 1], #[4, 6, 3, 5, 2, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 668. -/
def maskMove668 : CheckedMaskMove where
  level := 5
  source := 2075926
  destination := 376039
  witness := ⟨#[5, 6, 4, 3, 0, 2, 1], #[4, 6, 5, 3, 2, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 669. -/
def maskMove669 : CheckedMaskMove where
  level := 5
  source := 2075926
  destination := 376039
  witness := ⟨#[5, 6, 4, 3, 1, 2, 0], #[6, 4, 5, 3, 2, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 670. -/
def maskMove670 : CheckedMaskMove where
  level := 5
  source := 2075938
  destination := 48573
  witness := ⟨#[5, 6, 2, 3, 1, 4, 0], #[6, 4, 2, 3, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 671. -/
def maskMove671 : CheckedMaskMove where
  level := 5
  source := 2075938
  destination := 48573
  witness := ⟨#[5, 6, 2, 4, 1, 3, 0], #[6, 4, 2, 5, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 672. -/
def maskMove672 : CheckedMaskMove where
  level := 5
  source := 2075942
  destination := 114043
  witness := ⟨#[5, 6, 3, 2, 1, 4, 0], #[6, 4, 3, 2, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 673. -/
def maskMove673 : CheckedMaskMove where
  level := 5
  source := 2075946
  destination := 49085
  witness := ⟨#[5, 6, 2, 3, 0, 4, 1], #[4, 6, 2, 3, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 674. -/
def maskMove674 : CheckedMaskMove where
  level := 5
  source := 2075946
  destination := 49085
  witness := ⟨#[5, 6, 2, 3, 1, 4, 0], #[6, 4, 2, 3, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 675. -/
def maskMove675 : CheckedMaskMove where
  level := 5
  source := 2075946
  destination := 49085
  witness := ⟨#[5, 6, 2, 4, 0, 3, 1], #[4, 6, 2, 5, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 676. -/
def maskMove676 : CheckedMaskMove where
  level := 5
  source := 2075946
  destination := 49085
  witness := ⟨#[5, 6, 2, 4, 1, 3, 0], #[6, 4, 2, 5, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 677. -/
def maskMove677 : CheckedMaskMove where
  level := 5
  source := 2076418
  destination := 113641
  witness := ⟨#[6, 5, 0, 4, 2, 1, 3], #[2, 5, 4, 6, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 678. -/
def maskMove678 : CheckedMaskMove where
  level := 5
  source := 2076418
  destination := 113641
  witness := ⟨#[6, 5, 0, 4, 3, 1, 2], #[2, 5, 6, 4, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 679. -/
def maskMove679 : CheckedMaskMove where
  level := 5
  source := 2076422
  destination := 375919
  witness := ⟨#[6, 5, 1, 0, 3, 2, 4], #[3, 2, 5, 4, 6, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 680. -/
def maskMove680 : CheckedMaskMove where
  level := 5
  source := 2076422
  destination := 375919
  witness := ⟨#[6, 5, 1, 0, 4, 2, 3], #[3, 2, 5, 6, 4, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 681. -/
def maskMove681 : CheckedMaskMove where
  level := 5
  source := 2076426
  destination := 114046
  witness := ⟨#[6, 5, 1, 4, 0, 2, 3], #[4, 2, 5, 6, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 682. -/
def maskMove682 : CheckedMaskMove where
  level := 5
  source := 2076450
  destination := 114046
  witness := ⟨#[6, 5, 1, 4, 3, 2, 0], #[6, 2, 5, 4, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 683. -/
def maskMove683 : CheckedMaskMove where
  level := 5
  source := 2076454
  destination := 380407
  witness := ⟨#[4, 6, 5, 3, 2, 0, 1], #[5, 6, 4, 3, 0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 684. -/
def maskMove684 : CheckedMaskMove where
  level := 5
  source := 2076454
  destination := 380407
  witness := ⟨#[5, 6, 4, 3, 2, 1, 0], #[6, 5, 4, 3, 2, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 685. -/
def maskMove685 : CheckedMaskMove where
  level := 5
  source := 2076458
  destination := 122747
  witness := ⟨#[5, 6, 3, 4, 0, 2, 1], #[4, 6, 5, 2, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 686. -/
def maskMove686 : CheckedMaskMove where
  level := 5
  source := 2076458
  destination := 122747
  witness := ⟨#[5, 6, 3, 4, 1, 2, 0], #[6, 4, 5, 2, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 687. -/
def maskMove687 : CheckedMaskMove where
  level := 5
  source := 2076546
  destination := 375779
  witness := ⟨#[6, 3, 0, 1, 4, 2, 5], #[2, 3, 5, 1, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 688. -/
def maskMove688 : CheckedMaskMove where
  level := 5
  source := 2076546
  destination := 375779
  witness := ⟨#[6, 3, 0, 1, 5, 2, 4], #[2, 3, 5, 1, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 689. -/
def maskMove689 : CheckedMaskMove where
  level := 5
  source := 2076546
  destination := 375779
  witness := ⟨#[6, 3, 0, 2, 4, 1, 5], #[2, 5, 3, 1, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 690. -/
def maskMove690 : CheckedMaskMove where
  level := 5
  source := 2076546
  destination := 375779
  witness := ⟨#[6, 4, 0, 1, 5, 2, 3], #[2, 3, 5, 6, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 691. -/
def maskMove691 : CheckedMaskMove where
  level := 5
  source := 2076546
  destination := 375779
  witness := ⟨#[6, 4, 0, 2, 5, 1, 3], #[2, 5, 3, 6, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 692. -/
def maskMove692 : CheckedMaskMove where
  level := 5
  source := 2076546
  destination := 375779
  witness := ⟨#[6, 5, 0, 1, 3, 2, 4], #[2, 3, 5, 4, 6, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 693. -/
def maskMove693 : CheckedMaskMove where
  level := 5
  source := 2076578
  destination := 376062
  witness := ⟨#[6, 4, 1, 2, 5, 3, 0], #[6, 2, 3, 5, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 694. -/
def maskMove694 : CheckedMaskMove where
  level := 5
  source := 2076578
  destination := 376062
  witness := ⟨#[6, 4, 1, 3, 5, 2, 0], #[6, 2, 5, 3, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 695. -/
def maskMove695 : CheckedMaskMove where
  level := 5
  source := 2076578
  destination := 376062
  witness := ⟨#[6, 5, 1, 2, 4, 3, 0], #[6, 2, 3, 5, 4, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 696. -/
def maskMove696 : CheckedMaskMove where
  level := 5
  source := 2076578
  destination := 376062
  witness := ⟨#[6, 5, 1, 3, 4, 2, 0], #[6, 2, 5, 3, 4, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 697. -/
def maskMove697 : CheckedMaskMove where
  level := 5
  source := 2076586
  destination := 384957
  witness := ⟨#[2, 5, 6, 0, 3, 1, 4], #[3, 5, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 698. -/
def maskMove698 : CheckedMaskMove where
  level := 5
  source := 2076586
  destination := 384957
  witness := ⟨#[2, 5, 6, 0, 4, 1, 3], #[3, 5, 0, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 699. -/
def maskMove699 : CheckedMaskMove where
  level := 5
  source := 2076586
  destination := 384957
  witness := ⟨#[2, 5, 6, 1, 3, 0, 4], #[5, 3, 0, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 700. -/
def maskMove700 : CheckedMaskMove where
  level := 5
  source := 2076586
  destination := 384957
  witness := ⟨#[6, 5, 2, 3, 0, 4, 1], #[4, 6, 2, 3, 5, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 701. -/
def maskMove701 : CheckedMaskMove where
  level := 5
  source := 2076586
  destination := 384957
  witness := ⟨#[6, 5, 2, 3, 1, 4, 0], #[6, 4, 2, 3, 5, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 702. -/
def maskMove702 : CheckedMaskMove where
  level := 5
  source := 2076586
  destination := 384957
  witness := ⟨#[6, 5, 2, 4, 0, 3, 1], #[4, 6, 2, 5, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005
