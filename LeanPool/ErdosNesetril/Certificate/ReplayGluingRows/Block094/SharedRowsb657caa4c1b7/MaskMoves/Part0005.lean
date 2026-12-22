/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 94. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005 -/
section
namespace EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005


/-- The checked mask and mark relabeling witness at position 640. -/
def maskMove640 : CheckedMaskMove where
  level := 5
  source := 1879252
  destination := 44924
  witness := ⟨#[6, 2, 5, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 641. -/
def maskMove641 : CheckedMaskMove where
  level := 5
  source := 1879252
  destination := 44924
  witness := ⟨#[6, 3, 4, 0, 5, 1, 2], #[3, 5, 6, 1, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 642. -/
def maskMove642 : CheckedMaskMove where
  level := 5
  source := 1879256
  destination := 48825
  witness := ⟨#[6, 2, 3, 4, 0, 1, 5], #[4, 5, 1, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 643. -/
def maskMove643 : CheckedMaskMove where
  level := 5
  source := 1879256
  destination := 48825
  witness := ⟨#[6, 2, 4, 3, 1, 0, 5], #[5, 4, 1, 3, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 644. -/
def maskMove644 : CheckedMaskMove where
  level := 5
  source := 1879268
  destination := 44924
  witness := ⟨#[6, 4, 3, 0, 5, 2, 1], #[3, 6, 5, 2, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 645. -/
def maskMove645 : CheckedMaskMove where
  level := 5
  source := 1879268
  destination := 44924
  witness := ⟨#[6, 5, 2, 1, 4, 3, 0], #[6, 3, 2, 5, 4, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 646. -/
def maskMove646 : CheckedMaskMove where
  level := 5
  source := 1879272
  destination := 48825
  witness := ⟨#[6, 3, 2, 4, 0, 5, 1], #[4, 6, 2, 1, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 647. -/
def maskMove647 : CheckedMaskMove where
  level := 5
  source := 1879272
  destination := 48825
  witness := ⟨#[6, 4, 2, 3, 1, 5, 0], #[6, 4, 2, 3, 1, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 648. -/
def maskMove648 : CheckedMaskMove where
  level := 5
  source := 1879284
  destination := 61308
  witness := ⟨#[5, 3, 4, 0, 6, 1, 2], #[3, 5, 6, 1, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 649. -/
def maskMove649 : CheckedMaskMove where
  level := 5
  source := 1879284
  destination := 61308
  witness := ⟨#[5, 4, 3, 0, 6, 2, 1], #[3, 6, 5, 2, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 650. -/
def maskMove650 : CheckedMaskMove where
  level := 5
  source := 1879284
  destination := 61308
  witness := ⟨#[6, 3, 4, 0, 5, 1, 2], #[3, 5, 6, 1, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 651. -/
def maskMove651 : CheckedMaskMove where
  level := 5
  source := 1879284
  destination := 61308
  witness := ⟨#[6, 4, 3, 0, 5, 2, 1], #[3, 6, 5, 2, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 652. -/
def maskMove652 : CheckedMaskMove where
  level := 5
  source := 1879288
  destination := 380275
  witness := ⟨#[6, 3, 4, 5, 0, 1, 2], #[4, 5, 6, 1, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 653. -/
def maskMove653 : CheckedMaskMove where
  level := 5
  source := 1879288
  destination := 380275
  witness := ⟨#[6, 3, 5, 4, 1, 0, 2], #[5, 4, 6, 1, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 654. -/
def maskMove654 : CheckedMaskMove where
  level := 5
  source := 1879288
  destination := 380275
  witness := ⟨#[6, 4, 3, 5, 0, 2, 1], #[4, 6, 5, 2, 1, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 655. -/
def maskMove655 : CheckedMaskMove where
  level := 5
  source := 1879288
  destination := 380275
  witness := ⟨#[6, 4, 5, 3, 2, 0, 1], #[5, 6, 4, 3, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 656. -/
def maskMove656 : CheckedMaskMove where
  level := 5
  source := 1879288
  destination := 380275
  witness := ⟨#[6, 5, 3, 4, 1, 2, 0], #[6, 4, 5, 2, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 657. -/
def maskMove657 : CheckedMaskMove where
  level := 5
  source := 1879288
  destination := 380275
  witness := ⟨#[6, 5, 4, 3, 2, 1, 0], #[6, 5, 4, 3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 658. -/
def maskMove658 : CheckedMaskMove where
  level := 5
  source := 1879380
  destination := 48828
  witness := ⟨#[6, 2, 5, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 659. -/
def maskMove659 : CheckedMaskMove where
  level := 5
  source := 1879396
  destination := 61113
  witness := ⟨#[4, 5, 2, 3, 1, 6, 0], #[6, 4, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 660. -/
def maskMove660 : CheckedMaskMove where
  level := 5
  source := 1879396
  destination := 61113
  witness := ⟨#[4, 6, 2, 3, 1, 5, 0], #[6, 4, 2, 3, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 661. -/
def maskMove661 : CheckedMaskMove where
  level := 5
  source := 1879400
  destination := 15805
  witness := ⟨#[6, 3, 2, 5, 0, 4, 1], #[4, 6, 2, 1, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 662. -/
def maskMove662 : CheckedMaskMove where
  level := 5
  source := 1879400
  destination := 15805
  witness := ⟨#[6, 4, 2, 5, 0, 3, 1], #[4, 6, 2, 5, 1, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 663. -/
def maskMove663 : CheckedMaskMove where
  level := 5
  source := 1879412
  destination := 122682
  witness := ⟨#[3, 6, 1, 5, 0, 4, 2], #[4, 2, 6, 0, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 664. -/
def maskMove664 : CheckedMaskMove where
  level := 5
  source := 1879412
  destination := 122682
  witness := ⟨#[6, 3, 5, 1, 4, 0, 2], #[5, 3, 6, 1, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 665. -/
def maskMove665 : CheckedMaskMove where
  level := 5
  source := 1879416
  destination := 48830
  witness := ⟨#[4, 5, 1, 6, 0, 3, 2], #[4, 2, 6, 5, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 666. -/
def maskMove666 : CheckedMaskMove where
  level := 5
  source := 1879420
  destination := 122686
  witness := ⟨#[2, 5, 1, 6, 0, 4, 3], #[4, 2, 0, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 667. -/
def maskMove667 : CheckedMaskMove where
  level := 5
  source := 1879420
  destination := 122686
  witness := ⟨#[3, 6, 1, 5, 0, 4, 2], #[4, 2, 6, 0, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 668. -/
def maskMove668 : CheckedMaskMove where
  level := 5
  source := 1944276
  destination := 42495
  witness := ⟨#[6, 3, 4, 1, 2, 0, 5], #[5, 3, 4, 1, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 669. -/
def maskMove669 : CheckedMaskMove where
  level := 5
  source := 1944276
  destination := 42495
  witness := ⟨#[6, 4, 3, 1, 2, 0, 5], #[5, 3, 4, 2, 1, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 670. -/
def maskMove670 : CheckedMaskMove where
  level := 5
  source := 1944292
  destination := 48766
  witness := ⟨#[6, 3, 4, 0, 5, 2, 1], #[3, 6, 5, 1, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 671. -/
def maskMove671 : CheckedMaskMove where
  level := 5
  source := 1944292
  destination := 48766
  witness := ⟨#[6, 4, 3, 0, 5, 2, 1], #[3, 6, 5, 2, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 672. -/
def maskMove672 : CheckedMaskMove where
  level := 5
  source := 1944296
  destination := 375911
  witness := ⟨#[6, 4, 5, 3, 0, 2, 1], #[4, 6, 5, 3, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 673. -/
def maskMove673 : CheckedMaskMove where
  level := 5
  source := 1944296
  destination := 375911
  witness := ⟨#[6, 5, 4, 3, 0, 2, 1], #[4, 6, 5, 3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 674. -/
def maskMove674 : CheckedMaskMove where
  level := 5
  source := 1944788
  destination := 44925
  witness := ⟨#[6, 2, 5, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 675. -/
def maskMove675 : CheckedMaskMove where
  level := 5
  source := 1944788
  destination := 44925
  witness := ⟨#[6, 3, 4, 0, 5, 1, 2], #[3, 5, 6, 1, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 676. -/
def maskMove676 : CheckedMaskMove where
  level := 5
  source := 1944792
  destination := 48829
  witness := ⟨#[6, 2, 4, 3, 1, 0, 5], #[5, 4, 1, 3, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 677. -/
def maskMove677 : CheckedMaskMove where
  level := 5
  source := 1944804
  destination := 44926
  witness := ⟨#[6, 4, 3, 0, 5, 2, 1], #[3, 6, 5, 2, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 678. -/
def maskMove678 : CheckedMaskMove where
  level := 5
  source := 1944808
  destination := 114041
  witness := ⟨#[6, 5, 3, 2, 1, 4, 0], #[6, 4, 3, 2, 5, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 679. -/
def maskMove679 : CheckedMaskMove where
  level := 5
  source := 1944820
  destination := 61309
  witness := ⟨#[5, 3, 4, 0, 6, 1, 2], #[3, 5, 6, 1, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 680. -/
def maskMove680 : CheckedMaskMove where
  level := 5
  source := 1944820
  destination := 61309
  witness := ⟨#[6, 3, 4, 0, 5, 1, 2], #[3, 5, 6, 1, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 681. -/
def maskMove681 : CheckedMaskMove where
  level := 5
  source := 1944824
  destination := 380279
  witness := ⟨#[6, 4, 5, 3, 2, 0, 1], #[5, 6, 4, 3, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 682. -/
def maskMove682 : CheckedMaskMove where
  level := 5
  source := 1944916
  destination := 48829
  witness := ⟨#[6, 2, 5, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 683. -/
def maskMove683 : CheckedMaskMove where
  level := 5
  source := 1944932
  destination := 112122
  witness := ⟨#[6, 3, 5, 0, 4, 2, 1], #[3, 6, 5, 1, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 684. -/
def maskMove684 : CheckedMaskMove where
  level := 5
  source := 1944932
  destination := 112122
  witness := ⟨#[6, 5, 3, 1, 2, 4, 0], #[6, 3, 4, 2, 5, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 685. -/
def maskMove685 : CheckedMaskMove where
  level := 5
  source := 1944936
  destination := 48829
  witness := ⟨#[6, 5, 2, 4, 0, 3, 1], #[4, 6, 2, 5, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 686. -/
def maskMove686 : CheckedMaskMove where
  level := 5
  source := 1944948
  destination := 122683
  witness := ⟨#[6, 3, 5, 1, 4, 0, 2], #[5, 3, 6, 1, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 687. -/
def maskMove687 : CheckedMaskMove where
  level := 5
  source := 1944952
  destination := 120571
  witness := ⟨#[6, 4, 3, 5, 0, 1, 2], #[4, 5, 6, 2, 1, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 688. -/
def maskMove688 : CheckedMaskMove where
  level := 5
  source := 1944956
  destination := 384701
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 689. -/
def maskMove689 : CheckedMaskMove where
  level := 5
  source := 1944956
  destination := 384701
  witness := ⟨#[5, 6, 2, 4, 0, 3, 1], #[4, 6, 2, 5, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 690. -/
def maskMove690 : CheckedMaskMove where
  level := 5
  source := 2009812
  destination := 43006
  witness := ⟨#[6, 2, 5, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 691. -/
def maskMove691 : CheckedMaskMove where
  level := 5
  source := 2009812
  destination := 43006
  witness := ⟨#[6, 2, 5, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 692. -/
def maskMove692 : CheckedMaskMove where
  level := 5
  source := 2009812
  destination := 43006
  witness := ⟨#[6, 3, 4, 0, 2, 1, 5], #[3, 5, 4, 1, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 693. -/
def maskMove693 : CheckedMaskMove where
  level := 5
  source := 2009812
  destination := 43006
  witness := ⟨#[6, 5, 2, 0, 3, 1, 4], #[3, 5, 2, 4, 6, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 694. -/
def maskMove694 : CheckedMaskMove where
  level := 5
  source := 2009812
  destination := 43006
  witness := ⟨#[6, 5, 2, 0, 4, 1, 3], #[3, 5, 2, 6, 4, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 695. -/
def maskMove695 : CheckedMaskMove where
  level := 5
  source := 2009828
  destination := 48765
  witness := ⟨#[6, 3, 4, 0, 5, 2, 1], #[3, 6, 5, 1, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 696. -/
def maskMove696 : CheckedMaskMove where
  level := 5
  source := 2009828
  destination := 48765
  witness := ⟨#[6, 4, 3, 0, 5, 2, 1], #[3, 6, 5, 2, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 697. -/
def maskMove697 : CheckedMaskMove where
  level := 5
  source := 2009832
  destination := 114489
  witness := ⟨#[6, 2, 3, 4, 0, 5, 1], #[4, 6, 1, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 698. -/
def maskMove698 : CheckedMaskMove where
  level := 5
  source := 2009832
  destination := 114489
  witness := ⟨#[6, 2, 3, 5, 0, 4, 1], #[4, 6, 1, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 699. -/
def maskMove699 : CheckedMaskMove where
  level := 5
  source := 2009832
  destination := 114489
  witness := ⟨#[6, 2, 3, 5, 1, 4, 0], #[6, 4, 1, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 700. -/
def maskMove700 : CheckedMaskMove where
  level := 5
  source := 2009832
  destination := 114489
  witness := ⟨#[6, 3, 2, 4, 0, 5, 1], #[4, 6, 2, 1, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 701. -/
def maskMove701 : CheckedMaskMove where
  level := 5
  source := 2009832
  destination := 114489
  witness := ⟨#[6, 3, 2, 5, 0, 4, 1], #[4, 6, 2, 1, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 702. -/
def maskMove702 : CheckedMaskMove where
  level := 5
  source := 2009832
  destination := 114489
  witness := ⟨#[6, 3, 2, 5, 1, 4, 0], #[6, 4, 2, 1, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 703. -/
def maskMove703 : CheckedMaskMove where
  level := 5
  source := 2010324
  destination := 44926
  witness := ⟨#[6, 3, 4, 0, 5, 1, 2], #[3, 5, 6, 1, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 704. -/
def maskMove704 : CheckedMaskMove where
  level := 5
  source := 2010328
  destination := 114041
  witness := ⟨#[6, 3, 5, 2, 1, 0, 4], #[5, 4, 3, 1, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 705. -/
def maskMove705 : CheckedMaskMove where
  level := 5
  source := 2010340
  destination := 44925
  witness := ⟨#[6, 4, 3, 0, 5, 2, 1], #[3, 6, 5, 2, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 706. -/
def maskMove706 : CheckedMaskMove where
  level := 5
  source := 2010340
  destination := 44925
  witness := ⟨#[6, 5, 2, 1, 4, 3, 0], #[6, 3, 2, 5, 4, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 707. -/
def maskMove707 : CheckedMaskMove where
  level := 5
  source := 2010344
  destination := 48829
  witness := ⟨#[6, 4, 2, 3, 1, 5, 0], #[6, 4, 2, 3, 1, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 708. -/
def maskMove708 : CheckedMaskMove where
  level := 5
  source := 2010356
  destination := 61309
  witness := ⟨#[5, 4, 3, 0, 6, 2, 1], #[3, 6, 5, 2, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 709. -/
def maskMove709 : CheckedMaskMove where
  level := 5
  source := 2010356
  destination := 61309
  witness := ⟨#[6, 4, 3, 0, 5, 2, 1], #[3, 6, 5, 2, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 710. -/
def maskMove710 : CheckedMaskMove where
  level := 5
  source := 2010360
  destination := 380279
  witness := ⟨#[6, 5, 4, 3, 2, 1, 0], #[6, 5, 4, 3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 711. -/
def maskMove711 : CheckedMaskMove where
  level := 5
  source := 2010452
  destination := 49084
  witness := ⟨#[6, 2, 5, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 712. -/
def maskMove712 : CheckedMaskMove where
  level := 5
  source := 2010452
  destination := 49084
  witness := ⟨#[6, 2, 5, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 713. -/
def maskMove713 : CheckedMaskMove where
  level := 5
  source := 2010452
  destination := 49084
  witness := ⟨#[6, 2, 5, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 714. -/
def maskMove714 : CheckedMaskMove where
  level := 5
  source := 2010452
  destination := 49084
  witness := ⟨#[6, 2, 5, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 715. -/
def maskMove715 : CheckedMaskMove where
  level := 5
  source := 2010468
  destination := 61117
  witness := ⟨#[4, 5, 2, 3, 1, 6, 0], #[6, 4, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 716. -/
def maskMove716 : CheckedMaskMove where
  level := 5
  source := 2010468
  destination := 61117
  witness := ⟨#[4, 6, 2, 3, 1, 5, 0], #[6, 4, 2, 3, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 717. -/
def maskMove717 : CheckedMaskMove where
  level := 5
  source := 2010472
  destination := 16317
  witness := ⟨#[6, 3, 2, 4, 0, 5, 1], #[4, 6, 2, 1, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 718. -/
def maskMove718 : CheckedMaskMove where
  level := 5
  source := 2010472
  destination := 16317
  witness := ⟨#[6, 3, 2, 4, 1, 5, 0], #[6, 4, 2, 1, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 719. -/
def maskMove719 : CheckedMaskMove where
  level := 5
  source := 2010472
  destination := 16317
  witness := ⟨#[6, 3, 2, 5, 0, 4, 1], #[4, 6, 2, 1, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 720. -/
def maskMove720 : CheckedMaskMove where
  level := 5
  source := 2010472
  destination := 16317
  witness := ⟨#[6, 4, 2, 5, 0, 3, 1], #[4, 6, 2, 5, 1, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 721. -/
def maskMove721 : CheckedMaskMove where
  level := 5
  source := 2010472
  destination := 16317
  witness := ⟨#[6, 4, 2, 5, 1, 3, 0], #[6, 4, 2, 5, 1, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 722. -/
def maskMove722 : CheckedMaskMove where
  level := 5
  source := 2010472
  destination := 16317
  witness := ⟨#[6, 5, 2, 3, 0, 4, 1], #[4, 6, 2, 3, 5, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 723. -/
def maskMove723 : CheckedMaskMove where
  level := 5
  source := 2010472
  destination := 16317
  witness := ⟨#[6, 5, 2, 4, 0, 3, 1], #[4, 6, 2, 5, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 724. -/
def maskMove724 : CheckedMaskMove where
  level := 5
  source := 2010472
  destination := 16317
  witness := ⟨#[6, 5, 2, 4, 1, 3, 0], #[6, 4, 2, 5, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 725. -/
def maskMove725 : CheckedMaskMove where
  level := 5
  source := 2010484
  destination := 122746
  witness := ⟨#[6, 3, 5, 0, 4, 1, 2], #[3, 5, 6, 1, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 726. -/
def maskMove726 : CheckedMaskMove where
  level := 5
  source := 2010484
  destination := 122746
  witness := ⟨#[6, 3, 5, 1, 4, 0, 2], #[5, 3, 6, 1, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 727. -/
def maskMove727 : CheckedMaskMove where
  level := 5
  source := 2010488
  destination := 61373
  witness := ⟨#[4, 5, 2, 6, 0, 3, 1], #[4, 6, 2, 5, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 728. -/
def maskMove728 : CheckedMaskMove where
  level := 5
  source := 2010488
  destination := 61373
  witness := ⟨#[4, 5, 2, 6, 1, 3, 0], #[6, 4, 2, 5, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 729. -/
def maskMove729 : CheckedMaskMove where
  level := 5
  source := 2010488
  destination := 61373
  witness := ⟨#[4, 6, 2, 5, 0, 3, 1], #[4, 6, 2, 5, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 730. -/
def maskMove730 : CheckedMaskMove where
  level := 5
  source := 2010488
  destination := 61373
  witness := ⟨#[4, 6, 2, 5, 1, 3, 0], #[6, 4, 2, 5, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 731. -/
def maskMove731 : CheckedMaskMove where
  level := 5
  source := 2010492
  destination := 128957
  witness := ⟨#[3, 6, 2, 4, 0, 5, 1], #[4, 6, 2, 0, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 732. -/
def maskMove732 : CheckedMaskMove where
  level := 5
  source := 2010492
  destination := 128957
  witness := ⟨#[3, 6, 2, 4, 1, 5, 0], #[6, 4, 2, 0, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 733. -/
def maskMove733 : CheckedMaskMove where
  level := 5
  source := 2010492
  destination := 128957
  witness := ⟨#[3, 6, 2, 5, 0, 4, 1], #[4, 6, 2, 0, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 734. -/
def maskMove734 : CheckedMaskMove where
  level := 5
  source := 2075348
  destination := 43007
  witness := ⟨#[6, 2, 5, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 735. -/
def maskMove735 : CheckedMaskMove where
  level := 5
  source := 2075348
  destination := 43007
  witness := ⟨#[6, 2, 5, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 736. -/
def maskMove736 : CheckedMaskMove where
  level := 5
  source := 2075348
  destination := 43007
  witness := ⟨#[6, 3, 4, 0, 2, 1, 5], #[3, 5, 4, 1, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 737. -/
def maskMove737 : CheckedMaskMove where
  level := 5
  source := 2075348
  destination := 43007
  witness := ⟨#[6, 5, 2, 0, 3, 1, 4], #[3, 5, 2, 4, 6, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 738. -/
def maskMove738 : CheckedMaskMove where
  level := 5
  source := 2075348
  destination := 43007
  witness := ⟨#[6, 5, 2, 0, 4, 1, 3], #[3, 5, 2, 6, 4, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 739. -/
def maskMove739 : CheckedMaskMove where
  level := 5
  source := 2075364
  destination := 48767
  witness := ⟨#[6, 3, 4, 0, 5, 2, 1], #[3, 6, 5, 1, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 740. -/
def maskMove740 : CheckedMaskMove where
  level := 5
  source := 2075364
  destination := 48767
  witness := ⟨#[6, 4, 3, 0, 5, 2, 1], #[3, 6, 5, 2, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 741. -/
def maskMove741 : CheckedMaskMove where
  level := 5
  source := 2075368
  destination := 376039
  witness := ⟨#[6, 4, 5, 2, 0, 3, 1], #[4, 6, 3, 5, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 742. -/
def maskMove742 : CheckedMaskMove where
  level := 5
  source := 2075368
  destination := 376039
  witness := ⟨#[6, 4, 5, 3, 0, 2, 1], #[4, 6, 5, 3, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 743. -/
def maskMove743 : CheckedMaskMove where
  level := 5
  source := 2075368
  destination := 376039
  witness := ⟨#[6, 4, 5, 3, 1, 2, 0], #[6, 4, 5, 3, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 744. -/
def maskMove744 : CheckedMaskMove where
  level := 5
  source := 2075368
  destination := 376039
  witness := ⟨#[6, 5, 4, 2, 0, 3, 1], #[4, 6, 3, 5, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 745. -/
def maskMove745 : CheckedMaskMove where
  level := 5
  source := 2075368
  destination := 376039
  witness := ⟨#[6, 5, 4, 3, 0, 2, 1], #[4, 6, 5, 3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 746. -/
def maskMove746 : CheckedMaskMove where
  level := 5
  source := 2075368
  destination := 376039
  witness := ⟨#[6, 5, 4, 3, 1, 2, 0], #[6, 4, 5, 3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 747. -/
def maskMove747 : CheckedMaskMove where
  level := 5
  source := 2075860
  destination := 44927
  witness := ⟨#[6, 3, 4, 0, 5, 1, 2], #[3, 5, 6, 1, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 748. -/
def maskMove748 : CheckedMaskMove where
  level := 5
  source := 2075864
  destination := 114043
  witness := ⟨#[6, 3, 5, 2, 1, 0, 4], #[5, 4, 3, 1, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 749. -/
def maskMove749 : CheckedMaskMove where
  level := 5
  source := 2075876
  destination := 44927
  witness := ⟨#[6, 4, 3, 0, 5, 2, 1], #[3, 6, 5, 2, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 750. -/
def maskMove750 : CheckedMaskMove where
  level := 5
  source := 2075880
  destination := 114043
  witness := ⟨#[6, 5, 3, 2, 1, 4, 0], #[6, 4, 3, 2, 5, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 751. -/
def maskMove751 : CheckedMaskMove where
  level := 5
  source := 2075892
  destination := 61311
  witness := ⟨#[5, 3, 4, 0, 6, 1, 2], #[3, 5, 6, 1, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 752. -/
def maskMove752 : CheckedMaskMove where
  level := 5
  source := 2075892
  destination := 61311
  witness := ⟨#[5, 4, 3, 0, 6, 2, 1], #[3, 6, 5, 2, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 753. -/
def maskMove753 : CheckedMaskMove where
  level := 5
  source := 2075892
  destination := 61311
  witness := ⟨#[6, 3, 4, 0, 5, 1, 2], #[3, 5, 6, 1, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 754. -/
def maskMove754 : CheckedMaskMove where
  level := 5
  source := 2075892
  destination := 61311
  witness := ⟨#[6, 4, 3, 0, 5, 2, 1], #[3, 6, 5, 2, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 755. -/
def maskMove755 : CheckedMaskMove where
  level := 5
  source := 2075896
  destination := 380407
  witness := ⟨#[6, 4, 5, 3, 2, 0, 1], #[5, 6, 4, 3, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 756. -/
def maskMove756 : CheckedMaskMove where
  level := 5
  source := 2075896
  destination := 380407
  witness := ⟨#[6, 5, 4, 3, 2, 1, 0], #[6, 5, 4, 3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 757. -/
def maskMove757 : CheckedMaskMove where
  level := 5
  source := 2075988
  destination := 49085
  witness := ⟨#[6, 2, 5, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 758. -/
def maskMove758 : CheckedMaskMove where
  level := 5
  source := 2075988
  destination := 49085
  witness := ⟨#[6, 2, 5, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 759. -/
def maskMove759 : CheckedMaskMove where
  level := 5
  source := 2075988
  destination := 49085
  witness := ⟨#[6, 2, 5, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 760. -/
def maskMove760 : CheckedMaskMove where
  level := 5
  source := 2075988
  destination := 49085
  witness := ⟨#[6, 2, 5, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 761. -/
def maskMove761 : CheckedMaskMove where
  level := 5
  source := 2076004
  destination := 112123
  witness := ⟨#[6, 3, 5, 0, 4, 2, 1], #[3, 6, 5, 1, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 762. -/
def maskMove762 : CheckedMaskMove where
  level := 5
  source := 2076004
  destination := 112123
  witness := ⟨#[6, 5, 3, 1, 2, 4, 0], #[6, 3, 4, 2, 5, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 763. -/
def maskMove763 : CheckedMaskMove where
  level := 5
  source := 2076008
  destination := 49085
  witness := ⟨#[6, 5, 2, 3, 0, 4, 1], #[4, 6, 2, 3, 5, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 764. -/
def maskMove764 : CheckedMaskMove where
  level := 5
  source := 2076008
  destination := 49085
  witness := ⟨#[6, 5, 2, 3, 1, 4, 0], #[6, 4, 2, 3, 5, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 765. -/
def maskMove765 : CheckedMaskMove where
  level := 5
  source := 2076008
  destination := 49085
  witness := ⟨#[6, 5, 2, 4, 0, 3, 1], #[4, 6, 2, 5, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 766. -/
def maskMove766 : CheckedMaskMove where
  level := 5
  source := 2076008
  destination := 49085
  witness := ⟨#[6, 5, 2, 4, 1, 3, 0], #[6, 4, 2, 5, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 767. -/
def maskMove767 : CheckedMaskMove where
  level := 5
  source := 2076020
  destination := 122747
  witness := ⟨#[6, 3, 5, 0, 4, 1, 2], #[3, 5, 6, 1, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005
end

/- EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006 -/
section
namespace EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006


/-- The checked mask and mark relabeling witness at position 768. -/
def maskMove768 : CheckedMaskMove where
  level := 5
  source := 2076020
  destination := 122747
  witness := ⟨#[6, 3, 5, 1, 4, 0, 2], #[5, 3, 6, 1, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 769. -/
def maskMove769 : CheckedMaskMove where
  level := 5
  source := 2076024
  destination := 122747
  witness := ⟨#[6, 5, 3, 4, 0, 2, 1], #[4, 6, 5, 2, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 770. -/
def maskMove770 : CheckedMaskMove where
  level := 5
  source := 2076024
  destination := 122747
  witness := ⟨#[6, 5, 3, 4, 1, 2, 0], #[6, 4, 5, 2, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 771. -/
def maskMove771 : CheckedMaskMove where
  level := 5
  source := 2076028
  destination := 384957
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 772. -/
def maskMove772 : CheckedMaskMove where
  level := 5
  source := 2076028
  destination := 384957
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 773. -/
def maskMove773 : CheckedMaskMove where
  level := 5
  source := 2076028
  destination := 384957
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 774. -/
def maskMove774 : CheckedMaskMove where
  level := 5
  source := 2076028
  destination := 384957
  witness := ⟨#[5, 6, 2, 3, 0, 4, 1], #[4, 6, 2, 3, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 775. -/
def maskMove775 : CheckedMaskMove where
  level := 5
  source := 2076028
  destination := 384957
  witness := ⟨#[5, 6, 2, 3, 1, 4, 0], #[6, 4, 2, 3, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 776. -/
def maskMove776 : CheckedMaskMove where
  level := 5
  source := 2076028
  destination := 384957
  witness := ⟨#[5, 6, 2, 4, 0, 3, 1], #[4, 6, 2, 5, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006
end
