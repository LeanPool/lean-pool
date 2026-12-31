/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C095M3Part040

/-! NF weak partition development: NAR4H5C095M3Part041. -/


public section


namespace NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

open scoped Fol
open NFChoice.Foundation
open NFChoice.Foundation.ExactLiteralTrial
open NFChoice.SemanticCore
open NFChoice.ReplaySupport
open NFChoice.Compiler.CompactSourceSyntax
open NFChoice.Compiler.CompactSyntaxFVExplicit
open NFChoice.Compiler.WPPCompactSyntaxFVExplicit
open NFChoice.Compiler.CoreFVSimp
open NFChoice.DefinitionLeaves.AlphaFocusedSupport
open NFChoice.DefinitionLeaves.AlphaFocusedFV
open NFChoice.DirectNominalPrf
open NFChoice.DirectNominalPrf.Nominal

theorem nb095_alphaDummy_669_ne_678 (D R S_cls E : Class) :
    (nb095AlphaDummy669 D R S_cls E) ≠ (nb095AlphaDummy678 D R S_cls E) := by
  unfold nb095AlphaDummy678
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0730 D R S_cls E) 1)

theorem nb095_alphaDummy_670_ne_680 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy670 x u D R S_cls f E) ≠ (nb095AlphaDummy680 x u D R S_cls f E) := by
  unfold nb095AlphaDummy680
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0732 x u D R S_cls f E) 1)

theorem nb095_alphaDummy_669_ne_677 (D R S_cls E : Class) :
    (nb095AlphaDummy669 D R S_cls E) ≠ (nb095AlphaDummy677 D R S_cls E) := by
  unfold nb095AlphaDummy677
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0730 D R S_cls E) 0)

theorem nb095_alphaDummy_670_ne_679 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy670 x u D R S_cls f E) ≠ (nb095AlphaDummy679 x u D R S_cls f E) := by
  unfold nb095AlphaDummy679
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0732 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_669_ne_707 (D R S_cls E : Class) :
    (nb095AlphaDummy669 D R S_cls E) ≠ (nb095AlphaDummy707 D R S_cls E) := by
  unfold nb095AlphaDummy707
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0734 D R S_cls E) 0)

theorem nb095_alphaDummy_670_ne_708 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy670 x u D R S_cls f E) ≠ (nb095AlphaDummy708 x u D R S_cls f E) := by
  unfold nb095AlphaDummy708
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0735 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_669_ne_681 (D R S_cls E : Class) :
    (nb095AlphaDummy669 D R S_cls E) ≠ (nb095AlphaDummy681 D R S_cls E) := by
  unfold nb095AlphaDummy681
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0731 D R S_cls E) 0)

theorem nb095_alphaDummy_670_ne_682 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy670 x u D R S_cls f E) ≠ (nb095AlphaDummy682 x u D R S_cls f E) := by
  unfold nb095AlphaDummy682
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0733 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_000_ne_669 (D R S_cls E : Class) :
    (nb095AlphaDummy000 D R S_cls E) ≠ (nb095AlphaDummy669 D R S_cls E) := by
  unfold nb095AlphaDummy669
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0748 D R S_cls E) 0)

theorem nb095_alphaDummy_f_ne_670 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    f ≠ (nb095AlphaDummy670 x u D R S_cls f E) := by
  unfold nb095AlphaDummy670
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0751 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_000_ne_671 (D R S_cls E : Class) :
    (nb095AlphaDummy000 D R S_cls E) ≠ (nb095AlphaDummy671 D R S_cls E) := by
  unfold nb095AlphaDummy671
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0749 D R S_cls E) 0)

theorem nb095_alphaDummy_f_ne_672 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    f ≠ (nb095AlphaDummy672 x u D R S_cls f E) := by
  unfold nb095AlphaDummy672
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0752 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_000_ne_674 (D R S_cls E : Class) :
    (nb095AlphaDummy000 D R S_cls E) ≠ (nb095AlphaDummy674 D R S_cls E) := by
  unfold nb095AlphaDummy674
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0750 D R S_cls E) 1)

theorem nb095_alphaDummy_f_ne_676 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    f ≠ (nb095AlphaDummy676 x u D R S_cls f E) := by
  unfold nb095AlphaDummy676
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0753 x u D R S_cls f E) 1)

theorem nb095_alphaDummy_000_ne_673 (D R S_cls E : Class) :
    (nb095AlphaDummy000 D R S_cls E) ≠ (nb095AlphaDummy673 D R S_cls E) := by
  unfold nb095AlphaDummy673
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0750 D R S_cls E) 0)

theorem nb095_alphaDummy_f_ne_675 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    f ≠ (nb095AlphaDummy675 x u D R S_cls f E) := by
  unfold nb095AlphaDummy675
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0753 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_000_ne_662 (D R S_cls E : Class) :
    (nb095AlphaDummy000 D R S_cls E) ≠ (nb095AlphaDummy662 D R S_cls E) := by
  unfold nb095AlphaDummy662
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0742 D R S_cls E) 1)

theorem nb095_alphaDummy_f_ne_664 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    f ≠ (nb095AlphaDummy664 x u D R S_cls f E) := by
  unfold nb095AlphaDummy664
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0744 x u D R S_cls f E) 1)

theorem nb095_alphaDummy_000_ne_661 (D R S_cls E : Class) :
    (nb095AlphaDummy000 D R S_cls E) ≠ (nb095AlphaDummy661 D R S_cls E) := by
  unfold nb095AlphaDummy661
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0742 D R S_cls E) 0)

theorem nb095_alphaDummy_f_ne_663 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    f ≠ (nb095AlphaDummy663 x u D R S_cls f E) := by
  unfold nb095AlphaDummy663
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0744 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_000_ne_667 (D R S_cls E : Class) :
    (nb095AlphaDummy000 D R S_cls E) ≠ (nb095AlphaDummy667 D R S_cls E) := by
  unfold nb095AlphaDummy667
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0746 D R S_cls E) 0)

theorem nb095_alphaDummy_f_ne_668 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    f ≠ (nb095AlphaDummy668 x u D R S_cls f E) := by
  unfold nb095AlphaDummy668
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0747 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_000_ne_665 (D R S_cls E : Class) :
    (nb095AlphaDummy000 D R S_cls E) ≠ (nb095AlphaDummy665 D R S_cls E) := by
  unfold nb095AlphaDummy665
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0743 D R S_cls E) 0)

theorem nb095_alphaDummy_f_ne_666 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    f ≠ (nb095AlphaDummy666 x u D R S_cls f E) := by
  unfold nb095AlphaDummy666
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0745 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_000_ne_004 (D R S_cls E : Class) :
    (nb095AlphaDummy000 D R S_cls E) ≠ (nb095AlphaDummy004 D R S_cls E) := by
  unfold nb095AlphaDummy004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0740 D R S_cls E) 1)

theorem nb095_alphaDummy_f_ne_006 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    f ≠ (nb095AlphaDummy006 x u D R S_cls f E) := by
  unfold nb095AlphaDummy006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0741 x u D R S_cls f E) 1)

theorem nb095_alphaDummy_000_ne_003 (D R S_cls E : Class) :
    (nb095AlphaDummy000 D R S_cls E) ≠ (nb095AlphaDummy003 D R S_cls E) := by
  unfold nb095AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0740 D R S_cls E) 0)

theorem nb095_alphaDummy_f_ne_005 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    f ≠ (nb095AlphaDummy005 x u D R S_cls f E) := by
  unfold nb095AlphaDummy005
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0741 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_671_ne_713 (D R S_cls E : Class) :
    (nb095AlphaDummy671 D R S_cls E) ≠ (nb095AlphaDummy713 D R S_cls E) := by
  unfold nb095AlphaDummy713
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0754 D R S_cls E) 0)

theorem nb095_alphaDummy_672_ne_714 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy672 x u D R S_cls f E) ≠ (nb095AlphaDummy714 x u D R S_cls f E) := by
  unfold nb095AlphaDummy714
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0755 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_662_ne_715 (D R S_cls E : Class) :
    (nb095AlphaDummy662 D R S_cls E) ≠ (nb095AlphaDummy715 D R S_cls E) := by
  unfold nb095AlphaDummy715
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0756 D R S_cls E) 0)

theorem nb095_alphaDummy_664_ne_717 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy664 x u D R S_cls f E) ≠ (nb095AlphaDummy717 x u D R S_cls f E) := by
  unfold nb095AlphaDummy717
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0757 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_662_ne_716 (D R S_cls E : Class) :
    (nb095AlphaDummy662 D R S_cls E) ≠ (nb095AlphaDummy716 D R S_cls E) := by
  unfold nb095AlphaDummy716
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0756 D R S_cls E) 1)

theorem nb095_alphaDummy_664_ne_718 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy664 x u D R S_cls f E) ≠ (nb095AlphaDummy718 x u D R S_cls f E) := by
  unfold nb095AlphaDummy718
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0757 x u D R S_cls f E) 1)

theorem nb095_alphaDummy_715_ne_722 (D R S_cls E : Class) :
    (nb095AlphaDummy715 D R S_cls E) ≠ (nb095AlphaDummy722 D R S_cls E) := by
  unfold nb095AlphaDummy722
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0760 D R S_cls E) 1)

theorem nb095_alphaDummy_717_ne_725 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy717 x u D R S_cls f E) ≠ (nb095AlphaDummy725 x u D R S_cls f E) := by
  unfold nb095AlphaDummy725
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0761 x u D R S_cls f E) 1)

theorem nb095_alphaDummy_715_ne_721 (D R S_cls E : Class) :
    (nb095AlphaDummy715 D R S_cls E) ≠ (nb095AlphaDummy721 D R S_cls E) := by
  unfold nb095AlphaDummy721
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0760 D R S_cls E) 0)

theorem nb095_alphaDummy_717_ne_724 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy717 x u D R S_cls f E) ≠ (nb095AlphaDummy724 x u D R S_cls f E) := by
  unfold nb095AlphaDummy724
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0761 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_715_ne_719 (D R S_cls E : Class) :
    (nb095AlphaDummy715 D R S_cls E) ≠ (nb095AlphaDummy719 D R S_cls E) := by
  unfold nb095AlphaDummy719
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0758 D R S_cls E) 0)

theorem nb095_alphaDummy_717_ne_720 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy717 x u D R S_cls f E) ≠ (nb095AlphaDummy720 x u D R S_cls f E) := by
  unfold nb095AlphaDummy720
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0759 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_722_ne_729 (D R S_cls E : Class) :
    (nb095AlphaDummy722 D R S_cls E) ≠ (nb095AlphaDummy729 D R S_cls E) := by
  unfold nb095AlphaDummy729
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0764 D R S_cls E) 0)

theorem nb095_alphaDummy_725_ne_730 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy725 x u D R S_cls f E) ≠ (nb095AlphaDummy730 x u D R S_cls f E) := by
  unfold nb095AlphaDummy730
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0765 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_722_ne_727 (D R S_cls E : Class) :
    (nb095AlphaDummy722 D R S_cls E) ≠ (nb095AlphaDummy727 D R S_cls E) := by
  unfold nb095AlphaDummy727
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0762 D R S_cls E) 0)

theorem nb095_alphaDummy_725_ne_728 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy725 x u D R S_cls f E) ≠ (nb095AlphaDummy728 x u D R S_cls f E) := by
  unfold nb095AlphaDummy728
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0763 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_723_ne_729 (D R S_cls E : Class) :
    (nb095AlphaDummy723 D R S_cls E) ≠ (nb095AlphaDummy729 D R S_cls E) := by
  unfold nb095AlphaDummy729
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0768 D R S_cls E) 0)

theorem nb095_alphaDummy_726_ne_730 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy726 x u D R S_cls f E) ≠ (nb095AlphaDummy730 x u D R S_cls f E) := by
  unfold nb095AlphaDummy730
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0769 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_723_ne_727 (D R S_cls E : Class) :
    (nb095AlphaDummy723 D R S_cls E) ≠ (nb095AlphaDummy727 D R S_cls E) := by
  unfold nb095AlphaDummy727
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0766 D R S_cls E) 0)

theorem nb095_alphaDummy_726_ne_728 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy726 x u D R S_cls f E) ≠ (nb095AlphaDummy728 x u D R S_cls f E) := by
  unfold nb095AlphaDummy728
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0767 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_722_ne_733 (D R S_cls E : Class) :
    (nb095AlphaDummy722 D R S_cls E) ≠ (nb095AlphaDummy733 D R S_cls E) := by
  unfold nb095AlphaDummy733
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0772 D R S_cls E) 0)

theorem nb095_alphaDummy_725_ne_734 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy725 x u D R S_cls f E) ≠ (nb095AlphaDummy734 x u D R S_cls f E) := by
  unfold nb095AlphaDummy734
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0773 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_722_ne_731 (D R S_cls E : Class) :
    (nb095AlphaDummy722 D R S_cls E) ≠ (nb095AlphaDummy731 D R S_cls E) := by
  unfold nb095AlphaDummy731
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0770 D R S_cls E) 0)

theorem nb095_alphaDummy_725_ne_732 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy725 x u D R S_cls f E) ≠ (nb095AlphaDummy732 x u D R S_cls f E) := by
  unfold nb095AlphaDummy732
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0771 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_723_ne_735 (D R S_cls E : Class) :
    (nb095AlphaDummy723 D R S_cls E) ≠ (nb095AlphaDummy735 D R S_cls E) := by
  unfold nb095AlphaDummy735
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0776 D R S_cls E) 0)

theorem nb095_alphaDummy_726_ne_736 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy726 x u D R S_cls f E) ≠ (nb095AlphaDummy736 x u D R S_cls f E) := by
  unfold nb095AlphaDummy736
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0777 x u D R S_cls f E) 0)

theorem nb095_alphaDummy_723_ne_731 (D R S_cls E : Class) :
    (nb095AlphaDummy723 D R S_cls E) ≠ (nb095AlphaDummy731 D R S_cls E) := by
  unfold nb095AlphaDummy731
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0774 D R S_cls E) 0)

theorem nb095_alphaDummy_726_ne_732 (x u : Var) (D R S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy726 x u D R S_cls f E) ≠ (nb095AlphaDummy732 x u D R S_cls f E) := by
  unfold nb095AlphaDummy732
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0775 x u D R S_cls f E) 0)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0092`. -/
@[expose]
noncomputable def nb095SplitAlpha0092 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) (dv_f_u : f ≠ u) (dv_f_x : f ≠ x) :
    TAlphaWff
      [((nb095AlphaDummy667 D R S_cls E), (nb095AlphaDummy668 x u D R S_cls f E)),
        ((nb095AlphaDummy665 D R S_cls E), (nb095AlphaDummy666 x u D R S_cls f E)),
        ((nb095AlphaDummy004 D R S_cls E), (nb095AlphaDummy006 x u D R S_cls f E)),
        ((nb095AlphaDummy003 D R S_cls E), (nb095AlphaDummy005 x u D R S_cls f E)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy667 D R S_cls E))
          (Class.cab (nb095AlphaDummy661 D R S_cls E)
            (synWrex (nb095AlphaDummy662 D R S_cls E)
              (synCfv (Class.cv (nb095AlphaDummy000 D R S_cls E))
                (Class.cv (nb095AlphaDummy003 D R S_cls E)))
              (Wff.classEq (Class.cv (nb095AlphaDummy661 D R S_cls E))
                (synCphi (Class.cv (nb095AlphaDummy662 D R S_cls E))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy667 D R S_cls E))
            (Class.cab (nb095AlphaDummy661 D R S_cls E)
              (synWrex (nb095AlphaDummy662 D R S_cls E)
                (synCfv (Class.cv (nb095AlphaDummy000 D R S_cls E))
                  (Class.cv (nb095AlphaDummy003 D R S_cls E)))
                (Wff.classEq (Class.cv (nb095AlphaDummy661 D R S_cls E))
                  (synCphi (Class.cv (nb095AlphaDummy662 D R S_cls E)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy668 x u D R S_cls f E))
          (Class.cab (nb095AlphaDummy663 x u D R S_cls f E)
            (synWrex (nb095AlphaDummy664 x u D R S_cls f E)
              (synCfv (Class.cv f) (Class.cv (nb095AlphaDummy005 x u D R S_cls f E)))
              (Wff.classEq (Class.cv (nb095AlphaDummy663 x u D R S_cls f E))
                (synCphi (Class.cv (nb095AlphaDummy664 x u D R S_cls f E))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy668 x u D R S_cls f E))
            (Class.cab (nb095AlphaDummy663 x u D R S_cls f E)
              (synWrex (nb095AlphaDummy664 x u D R S_cls f E) (synCfv (Class.cv f)
                  (Class.cv (nb095AlphaDummy005 x u D R S_cls f E)))
                (Wff.classEq (Class.cv (nb095AlphaDummy663 x u D R S_cls f E))
                  (synCphi (Class.cv (nb095AlphaDummy664 x u D R S_cls f E))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.objMem
            (TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cab <| TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0090 x u D R S_cls f E))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_669_ne_678 D R S_cls E)
                    (nb095_alphaDummy_670_ne_680 x u D R S_cls f E) <| TAlphaVar.there
                    (nb095_alphaDummy_669_ne_677 D R S_cls E)
                    (nb095_alphaDummy_670_ne_679 x u D R S_cls f E) <| TAlphaVar.there
                    (nb095_alphaDummy_669_ne_707 D R S_cls E)
                    (nb095_alphaDummy_670_ne_708 x u D R S_cls f E) <| TAlphaVar.there
                    (nb095_alphaDummy_669_ne_681 D R S_cls E)
                    (nb095_alphaDummy_670_ne_682 x u D R S_cls f E) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0091 x u D R S_cls f E))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
                (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_000_ne_669 D R S_cls E)
            (nb095_alphaDummy_f_ne_670 x u D R S_cls f E) <| TAlphaVar.there
            (nb095_alphaDummy_000_ne_671 D R S_cls E)
            (nb095_alphaDummy_f_ne_672 x u D R S_cls f E) <| TAlphaVar.there
            (nb095_alphaDummy_000_ne_674 D R S_cls E)
            (nb095_alphaDummy_f_ne_676 x u D R S_cls f E) <| TAlphaVar.there
            (nb095_alphaDummy_000_ne_673 D R S_cls E)
            (nb095_alphaDummy_f_ne_675 x u D R S_cls f E) <| TAlphaVar.there
            (nb095_alphaDummy_000_ne_662 D R S_cls E)
            (nb095_alphaDummy_f_ne_664 x u D R S_cls f E) <| TAlphaVar.there
            (nb095_alphaDummy_000_ne_661 D R S_cls E)
            (nb095_alphaDummy_f_ne_663 x u D R S_cls f E) <| TAlphaVar.there
            (nb095_alphaDummy_000_ne_667 D R S_cls E)
            (nb095_alphaDummy_f_ne_668 x u D R S_cls f E) <| TAlphaVar.there
            (nb095_alphaDummy_000_ne_665 D R S_cls E)
            (nb095_alphaDummy_f_ne_666 x u D R S_cls f E) <| TAlphaVar.there
            (nb095_alphaDummy_000_ne_004 D R S_cls E)
            (nb095_alphaDummy_f_ne_006 x u D R S_cls f E) <| TAlphaVar.there
            (nb095_alphaDummy_000_ne_003 D R S_cls E)
            (nb095_alphaDummy_f_ne_005 x u D R S_cls f E) <|
          TAlphaVar.there (freshVar_injective _ (by decide)) dv_f_u <|
          TAlphaVar.there (freshVar_injective _ (by decide)) dv_f_x (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_671_ne_713 D R S_cls E)
        (nb095_alphaDummy_672_ne_714 x u D R S_cls f E) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <|
      TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (nb095_alphaDummy_662_ne_715 D R S_cls E) (nb095_alphaDummy_664_ne_717 x u D R S_cls f E) <|
      TAlphaVar.there (nb095_alphaDummy_662_ne_716 D R S_cls E)
        (nb095_alphaDummy_664_ne_718 x u D R S_cls f E) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <|
      TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_715_ne_722 D R S_cls E)
                (nb095_alphaDummy_717_ne_725 x u D R S_cls f E) <| TAlphaVar.there
                (nb095_alphaDummy_715_ne_721 D R S_cls E)
                (nb095_alphaDummy_717_ne_724 x u D R S_cls f E) <| TAlphaVar.there
                (nb095_alphaDummy_715_ne_719 D R S_cls E)
                (nb095_alphaDummy_717_ne_720 x u D R S_cls f E) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb095_alphaDummy_722_ne_729 D R S_cls E)
                        (nb095_alphaDummy_725_ne_730 x u D R S_cls f E) <| TAlphaVar.there
                        (nb095_alphaDummy_722_ne_727 D R S_cls E)
                        (nb095_alphaDummy_725_ne_728 x u D R S_cls f E) <| TAlphaVar.there
                        (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_723_ne_729 D R S_cls E)
                    (nb095_alphaDummy_726_ne_730 x u D R S_cls f E) <| TAlphaVar.there
                    (nb095_alphaDummy_723_ne_727 D R S_cls E)
                    (nb095_alphaDummy_726_ne_728 x u D R S_cls f E) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.there
                (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_722_ne_733 D R S_cls E)
                (nb095_alphaDummy_725_ne_734 x u D R S_cls f E) <| TAlphaVar.there
                (nb095_alphaDummy_722_ne_731 D R S_cls E)
                (nb095_alphaDummy_725_ne_732 x u D R S_cls f E) <| TAlphaVar.there
                (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_723_ne_735 D R S_cls E)
            (nb095_alphaDummy_726_ne_736 x u D R S_cls f E) <| TAlphaVar.there
            (nb095_alphaDummy_723_ne_731 D R S_cls E)
            (nb095_alphaDummy_726_ne_732 x u D R S_cls f E) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_715_ne_719 D R S_cls E)
            (nb095_alphaDummy_717_ne_720 x u D R S_cls f E) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (nb095_alphaDummy_715_ne_719 D R S_cls E) (nb095_alphaDummy_717_ne_720 x u D R S_cls f E) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_715_ne_719 D R S_cls E)
        (nb095_alphaDummy_717_ne_720 x u D R S_cls f E) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
