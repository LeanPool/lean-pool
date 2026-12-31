/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block029

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part095`. -/


section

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

theorem nb078_alphaDummy_650_ne_692 : nb078AlphaDummy650 ≠ nb078AlphaDummy692 := by
  unfold nb078AlphaDummy692
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0710 1)

theorem nb078_alphaDummy_652_ne_694 (g : Var) :
    (nb078AlphaDummy652 g) ≠ (nb078AlphaDummy694 g) := by
  unfold nb078AlphaDummy694
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0712 g) 1)

theorem nb078_alphaDummy_650_ne_691 : nb078AlphaDummy650 ≠ nb078AlphaDummy691 := by
  unfold nb078AlphaDummy691
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0710 0)

theorem nb078_alphaDummy_652_ne_693 (g : Var) :
    (nb078AlphaDummy652 g) ≠ (nb078AlphaDummy693 g) := by
  unfold nb078AlphaDummy693
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0712 g) 0)

theorem nb078_alphaDummy_650_ne_697 : nb078AlphaDummy650 ≠ nb078AlphaDummy697 := by
  unfold nb078AlphaDummy697
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0714 0)

theorem nb078_alphaDummy_652_ne_698 (g : Var) :
    (nb078AlphaDummy652 g) ≠ (nb078AlphaDummy698 g) := by
  unfold nb078AlphaDummy698
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0715 g) 0)

theorem nb078_alphaDummy_650_ne_695 : nb078AlphaDummy650 ≠ nb078AlphaDummy695 := by
  unfold nb078AlphaDummy695
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0711 0)

theorem nb078_alphaDummy_652_ne_696 (g : Var) :
    (nb078AlphaDummy652 g) ≠ (nb078AlphaDummy696 g) := by
  unfold nb078AlphaDummy696
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0713 g) 0)

theorem nb078_alphaDummy_692_ne_699 : nb078AlphaDummy692 ≠ nb078AlphaDummy699 := by
  unfold nb078AlphaDummy699
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0716 0)

theorem nb078_alphaDummy_694_ne_701 (g : Var) :
    (nb078AlphaDummy694 g) ≠ (nb078AlphaDummy701 g) := by
  unfold nb078AlphaDummy701
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0717 g) 0)

theorem nb078_alphaDummy_692_ne_700 : nb078AlphaDummy692 ≠ nb078AlphaDummy700 := by
  unfold nb078AlphaDummy700
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0716 1)

theorem nb078_alphaDummy_694_ne_702 (g : Var) :
    (nb078AlphaDummy694 g) ≠ (nb078AlphaDummy702 g) := by
  unfold nb078AlphaDummy702
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0717 g) 1)

theorem nb078_alphaDummy_699_ne_706 : nb078AlphaDummy699 ≠ nb078AlphaDummy706 := by
  unfold nb078AlphaDummy706
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0720 1)

theorem nb078_alphaDummy_701_ne_709 (g : Var) :
    (nb078AlphaDummy701 g) ≠ (nb078AlphaDummy709 g) := by
  unfold nb078AlphaDummy709
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0721 g) 1)

theorem nb078_alphaDummy_699_ne_705 : nb078AlphaDummy699 ≠ nb078AlphaDummy705 := by
  unfold nb078AlphaDummy705
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0720 0)

theorem nb078_alphaDummy_701_ne_708 (g : Var) :
    (nb078AlphaDummy701 g) ≠ (nb078AlphaDummy708 g) := by
  unfold nb078AlphaDummy708
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0721 g) 0)

theorem nb078_alphaDummy_699_ne_703 : nb078AlphaDummy699 ≠ nb078AlphaDummy703 := by
  unfold nb078AlphaDummy703
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0718 0)

theorem nb078_alphaDummy_701_ne_704 (g : Var) :
    (nb078AlphaDummy701 g) ≠ (nb078AlphaDummy704 g) := by
  unfold nb078AlphaDummy704
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0719 g) 0)

theorem nb078_alphaDummy_706_ne_713 : nb078AlphaDummy706 ≠ nb078AlphaDummy713 := by
  unfold nb078AlphaDummy713
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0724 0)

theorem nb078_alphaDummy_709_ne_714 (g : Var) :
    (nb078AlphaDummy709 g) ≠ (nb078AlphaDummy714 g) := by
  unfold nb078AlphaDummy714
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0725 g) 0)

theorem nb078_alphaDummy_706_ne_711 : nb078AlphaDummy706 ≠ nb078AlphaDummy711 := by
  unfold nb078AlphaDummy711
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0722 0)

theorem nb078_alphaDummy_709_ne_712 (g : Var) :
    (nb078AlphaDummy709 g) ≠ (nb078AlphaDummy712 g) := by
  unfold nb078AlphaDummy712
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0723 g) 0)

theorem nb078_alphaDummy_707_ne_713 : nb078AlphaDummy707 ≠ nb078AlphaDummy713 := by
  unfold nb078AlphaDummy713
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0728 0)

theorem nb078_alphaDummy_710_ne_714 (g : Var) :
    (nb078AlphaDummy710 g) ≠ (nb078AlphaDummy714 g) := by
  unfold nb078AlphaDummy714
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0729 g) 0)

theorem nb078_alphaDummy_707_ne_711 : nb078AlphaDummy707 ≠ nb078AlphaDummy711 := by
  unfold nb078AlphaDummy711
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0726 0)

theorem nb078_alphaDummy_710_ne_712 (g : Var) :
    (nb078AlphaDummy710 g) ≠ (nb078AlphaDummy712 g) := by
  unfold nb078AlphaDummy712
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0727 g) 0)

theorem nb078_alphaDummy_706_ne_717 : nb078AlphaDummy706 ≠ nb078AlphaDummy717 := by
  unfold nb078AlphaDummy717
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0732 0)

theorem nb078_alphaDummy_709_ne_718 (g : Var) :
    (nb078AlphaDummy709 g) ≠ (nb078AlphaDummy718 g) := by
  unfold nb078AlphaDummy718
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0733 g) 0)

theorem nb078_alphaDummy_706_ne_715 : nb078AlphaDummy706 ≠ nb078AlphaDummy715 := by
  unfold nb078AlphaDummy715
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0730 0)

theorem nb078_alphaDummy_709_ne_716 (g : Var) :
    (nb078AlphaDummy709 g) ≠ (nb078AlphaDummy716 g) := by
  unfold nb078AlphaDummy716
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0731 g) 0)

theorem nb078_alphaDummy_707_ne_719 : nb078AlphaDummy707 ≠ nb078AlphaDummy719 := by
  unfold nb078AlphaDummy719
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0736 0)

theorem nb078_alphaDummy_710_ne_720 (g : Var) :
    (nb078AlphaDummy710 g) ≠ (nb078AlphaDummy720 g) := by
  unfold nb078AlphaDummy720
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0737 g) 0)

theorem nb078_alphaDummy_707_ne_715 : nb078AlphaDummy707 ≠ nb078AlphaDummy715 := by
  unfold nb078AlphaDummy715
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0734 0)

theorem nb078_alphaDummy_710_ne_716 (g : Var) :
    (nb078AlphaDummy710 g) ≠ (nb078AlphaDummy716 g) := by
  unfold nb078AlphaDummy716
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0735 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0068`. -/
@[expose]
noncomputable def nb078SplitAlpha0068 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy697), (nb078AlphaDummy698 g)),
        ((nb078AlphaDummy695), (nb078AlphaDummy696 g)),
        ((nb078AlphaDummy650), (nb078AlphaDummy652 g)),
        ((nb078AlphaDummy649), (nb078AlphaDummy651 g)),
        ((nb078AlphaDummy653), (nb078AlphaDummy654 g)),
        ((nb078AlphaDummy571), (nb078AlphaDummy574 g)),
        ((nb078AlphaDummy570), (nb078AlphaDummy573 g)),
        ((nb078AlphaDummy569), (nb078AlphaDummy572 g)),
        ((nb078AlphaDummy575), (nb078AlphaDummy576 g)),
        ((nb078AlphaDummy567), (nb078AlphaDummy568 g)),
        ((nb078AlphaDummy565), (nb078AlphaDummy566 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy697))
          (Class.cab (nb078AlphaDummy691)
            (synWrex (nb078AlphaDummy692) (Class.cv (nb078AlphaDummy650))
              (Wff.classEq (Class.cv (nb078AlphaDummy691))
                (synCphi (Class.cv (nb078AlphaDummy692))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy697)) (Class.cab (nb078AlphaDummy691)
              (synWrex (nb078AlphaDummy692) (Class.cv (nb078AlphaDummy650))
                (Wff.classEq (Class.cv (nb078AlphaDummy691))
                  (synCphi (Class.cv (nb078AlphaDummy692)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy698 g))
          (Class.cab (nb078AlphaDummy693 g)
            (synWrex (nb078AlphaDummy694 g) (Class.cv (nb078AlphaDummy652 g))
              (Wff.classEq (Class.cv (nb078AlphaDummy693 g))
                (synCphi (Class.cv (nb078AlphaDummy694 g))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy698 g))
            (Class.cab (nb078AlphaDummy693 g)
              (synWrex (nb078AlphaDummy694 g) (Class.cv (nb078AlphaDummy652 g))
                (Wff.classEq (Class.cv (nb078AlphaDummy693 g))
                  (synCphi (Class.cv (nb078AlphaDummy694 g))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_650_ne_692 (nb078_alphaDummy_652_ne_694 g) <|
      TAlphaVar.there nb078_alphaDummy_650_ne_691 (nb078_alphaDummy_652_ne_693 g) <|
      TAlphaVar.there nb078_alphaDummy_650_ne_697 (nb078_alphaDummy_652_ne_698 g) <|
      TAlphaVar.there nb078_alphaDummy_650_ne_695 (nb078_alphaDummy_652_ne_696 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy650))).fv ∪ ((Class.cv
            (nb078AlphaDummy649))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy652 g))).fv ∪ ((Class.cv (nb078AlphaDummy651
            g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_692_ne_699 (nb078_alphaDummy_694_ne_701 g) <|
      TAlphaVar.there nb078_alphaDummy_692_ne_700 (nb078_alphaDummy_694_ne_702 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy692))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy694 g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_699_ne_706 (nb078_alphaDummy_701_ne_709 g) <|
              TAlphaVar.there nb078_alphaDummy_699_ne_705 (nb078_alphaDummy_701_ne_708 g) <|
              TAlphaVar.there nb078_alphaDummy_699_ne_703 (nb078_alphaDummy_701_ne_704 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_706_ne_713 (nb078_alphaDummy_709_ne_714 g) <|
                      TAlphaVar.there nb078_alphaDummy_706_ne_711 (nb078_alphaDummy_709_ne_712 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy699))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy701 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_707_ne_713 (nb078_alphaDummy_710_ne_714 g) <|
                  TAlphaVar.there nb078_alphaDummy_707_ne_711 (nb078_alphaDummy_710_ne_712 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy699))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy701 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy699))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy701 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_706_ne_717 (nb078_alphaDummy_709_ne_718 g) <|
              TAlphaVar.there nb078_alphaDummy_706_ne_715 (nb078_alphaDummy_709_ne_716 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy699))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy701 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_707_ne_719 (nb078_alphaDummy_710_ne_720 g) <|
          TAlphaVar.there nb078_alphaDummy_707_ne_715 (nb078_alphaDummy_710_ne_716 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_699_ne_703 (nb078_alphaDummy_701_ne_704 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_699_ne_703 (nb078_alphaDummy_701_ne_704 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_699_ne_703 (nb078_alphaDummy_701_ne_704 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part096`. -/


section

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

theorem nb078_alphaDummy_692_ne_725 : nb078AlphaDummy692 ≠ nb078AlphaDummy725 := by
  unfold nb078AlphaDummy725
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0746 0)

theorem nb078_alphaDummy_694_ne_726 (g : Var) :
    (nb078AlphaDummy694 g) ≠ (nb078AlphaDummy726 g) := by
  unfold nb078AlphaDummy726
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0747 g) 0)

theorem nb078_alphaDummy_692_ne_723 : nb078AlphaDummy692 ≠ nb078AlphaDummy723 := by
  unfold nb078AlphaDummy723
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0744 0)

theorem nb078_alphaDummy_694_ne_724 (g : Var) :
    (nb078AlphaDummy694 g) ≠ (nb078AlphaDummy724 g) := by
  unfold nb078AlphaDummy724
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0745 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0069`. -/
@[expose]
noncomputable def nb078SplitAlpha0069 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy725), (nb078AlphaDummy726 g)),
        ((nb078AlphaDummy723), (nb078AlphaDummy724 g)),
        ((nb078AlphaDummy692), (nb078AlphaDummy694 g)),
        ((nb078AlphaDummy691), (nb078AlphaDummy693 g)),
        ((nb078AlphaDummy721), (nb078AlphaDummy722 g)),
        ((nb078AlphaDummy695), (nb078AlphaDummy696 g)),
        ((nb078AlphaDummy650), (nb078AlphaDummy652 g)),
        ((nb078AlphaDummy649), (nb078AlphaDummy651 g)),
        ((nb078AlphaDummy653), (nb078AlphaDummy654 g)),
        ((nb078AlphaDummy571), (nb078AlphaDummy574 g)),
        ((nb078AlphaDummy570), (nb078AlphaDummy573 g)),
        ((nb078AlphaDummy569), (nb078AlphaDummy572 g)),
        ((nb078AlphaDummy575), (nb078AlphaDummy576 g)),
        ((nb078AlphaDummy567), (nb078AlphaDummy568 g)),
        ((nb078AlphaDummy565), (nb078AlphaDummy566 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy725))
          (synCphi (Class.cv (nb078AlphaDummy692)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy725))
            (synCphi (Class.cv (nb078AlphaDummy692))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy726 g))
          (synCphi (Class.cv (nb078AlphaDummy694 g)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy726 g))
            (synCphi (Class.cv (nb078AlphaDummy694 g)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_692_ne_699 (nb078_alphaDummy_694_ne_701 g) <|
      TAlphaVar.there nb078_alphaDummy_692_ne_700 (nb078_alphaDummy_694_ne_702 g) <|
      TAlphaVar.there nb078_alphaDummy_692_ne_725 (nb078_alphaDummy_694_ne_726 g) <|
      TAlphaVar.there nb078_alphaDummy_692_ne_723 (nb078_alphaDummy_694_ne_724 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy692))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy694 g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_699_ne_706 (nb078_alphaDummy_701_ne_709 g) <|
              TAlphaVar.there nb078_alphaDummy_699_ne_705 (nb078_alphaDummy_701_ne_708 g) <|
              TAlphaVar.there nb078_alphaDummy_699_ne_703 (nb078_alphaDummy_701_ne_704 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_706_ne_713 (nb078_alphaDummy_709_ne_714 g) <|
                      TAlphaVar.there nb078_alphaDummy_706_ne_711 (nb078_alphaDummy_709_ne_712 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy699))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy701 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_707_ne_713 (nb078_alphaDummy_710_ne_714 g) <|
                  TAlphaVar.there nb078_alphaDummy_707_ne_711 (nb078_alphaDummy_710_ne_712 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy699))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy701 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy699))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy701 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_706_ne_717 (nb078_alphaDummy_709_ne_718 g) <|
              TAlphaVar.there nb078_alphaDummy_706_ne_715 (nb078_alphaDummy_709_ne_716 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy699))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy701 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_707_ne_719 (nb078_alphaDummy_710_ne_720 g) <|
          TAlphaVar.there nb078_alphaDummy_707_ne_715 (nb078_alphaDummy_710_ne_716 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_699_ne_703 (nb078_alphaDummy_701_ne_704 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_699_ne_703 (nb078_alphaDummy_701_ne_704 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_699_ne_703 (nb078_alphaDummy_701_ne_704 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part097`. -/


section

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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0070`. -/
@[expose]
noncomputable def nb078SplitAlpha0070 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy379), (nb078AlphaDummy380 g)),
        ((nb078AlphaDummy377), (nb078AlphaDummy378 g)),
        ((nb078AlphaDummy368), (nb078AlphaDummy370 g)),
        ((nb078AlphaDummy367), (nb078AlphaDummy369 g)),
        ((nb078AlphaDummy371), (nb078AlphaDummy372 g)),
        ((nb078AlphaDummy650), (nb078AlphaDummy652 g)),
        ((nb078AlphaDummy649), (nb078AlphaDummy651 g)),
        ((nb078AlphaDummy653), (nb078AlphaDummy654 g)),
        ((nb078AlphaDummy571), (nb078AlphaDummy574 g)),
        ((nb078AlphaDummy570), (nb078AlphaDummy573 g)),
        ((nb078AlphaDummy569), (nb078AlphaDummy572 g)),
        ((nb078AlphaDummy575), (nb078AlphaDummy576 g)),
        ((nb078AlphaDummy567), (nb078AlphaDummy568 g)),
        ((nb078AlphaDummy565), (nb078AlphaDummy566 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy379))
          (Class.cab (nb078AlphaDummy373)
            (synWrex (nb078AlphaDummy374) (Class.cv (nb078AlphaDummy367))
              (Wff.classEq (Class.cv (nb078AlphaDummy373))
                (synCphi (Class.cv (nb078AlphaDummy374))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy379)) (Class.cab (nb078AlphaDummy373)
              (synWrex (nb078AlphaDummy374) (Class.cv (nb078AlphaDummy367))
                (Wff.classEq (Class.cv (nb078AlphaDummy373))
                  (synCphi (Class.cv (nb078AlphaDummy374)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy380 g))
          (Class.cab (nb078AlphaDummy375 g)
            (synWrex (nb078AlphaDummy376 g) (Class.cv (nb078AlphaDummy369 g))
              (Wff.classEq (Class.cv (nb078AlphaDummy375 g))
                (synCphi (Class.cv (nb078AlphaDummy376 g))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy380 g))
            (Class.cab (nb078AlphaDummy375 g)
              (synWrex (nb078AlphaDummy376 g) (Class.cv (nb078AlphaDummy369 g))
                (Wff.classEq (Class.cv (nb078AlphaDummy375 g))
                  (synCphi (Class.cv (nb078AlphaDummy376 g))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_367_ne_374 (nb078_alphaDummy_369_ne_376 g) <|
      TAlphaVar.there nb078_alphaDummy_367_ne_373 (nb078_alphaDummy_369_ne_375 g) <|
      TAlphaVar.there nb078_alphaDummy_367_ne_379 (nb078_alphaDummy_369_ne_380 g) <|
      TAlphaVar.there nb078_alphaDummy_367_ne_377 (nb078_alphaDummy_369_ne_378 g) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy001))).fv) (by decide))
        (freshVar_injective (((Class.cv g)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy367))).fv ∪ ((Class.cv
            (nb078AlphaDummy368))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy369 g))).fv ∪ ((Class.cv (nb078AlphaDummy370
            g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_374_ne_381 (nb078_alphaDummy_376_ne_383 g) <|
      TAlphaVar.there nb078_alphaDummy_374_ne_382 (nb078_alphaDummy_376_ne_384 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy374))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy376 g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_381_ne_388 (nb078_alphaDummy_383_ne_391 g) <|
              TAlphaVar.there nb078_alphaDummy_381_ne_387 (nb078_alphaDummy_383_ne_390 g) <|
              TAlphaVar.there nb078_alphaDummy_381_ne_385 (nb078_alphaDummy_383_ne_386 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_388_ne_395 (nb078_alphaDummy_391_ne_396 g) <|
                      TAlphaVar.there nb078_alphaDummy_388_ne_393 (nb078_alphaDummy_391_ne_394 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy381))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy383 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_389_ne_395 (nb078_alphaDummy_392_ne_396 g) <|
                  TAlphaVar.there nb078_alphaDummy_389_ne_393 (nb078_alphaDummy_392_ne_394 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy381))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy383 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy381))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy383 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_388_ne_399 (nb078_alphaDummy_391_ne_400 g) <|
              TAlphaVar.there nb078_alphaDummy_388_ne_397 (nb078_alphaDummy_391_ne_398 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy381))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy383 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_389_ne_401 (nb078_alphaDummy_392_ne_402 g) <|
          TAlphaVar.there nb078_alphaDummy_389_ne_397 (nb078_alphaDummy_392_ne_398 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_381_ne_385 (nb078_alphaDummy_383_ne_386 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_381_ne_385 (nb078_alphaDummy_383_ne_386 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_381_ne_385 (nb078_alphaDummy_383_ne_386 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
