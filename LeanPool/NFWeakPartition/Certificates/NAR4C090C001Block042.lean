/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C090C001Block041

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C090C001Part115`. -/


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

theorem nb090_alphaDummy_786_ne_819 (A : Class) :
    (nb090AlphaDummy786 A) ≠ (nb090AlphaDummy819 A) := by
  unfold nb090AlphaDummy819
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0864 A) 0)

theorem nb090_alphaDummy_788_ne_820 (v u h : Var) :
    (nb090AlphaDummy788 v u h) ≠ (nb090AlphaDummy820 v u h) := by
  unfold nb090AlphaDummy820
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0865 v u h) 0)

theorem nb090_alphaDummy_786_ne_817 (A : Class) :
    (nb090AlphaDummy786 A) ≠ (nb090AlphaDummy817 A) := by
  unfold nb090AlphaDummy817
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0862 A) 0)

theorem nb090_alphaDummy_788_ne_818 (v u h : Var) :
    (nb090AlphaDummy788 v u h) ≠ (nb090AlphaDummy818 v u h) := by
  unfold nb090AlphaDummy818
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0863 v u h) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0092`. -/
@[expose]
noncomputable def nb090SplitAlpha0092 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy819 A), (nb090AlphaDummy820 v u h)),
        ((nb090AlphaDummy817 A), (nb090AlphaDummy818 v u h)),
        ((nb090AlphaDummy786 A), (nb090AlphaDummy788 v u h)),
        ((nb090AlphaDummy785 A), (nb090AlphaDummy787 v u h)),
        ((nb090AlphaDummy815 A), (nb090AlphaDummy816 v u h)),
        ((nb090AlphaDummy789 A), (nb090AlphaDummy790 v u h)),
        ((nb090AlphaDummy777 A), (nb090AlphaDummy778 v u h)),
        ((nb090AlphaDummy779 A), (nb090AlphaDummy780 v u h)),
        ((nb090AlphaDummy782 A), (nb090AlphaDummy784 v u h)),
        ((nb090AlphaDummy781 A), (nb090AlphaDummy783 v u h)),
        ((nb090AlphaDummy700 A), (nb090AlphaDummy702 v u h)),
        ((nb090AlphaDummy699 A), (nb090AlphaDummy701 v u h)),
        ((nb090AlphaDummy775 A), (nb090AlphaDummy776 v u h)),
        ((nb090AlphaDummy703 A), (nb090AlphaDummy704 v u h)),
        ((nb090AlphaDummy042 A), (nb090AlphaDummy044 v u h)),
        ((nb090AlphaDummy041 A), (nb090AlphaDummy043 v u h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy819 A))
          (synCphi (Class.cv (nb090AlphaDummy786 A)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy819 A))
            (synCphi (Class.cv (nb090AlphaDummy786 A))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy820 v u h))
          (synCphi (Class.cv (nb090AlphaDummy788 v u h)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy820 v u h))
            (synCphi (Class.cv (nb090AlphaDummy788 v u h)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_786_ne_793 A) (nb090_alphaDummy_788_ne_795 v u h) <|
      TAlphaVar.there (nb090_alphaDummy_786_ne_794 A) (nb090_alphaDummy_788_ne_796 v u h) <|
      TAlphaVar.there (nb090_alphaDummy_786_ne_819 A) (nb090_alphaDummy_788_ne_820 v u h) <|
      TAlphaVar.there (nb090_alphaDummy_786_ne_817 A) (nb090_alphaDummy_788_ne_818 v u h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy786 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy788 v u h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_793_ne_800 A) (nb090_alphaDummy_795_ne_803 v u h) <|
              TAlphaVar.there (nb090_alphaDummy_793_ne_799 A) (nb090_alphaDummy_795_ne_802 v u h) <|
              TAlphaVar.there (nb090_alphaDummy_793_ne_797 A) (nb090_alphaDummy_795_ne_798 v u h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_800_ne_807 A)
                        (nb090_alphaDummy_803_ne_808 v u h) <| TAlphaVar.there
                        (nb090_alphaDummy_800_ne_805 A) (nb090_alphaDummy_803_ne_806 v u h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy793 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy795 v u h))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_801_ne_807 A)
                    (nb090_alphaDummy_804_ne_808 v u h) <| TAlphaVar.there
                    (nb090_alphaDummy_801_ne_805 A) (nb090_alphaDummy_804_ne_806 v u h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy793 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy795 v u h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy793 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy795 v u h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_800_ne_811 A) (nb090_alphaDummy_803_ne_812 v u h) <|
              TAlphaVar.there (nb090_alphaDummy_800_ne_809 A) (nb090_alphaDummy_803_ne_810 v u h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy793 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy795 v u h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_801_ne_813 A) (nb090_alphaDummy_804_ne_814 v u h) <|
          TAlphaVar.there (nb090_alphaDummy_801_ne_809 A) (nb090_alphaDummy_804_ne_810 v u h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_793_ne_797 A) (nb090_alphaDummy_795_ne_798 v u h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_793_ne_797 A) (nb090_alphaDummy_795_ne_798 v u h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_793_ne_797 A) (nb090_alphaDummy_795_ne_798 v u h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part116`. -/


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

theorem nb090_alphaDummy_700_ne_825 (A : Class) :
    (nb090AlphaDummy700 A) ≠ (nb090AlphaDummy825 A) := by
  unfold nb090AlphaDummy825
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0878 A) 0)

theorem nb090_alphaDummy_702_ne_826 (v u h : Var) :
    (nb090AlphaDummy702 v u h) ≠ (nb090AlphaDummy826 v u h) := by
  unfold nb090AlphaDummy826
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0879 v u h) 0)

theorem nb090_alphaDummy_700_ne_823 (A : Class) :
    (nb090AlphaDummy700 A) ≠ (nb090AlphaDummy823 A) := by
  unfold nb090AlphaDummy823
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0876 A) 0)

theorem nb090_alphaDummy_702_ne_824 (v u h : Var) :
    (nb090AlphaDummy702 v u h) ≠ (nb090AlphaDummy824 v u h) := by
  unfold nb090AlphaDummy824
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0877 v u h) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0093`. -/
@[expose]
noncomputable def nb090SplitAlpha0093 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy700 A), (nb090AlphaDummy702 v u h)),
        ((nb090AlphaDummy699 A), (nb090AlphaDummy701 v u h)),
        ((nb090AlphaDummy775 A), (nb090AlphaDummy776 v u h)),
        ((nb090AlphaDummy703 A), (nb090AlphaDummy704 v u h)),
        ((nb090AlphaDummy042 A), (nb090AlphaDummy044 v u h)),
        ((nb090AlphaDummy041 A), (nb090AlphaDummy043 v u h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.classEq (Class.cv (nb090AlphaDummy699 A))
        (synCun (synCphi (Class.cv (nb090AlphaDummy700 A))) (synCsn (synC0c))))
      (Wff.classEq (Class.cv (nb090AlphaDummy701 v u h))
        (synCun (synCphi (Class.cv (nb090AlphaDummy702 v u h))) (synCsn (synC0c)))) :=
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((synCfv (Class.cv (nb090AlphaDummy000 A)) (Class.cv
            (nb090AlphaDummy041 A)))).fv ∪ ((synCfv (Class.cv (nb090AlphaDummy000 A)) (Class.cv
            (nb090AlphaDummy042 A)))).fv) (by decide))
        (freshVar_injective (((synCfv (Class.cv h) (Class.cv (nb090AlphaDummy043 v u h)))).fv ∪
            ((synCfv (Class.cv h) (Class.cv (nb090AlphaDummy044 v u h)))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_700_ne_753 A) (nb090_alphaDummy_702_ne_755 v u h) <|
          TAlphaVar.there (nb090_alphaDummy_700_ne_754 A) (nb090_alphaDummy_702_ne_756 v u h) <|
          TAlphaVar.there (nb090_alphaDummy_700_ne_825 A) (nb090_alphaDummy_702_ne_826 v u h) <|
          TAlphaVar.there (nb090_alphaDummy_700_ne_823 A) (nb090_alphaDummy_702_ne_824 v u h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy700 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy702 v u h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_753_ne_760 A)
                    (nb090_alphaDummy_755_ne_763 v u h) <| TAlphaVar.there
                    (nb090_alphaDummy_753_ne_759 A) (nb090_alphaDummy_755_ne_762 v u h) <|
                  TAlphaVar.there (nb090_alphaDummy_753_ne_757 A)
                    (nb090_alphaDummy_755_ne_758 v u h) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_760_ne_767 A)
                            (nb090_alphaDummy_763_ne_768 v u h) <| TAlphaVar.there
                            (nb090_alphaDummy_760_ne_765 A) (nb090_alphaDummy_763_ne_766 v u h) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb090AlphaDummy753 A))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb090AlphaDummy755 v u h))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_761_ne_767 A)
                        (nb090_alphaDummy_764_ne_768 v u h) <| TAlphaVar.there
                        (nb090_alphaDummy_761_ne_765 A) (nb090_alphaDummy_764_ne_766 v u h) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy753 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb090AlphaDummy755 v u h))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy753 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb090AlphaDummy755 v u h))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_760_ne_771 A)
                    (nb090_alphaDummy_763_ne_772 v u h) <| TAlphaVar.there
                    (nb090_alphaDummy_760_ne_769 A) (nb090_alphaDummy_763_ne_770 v u h) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy753 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb090AlphaDummy755 v u h))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_761_ne_773 A) (nb090_alphaDummy_764_ne_774 v u h) <|
              TAlphaVar.there (nb090_alphaDummy_761_ne_769 A) (nb090_alphaDummy_764_ne_770 v u h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_753_ne_757 A) (nb090_alphaDummy_755_ne_758 v u h) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_753_ne_757 A) (nb090_alphaDummy_755_ne_758 v u h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_753_ne_757 A) (nb090_alphaDummy_755_ne_758 v u h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb090_compact_fv_empty_0640 (A : Class) :
    (nb090AlphaDummy827 A) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem

theorem nb090_compact_fv_empty_0641 (v : Var) :
    (nb090AlphaDummy828 v) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem

theorem nb090_compact_fv_empty_0642 (A : Class) :
    (nb090AlphaDummy829 A) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem

theorem nb090_compact_fv_empty_0643 (v : Var) :
    (nb090AlphaDummy830 v) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem

theorem nb090_compact_fv_empty_0644 (A : Class) :
    (nb090AlphaDummy832 A) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem

theorem nb090_compact_fv_empty_0645 (v : Var) :
    (nb090AlphaDummy834 v) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem

theorem nb090_compact_fv_empty_0646 (A : Class) :
    (nb090AlphaDummy831 A) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem

theorem nb090_compact_fv_empty_0647 (v : Var) :
    (nb090AlphaDummy833 v) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
