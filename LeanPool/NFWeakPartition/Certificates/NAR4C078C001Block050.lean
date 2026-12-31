/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block049

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part150`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0128`. -/
@[expose]
noncomputable def nb078SplitAlpha0128 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy921), (nb078AlphaDummy922 h)),
        ((nb078AlphaDummy890), (nb078AlphaDummy892 h)),
        ((nb078AlphaDummy889), (nb078AlphaDummy891 h)),
        ((nb078AlphaDummy919), (nb078AlphaDummy920 h)),
        ((nb078AlphaDummy893), (nb078AlphaDummy894 h)),
        ((nb078AlphaDummy848), (nb078AlphaDummy850 h)),
        ((nb078AlphaDummy847), (nb078AlphaDummy849 h)),
        ((nb078AlphaDummy851), (nb078AlphaDummy852 h)),
        ((nb078AlphaDummy962), (nb078AlphaDummy964 h)),
        ((nb078AlphaDummy961), (nb078AlphaDummy963 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy921))
          (synCcompl (synCphi (Class.cv (nb078AlphaDummy890))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy921)) (synCcompl (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy922 h))
          (synCcompl (synCphi (Class.cv (nb078AlphaDummy892 h))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy922 h))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_890_ne_897 (nb078_alphaDummy_892_ne_899 h) <|
          TAlphaVar.there nb078_alphaDummy_890_ne_898 (nb078_alphaDummy_892_ne_900 h) <|
          TAlphaVar.there nb078_alphaDummy_890_ne_923 (nb078_alphaDummy_892_ne_924 h) <|
          TAlphaVar.there nb078_alphaDummy_890_ne_921 (nb078_alphaDummy_892_ne_922 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy890))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy892 h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_897_ne_904 (nb078_alphaDummy_899_ne_907 h) <|
                  TAlphaVar.there nb078_alphaDummy_897_ne_903 (nb078_alphaDummy_899_ne_906 h) <|
                  TAlphaVar.there nb078_alphaDummy_897_ne_901 (nb078_alphaDummy_899_ne_902 h) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_904_ne_911
                            (nb078_alphaDummy_907_ne_912 h) <| TAlphaVar.there
                            nb078_alphaDummy_904_ne_909 (nb078_alphaDummy_907_ne_910 h) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy897))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy899 h))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_905_ne_911 (nb078_alphaDummy_908_ne_912 h) <|
                      TAlphaVar.there nb078_alphaDummy_905_ne_909 (nb078_alphaDummy_908_ne_910 h) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy897))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy899 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy897))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy899 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_904_ne_915 (nb078_alphaDummy_907_ne_916 h) <|
                  TAlphaVar.there nb078_alphaDummy_904_ne_913 (nb078_alphaDummy_907_ne_914 h) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy897))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy899 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_905_ne_917 (nb078_alphaDummy_908_ne_918 h) <|
              TAlphaVar.there nb078_alphaDummy_905_ne_913 (nb078_alphaDummy_908_ne_914 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_897_ne_901 (nb078_alphaDummy_899_ne_902 h) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_897_ne_901 (nb078_alphaDummy_899_ne_902 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_897_ne_901 (nb078_alphaDummy_899_ne_902 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb078_alphaDummy_002_ne_962 : nb078AlphaDummy002 ≠ nb078AlphaDummy962 := by
  unfold nb078AlphaDummy962
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1046 1)

theorem nb078_alphaDummy_h_ne_964 (h : Var) : h ≠ (nb078AlphaDummy964 h) := by
  unfold nb078AlphaDummy964
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1047 h) 1)

theorem nb078_alphaDummy_002_ne_961 : nb078AlphaDummy002 ≠ nb078AlphaDummy961 := by
  unfold nb078AlphaDummy961
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1046 0)

theorem nb078_alphaDummy_h_ne_963 (h : Var) : h ≠ (nb078AlphaDummy963 h) := by
  unfold nb078AlphaDummy963
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1047 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0129`. -/
@[expose]
noncomputable def nb078SplitAlpha0129 (x : Var) (y : Var) (h : Var) (dv_h_x : h ≠ x)
    (dv_x_y : x ≠ y) :
    TAlphaWff
      [((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (synWfun (Class.cv (nb078AlphaDummy002))) (Wff.neg
          (Wff.classEq (synCdm (Class.cv (nb078AlphaDummy002)))
            (Class.cv (nb078AlphaDummy003)))))
      (Wff.imp (synWfun (Class.cv h))
        (Wff.neg (Wff.classEq (synCdm (Class.cv h)) (Class.cv x)))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex (TAlphaWff.ex (TAlphaWff.neg (nb078SplitAlpha0112 x y h)))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfReflOn _ (synCid) (nb078WppRefl0372 x y h)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_768_ne_773)
                (Ne.symm (nb078_alphaDummy_771_ne_774 h)) <| TAlphaVar.there
                (Ne.symm nb078_alphaDummy_767_ne_773) (Ne.symm (nb078_alphaDummy_770_ne_774 h)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0113 x y h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex (TAlphaWff.neg (nb078SplitAlpha0114 x y h))) <| TAlphaWff.ex <|
      TAlphaWff.conj
        (TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0115 x y h))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_769_ne_812 (nb078_alphaDummy_772_ne_814 h) <|
                  TAlphaVar.there nb078_alphaDummy_769_ne_811 (nb078_alphaDummy_772_ne_813 h) <|
                  TAlphaVar.there nb078_alphaDummy_769_ne_841 (nb078_alphaDummy_772_ne_842 h) <|
                  TAlphaVar.there nb078_alphaDummy_769_ne_815 (nb078_alphaDummy_772_ne_816 h) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab (nb078SplitAlpha0116 x y h)) <| TAlphaClass.cab <| TAlphaWff.ex <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_848_ne_851)
                    (Ne.symm (nb078_alphaDummy_850_ne_852 h)) <| TAlphaVar.there
                    (Ne.symm nb078_alphaDummy_847_ne_851)
                    (Ne.symm (nb078_alphaDummy_849_ne_852 h)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0117 x y h))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_848_ne_854 (nb078_alphaDummy_850_ne_856 h) <|
                  TAlphaVar.there nb078_alphaDummy_848_ne_853 (nb078_alphaDummy_850_ne_855 h) <|
                  TAlphaVar.there nb078_alphaDummy_848_ne_883 (nb078_alphaDummy_850_ne_884 h) <|
                  TAlphaVar.there nb078_alphaDummy_848_ne_857 (nb078_alphaDummy_850_ne_858 h) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0118 x y h))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
                (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0119 x y h))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_847_ne_890 (nb078_alphaDummy_849_ne_892 h) <|
                  TAlphaVar.there nb078_alphaDummy_847_ne_889 (nb078_alphaDummy_849_ne_891 h) <|
                  TAlphaVar.there nb078_alphaDummy_847_ne_919 (nb078_alphaDummy_849_ne_920 h) <|
                  TAlphaVar.there nb078_alphaDummy_847_ne_893 (nb078_alphaDummy_849_ne_894 h) <|
                  TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0120 x y h))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
                (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_002_ne_848 (nb078_alphaDummy_h_ne_850 h) <|
          TAlphaVar.there nb078_alphaDummy_002_ne_847 (nb078_alphaDummy_h_ne_849 h) <|
          TAlphaVar.there nb078_alphaDummy_002_ne_851 (nb078_alphaDummy_h_ne_852 h) <|
          TAlphaVar.there nb078_alphaDummy_002_ne_769 (nb078_alphaDummy_h_ne_772 h) <|
          TAlphaVar.there nb078_alphaDummy_002_ne_768 (nb078_alphaDummy_h_ne_771 h) <|
          TAlphaVar.there nb078_alphaDummy_002_ne_767 (nb078_alphaDummy_h_ne_770 h) <|
          TAlphaVar.there nb078_alphaDummy_002_ne_773 (nb078_alphaDummy_h_ne_774 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0121 x y h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_768_ne_926 (nb078_alphaDummy_771_ne_928 h) <|
              TAlphaVar.there nb078_alphaDummy_768_ne_925 (nb078_alphaDummy_771_ne_927 h) <|
              TAlphaVar.there nb078_alphaDummy_768_ne_955 (nb078_alphaDummy_771_ne_956 h) <|
              TAlphaVar.there nb078_alphaDummy_768_ne_929 (nb078_alphaDummy_771_ne_930 h) <|
              TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab (nb078SplitAlpha0122 x y h)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_002_ne_769 (nb078_alphaDummy_h_ne_772 h) <|
      TAlphaVar.there nb078_alphaDummy_002_ne_768 (nb078_alphaDummy_h_ne_771 h) <|
      TAlphaVar.there nb078_alphaDummy_002_ne_767 (nb078_alphaDummy_h_ne_770 h) <|
      TAlphaVar.there nb078_alphaDummy_002_ne_773 (nb078_alphaDummy_h_ne_774 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
        (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0124 x y h)))) <|
      TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_848_ne_851)
                (Ne.symm (nb078_alphaDummy_850_ne_852 h)) <| TAlphaVar.there
                (Ne.symm nb078_alphaDummy_847_ne_851) (Ne.symm (nb078_alphaDummy_849_ne_852 h)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0125 x y h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_848_ne_854 (nb078_alphaDummy_850_ne_856 h) <|
              TAlphaVar.there nb078_alphaDummy_848_ne_853 (nb078_alphaDummy_850_ne_855 h) <|
              TAlphaVar.there nb078_alphaDummy_848_ne_883 (nb078_alphaDummy_850_ne_884 h) <|
              TAlphaVar.there nb078_alphaDummy_848_ne_857 (nb078_alphaDummy_850_ne_858 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0126 x y h))) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0127 x y h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_847_ne_890 (nb078_alphaDummy_849_ne_892 h) <|
              TAlphaVar.there nb078_alphaDummy_847_ne_889 (nb078_alphaDummy_849_ne_891 h) <|
              TAlphaVar.there nb078_alphaDummy_847_ne_919 (nb078_alphaDummy_849_ne_920 h) <|
              TAlphaVar.there nb078_alphaDummy_847_ne_893 (nb078_alphaDummy_849_ne_894 h) <|
              TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0128 x y h))) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_002_ne_848 (nb078_alphaDummy_h_ne_850 h) <|
      TAlphaVar.there nb078_alphaDummy_002_ne_847 (nb078_alphaDummy_h_ne_849 h) <|
      TAlphaVar.there nb078_alphaDummy_002_ne_851 (nb078_alphaDummy_h_ne_852 h) <|
      TAlphaVar.there nb078_alphaDummy_002_ne_962 (nb078_alphaDummy_h_ne_964 h) <|
      TAlphaVar.there nb078_alphaDummy_002_ne_961 (nb078_alphaDummy_h_ne_963 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cv <|
  TAlphaVar.there (freshVar_injective _ (by decide)) (Ne.symm dv_h_x) <|
  TAlphaVar.there (freshVar_injective _ (by decide)) dv_x_y (TAlphaVar.here _ _ _)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part151`. -/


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

theorem nb078_alphaDummy_1006_ne_1010 : nb078AlphaDummy1006 ≠ nb078AlphaDummy1010 := by
  unfold nb078AlphaDummy1010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1048 1)

theorem nb078_alphaDummy_1008_ne_1012 (h : Var) :
    (nb078AlphaDummy1008 h) ≠ (nb078AlphaDummy1012 h) := by
  unfold nb078AlphaDummy1012
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1050 h) 1)

theorem nb078_alphaDummy_1006_ne_1009 : nb078AlphaDummy1006 ≠ nb078AlphaDummy1009 := by
  unfold nb078AlphaDummy1009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1048 0)

theorem nb078_alphaDummy_1008_ne_1011 (h : Var) :
    (nb078AlphaDummy1008 h) ≠ (nb078AlphaDummy1011 h) := by
  unfold nb078AlphaDummy1011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1050 h) 0)

theorem nb078_alphaDummy_1006_ne_1015 : nb078AlphaDummy1006 ≠ nb078AlphaDummy1015 := by
  unfold nb078AlphaDummy1015
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1052 0)

theorem nb078_alphaDummy_1008_ne_1016 (h : Var) :
    (nb078AlphaDummy1008 h) ≠ (nb078AlphaDummy1016 h) := by
  unfold nb078AlphaDummy1016
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1053 h) 0)

theorem nb078_alphaDummy_1006_ne_1013 : nb078AlphaDummy1006 ≠ nb078AlphaDummy1013 := by
  unfold nb078AlphaDummy1013
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1049 0)

theorem nb078_alphaDummy_1008_ne_1014 (h : Var) :
    (nb078AlphaDummy1008 h) ≠ (nb078AlphaDummy1014 h) := by
  unfold nb078AlphaDummy1014
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1051 h) 0)

theorem nb078_alphaDummy_1010_ne_1017 : nb078AlphaDummy1010 ≠ nb078AlphaDummy1017 := by
  unfold nb078AlphaDummy1017
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1054 0)

theorem nb078_alphaDummy_1012_ne_1019 (h : Var) :
    (nb078AlphaDummy1012 h) ≠ (nb078AlphaDummy1019 h) := by
  unfold nb078AlphaDummy1019
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1055 h) 0)

theorem nb078_alphaDummy_1010_ne_1018 : nb078AlphaDummy1010 ≠ nb078AlphaDummy1018 := by
  unfold nb078AlphaDummy1018
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1054 1)

theorem nb078_alphaDummy_1012_ne_1020 (h : Var) :
    (nb078AlphaDummy1012 h) ≠ (nb078AlphaDummy1020 h) := by
  unfold nb078AlphaDummy1020
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1055 h) 1)

theorem nb078_alphaDummy_1017_ne_1024 : nb078AlphaDummy1017 ≠ nb078AlphaDummy1024 := by
  unfold nb078AlphaDummy1024
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1058 1)

theorem nb078_alphaDummy_1019_ne_1027 (h : Var) :
    (nb078AlphaDummy1019 h) ≠ (nb078AlphaDummy1027 h) := by
  unfold nb078AlphaDummy1027
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1059 h) 1)

theorem nb078_alphaDummy_1017_ne_1023 : nb078AlphaDummy1017 ≠ nb078AlphaDummy1023 := by
  unfold nb078AlphaDummy1023
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1058 0)

theorem nb078_alphaDummy_1019_ne_1026 (h : Var) :
    (nb078AlphaDummy1019 h) ≠ (nb078AlphaDummy1026 h) := by
  unfold nb078AlphaDummy1026
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1059 h) 0)

theorem nb078_alphaDummy_1017_ne_1021 : nb078AlphaDummy1017 ≠ nb078AlphaDummy1021 := by
  unfold nb078AlphaDummy1021
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1056 0)

theorem nb078_alphaDummy_1019_ne_1022 (h : Var) :
    (nb078AlphaDummy1019 h) ≠ (nb078AlphaDummy1022 h) := by
  unfold nb078AlphaDummy1022
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1057 h) 0)

theorem nb078_alphaDummy_1024_ne_1031 : nb078AlphaDummy1024 ≠ nb078AlphaDummy1031 := by
  unfold nb078AlphaDummy1031
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1062 0)

theorem nb078_alphaDummy_1027_ne_1032 (h : Var) :
    (nb078AlphaDummy1027 h) ≠ (nb078AlphaDummy1032 h) := by
  unfold nb078AlphaDummy1032
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1063 h) 0)

theorem nb078_alphaDummy_1024_ne_1029 : nb078AlphaDummy1024 ≠ nb078AlphaDummy1029 := by
  unfold nb078AlphaDummy1029
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1060 0)

theorem nb078_alphaDummy_1027_ne_1030 (h : Var) :
    (nb078AlphaDummy1027 h) ≠ (nb078AlphaDummy1030 h) := by
  unfold nb078AlphaDummy1030
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1061 h) 0)

theorem nb078_alphaDummy_1025_ne_1031 : nb078AlphaDummy1025 ≠ nb078AlphaDummy1031 := by
  unfold nb078AlphaDummy1031
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1066 0)

theorem nb078_alphaDummy_1028_ne_1032 (h : Var) :
    (nb078AlphaDummy1028 h) ≠ (nb078AlphaDummy1032 h) := by
  unfold nb078AlphaDummy1032
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1067 h) 0)

theorem nb078_alphaDummy_1025_ne_1029 : nb078AlphaDummy1025 ≠ nb078AlphaDummy1029 := by
  unfold nb078AlphaDummy1029
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1064 0)

theorem nb078_alphaDummy_1028_ne_1030 (h : Var) :
    (nb078AlphaDummy1028 h) ≠ (nb078AlphaDummy1030 h) := by
  unfold nb078AlphaDummy1030
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1065 h) 0)

theorem nb078_alphaDummy_1024_ne_1035 : nb078AlphaDummy1024 ≠ nb078AlphaDummy1035 := by
  unfold nb078AlphaDummy1035
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1070 0)

theorem nb078_alphaDummy_1027_ne_1036 (h : Var) :
    (nb078AlphaDummy1027 h) ≠ (nb078AlphaDummy1036 h) := by
  unfold nb078AlphaDummy1036
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1071 h) 0)

theorem nb078_alphaDummy_1024_ne_1033 : nb078AlphaDummy1024 ≠ nb078AlphaDummy1033 := by
  unfold nb078AlphaDummy1033
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1068 0)

theorem nb078_alphaDummy_1027_ne_1034 (h : Var) :
    (nb078AlphaDummy1027 h) ≠ (nb078AlphaDummy1034 h) := by
  unfold nb078AlphaDummy1034
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1069 h) 0)

theorem nb078_alphaDummy_1025_ne_1037 : nb078AlphaDummy1025 ≠ nb078AlphaDummy1037 := by
  unfold nb078AlphaDummy1037
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1074 0)

theorem nb078_alphaDummy_1028_ne_1038 (h : Var) :
    (nb078AlphaDummy1028 h) ≠ (nb078AlphaDummy1038 h) := by
  unfold nb078AlphaDummy1038
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1075 h) 0)

theorem nb078_alphaDummy_1025_ne_1033 : nb078AlphaDummy1025 ≠ nb078AlphaDummy1033 := by
  unfold nb078AlphaDummy1033
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1072 0)

theorem nb078_alphaDummy_1028_ne_1034 (h : Var) :
    (nb078AlphaDummy1028 h) ≠ (nb078AlphaDummy1034 h) := by
  unfold nb078AlphaDummy1034
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1073 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0130`. -/
@[expose]
noncomputable def nb078SplitAlpha0130 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1015), (nb078AlphaDummy1016 h)),
        ((nb078AlphaDummy1013), (nb078AlphaDummy1014 h)),
        ((nb078AlphaDummy1006), (nb078AlphaDummy1008 h)),
        ((nb078AlphaDummy1005), (nb078AlphaDummy1007 h)),
        ((nb078AlphaDummy1003), (nb078AlphaDummy1004 y h)),
        ((nb078AlphaDummy1001), (nb078AlphaDummy1002 y h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1015))
          (Class.cab (nb078AlphaDummy1009)
            (synWrex (nb078AlphaDummy1010) (Class.cv (nb078AlphaDummy1006))
              (Wff.classEq (Class.cv (nb078AlphaDummy1009))
                (synCphi (Class.cv (nb078AlphaDummy1010))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1015)) (Class.cab (nb078AlphaDummy1009)
              (synWrex (nb078AlphaDummy1010) (Class.cv (nb078AlphaDummy1006))
                (Wff.classEq (Class.cv (nb078AlphaDummy1009))
                  (synCphi (Class.cv (nb078AlphaDummy1010)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1016 h))
          (Class.cab (nb078AlphaDummy1011 h)
            (synWrex (nb078AlphaDummy1012 h) (Class.cv (nb078AlphaDummy1008 h))
              (Wff.classEq (Class.cv (nb078AlphaDummy1011 h))
                (synCphi (Class.cv (nb078AlphaDummy1012 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1016 h))
            (Class.cab (nb078AlphaDummy1011 h)
              (synWrex (nb078AlphaDummy1012 h) (Class.cv (nb078AlphaDummy1008 h))
                (Wff.classEq (Class.cv (nb078AlphaDummy1011 h))
                  (synCphi (Class.cv (nb078AlphaDummy1012 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1006_ne_1010 (nb078_alphaDummy_1008_ne_1012 h) <|
      TAlphaVar.there nb078_alphaDummy_1006_ne_1009 (nb078_alphaDummy_1008_ne_1011 h) <|
      TAlphaVar.there nb078_alphaDummy_1006_ne_1015 (nb078_alphaDummy_1008_ne_1016 h) <|
      TAlphaVar.there nb078_alphaDummy_1006_ne_1013 (nb078_alphaDummy_1008_ne_1014 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy1006))).fv ∪ ((Class.cv
            (nb078AlphaDummy1005))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy1008 h))).fv ∪ ((Class.cv
            (nb078AlphaDummy1007 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1010_ne_1017 (nb078_alphaDummy_1012_ne_1019 h) <|
      TAlphaVar.there nb078_alphaDummy_1010_ne_1018 (nb078_alphaDummy_1012_ne_1020 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy1010))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy1012 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1017_ne_1024 (nb078_alphaDummy_1019_ne_1027 h) <|
              TAlphaVar.there nb078_alphaDummy_1017_ne_1023 (nb078_alphaDummy_1019_ne_1026 h) <|
              TAlphaVar.there nb078_alphaDummy_1017_ne_1021 (nb078_alphaDummy_1019_ne_1022 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_1024_ne_1031
                        (nb078_alphaDummy_1027_ne_1032 h) <| TAlphaVar.there
                        nb078_alphaDummy_1024_ne_1029 (nb078_alphaDummy_1027_ne_1030 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy1017))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy1019 h))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_1025_ne_1031 (nb078_alphaDummy_1028_ne_1032 h) <|
                  TAlphaVar.there nb078_alphaDummy_1025_ne_1029 (nb078_alphaDummy_1028_ne_1030 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1017))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1019 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1017))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1019 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1024_ne_1035 (nb078_alphaDummy_1027_ne_1036 h) <|
              TAlphaVar.there nb078_alphaDummy_1024_ne_1033 (nb078_alphaDummy_1027_ne_1034 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1017))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1019 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1025_ne_1037 (nb078_alphaDummy_1028_ne_1038 h) <|
          TAlphaVar.there nb078_alphaDummy_1025_ne_1033 (nb078_alphaDummy_1028_ne_1034 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1017_ne_1021 (nb078_alphaDummy_1019_ne_1022 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1017_ne_1021 (nb078_alphaDummy_1019_ne_1022 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1017_ne_1021 (nb078_alphaDummy_1019_ne_1022 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
