/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block057

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part170`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0151`. -/
@[expose]
noncomputable def nb078SplitAlpha0151 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy895), (nb078AlphaDummy896 h)),
        ((nb078AlphaDummy893), (nb078AlphaDummy894 h)),
        ((nb078AlphaDummy848), (nb078AlphaDummy850 h)),
        ((nb078AlphaDummy847), (nb078AlphaDummy849 h)),
        ((nb078AlphaDummy851), (nb078AlphaDummy852 h)),
        ((nb078AlphaDummy1051), (nb078AlphaDummy1054 h)),
        ((nb078AlphaDummy1050), (nb078AlphaDummy1053 h)),
        ((nb078AlphaDummy1049), (nb078AlphaDummy1052 h)),
        ((nb078AlphaDummy1055), (nb078AlphaDummy1056 h)),
        ((nb078AlphaDummy1047), (nb078AlphaDummy1048 h)),
        ((nb078AlphaDummy1045), (nb078AlphaDummy1046 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy895))
          (Class.cab (nb078AlphaDummy889)
            (synWrex (nb078AlphaDummy890) (Class.cv (nb078AlphaDummy848))
              (Wff.classEq (Class.cv (nb078AlphaDummy889))
                (synCphi (Class.cv (nb078AlphaDummy890))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy895)) (Class.cab (nb078AlphaDummy889)
              (synWrex (nb078AlphaDummy890) (Class.cv (nb078AlphaDummy848))
                (Wff.classEq (Class.cv (nb078AlphaDummy889))
                  (synCphi (Class.cv (nb078AlphaDummy890)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy896 h))
          (Class.cab (nb078AlphaDummy891 h)
            (synWrex (nb078AlphaDummy892 h) (Class.cv (nb078AlphaDummy850 h))
              (Wff.classEq (Class.cv (nb078AlphaDummy891 h))
                (synCphi (Class.cv (nb078AlphaDummy892 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy896 h))
            (Class.cab (nb078AlphaDummy891 h)
              (synWrex (nb078AlphaDummy892 h) (Class.cv (nb078AlphaDummy850 h))
                (Wff.classEq (Class.cv (nb078AlphaDummy891 h))
                  (synCphi (Class.cv (nb078AlphaDummy892 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_848_ne_890 (nb078_alphaDummy_850_ne_892 h) <|
      TAlphaVar.there nb078_alphaDummy_848_ne_889 (nb078_alphaDummy_850_ne_891 h) <|
      TAlphaVar.there nb078_alphaDummy_848_ne_895 (nb078_alphaDummy_850_ne_896 h) <|
      TAlphaVar.there nb078_alphaDummy_848_ne_893 (nb078_alphaDummy_850_ne_894 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy848))).fv ∪ ((Class.cv
            (nb078AlphaDummy847))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy850 h))).fv ∪ ((Class.cv (nb078AlphaDummy849
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_890_ne_897 (nb078_alphaDummy_892_ne_899 h) <|
      TAlphaVar.there nb078_alphaDummy_890_ne_898 (nb078_alphaDummy_892_ne_900 h) <|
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
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_904_ne_911 (nb078_alphaDummy_907_ne_912 h) <|
                      TAlphaVar.there nb078_alphaDummy_904_ne_909 (nb078_alphaDummy_907_ne_910 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy897))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy899 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_905_ne_911 (nb078_alphaDummy_908_ne_912 h) <|
                  TAlphaVar.there nb078_alphaDummy_905_ne_909 (nb078_alphaDummy_908_ne_910 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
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
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part171`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0152`. -/
@[expose]
noncomputable def nb078SplitAlpha0152 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy923), (nb078AlphaDummy924 h)),
        ((nb078AlphaDummy921), (nb078AlphaDummy922 h)),
        ((nb078AlphaDummy890), (nb078AlphaDummy892 h)),
        ((nb078AlphaDummy889), (nb078AlphaDummy891 h)),
        ((nb078AlphaDummy919), (nb078AlphaDummy920 h)),
        ((nb078AlphaDummy893), (nb078AlphaDummy894 h)),
        ((nb078AlphaDummy848), (nb078AlphaDummy850 h)),
        ((nb078AlphaDummy847), (nb078AlphaDummy849 h)),
        ((nb078AlphaDummy851), (nb078AlphaDummy852 h)),
        ((nb078AlphaDummy1051), (nb078AlphaDummy1054 h)),
        ((nb078AlphaDummy1050), (nb078AlphaDummy1053 h)),
        ((nb078AlphaDummy1049), (nb078AlphaDummy1052 h)),
        ((nb078AlphaDummy1055), (nb078AlphaDummy1056 h)),
        ((nb078AlphaDummy1047), (nb078AlphaDummy1048 h)),
        ((nb078AlphaDummy1045), (nb078AlphaDummy1046 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy923))
          (synCphi (Class.cv (nb078AlphaDummy890)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy923))
            (synCphi (Class.cv (nb078AlphaDummy890))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy924 h))
          (synCphi (Class.cv (nb078AlphaDummy892 h)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy924 h))
            (synCphi (Class.cv (nb078AlphaDummy892 h)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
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
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_904_ne_911 (nb078_alphaDummy_907_ne_912 h) <|
                      TAlphaVar.there nb078_alphaDummy_904_ne_909 (nb078_alphaDummy_907_ne_910 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy897))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy899 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_905_ne_911 (nb078_alphaDummy_908_ne_912 h) <|
                  TAlphaVar.there nb078_alphaDummy_905_ne_909 (nb078_alphaDummy_908_ne_910 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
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
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb078_alphaDummy_1050_ne_1055 : nb078AlphaDummy1050 ≠ nb078AlphaDummy1055 := by
  unfold nb078AlphaDummy1055
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1098 0)

theorem nb078_alphaDummy_1053_ne_1056 (h : Var) :
    (nb078AlphaDummy1053 h) ≠ (nb078AlphaDummy1056 h) := by
  unfold nb078AlphaDummy1056
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1099 h) 0)

theorem nb078_alphaDummy_1049_ne_1055 : nb078AlphaDummy1049 ≠ nb078AlphaDummy1055 := by
  unfold nb078AlphaDummy1055
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1096 0)

theorem nb078_alphaDummy_1052_ne_1056 (h : Var) :
    (nb078AlphaDummy1052 h) ≠ (nb078AlphaDummy1056 h) := by
  unfold nb078AlphaDummy1056
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1097 h) 0)

theorem nb078_alphaDummy_1050_ne_1058 : nb078AlphaDummy1050 ≠ nb078AlphaDummy1058 := by
  unfold nb078AlphaDummy1058
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1128 1)

theorem nb078_alphaDummy_1053_ne_1060 (h : Var) :
    (nb078AlphaDummy1053 h) ≠ (nb078AlphaDummy1060 h) := by
  unfold nb078AlphaDummy1060
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1130 h) 1)

theorem nb078_alphaDummy_1050_ne_1057 : nb078AlphaDummy1050 ≠ nb078AlphaDummy1057 := by
  unfold nb078AlphaDummy1057
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1128 0)

theorem nb078_alphaDummy_1053_ne_1059 (h : Var) :
    (nb078AlphaDummy1053 h) ≠ (nb078AlphaDummy1059 h) := by
  unfold nb078AlphaDummy1059
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1130 h) 0)

theorem nb078_alphaDummy_1050_ne_1087 : nb078AlphaDummy1050 ≠ nb078AlphaDummy1087 := by
  unfold nb078AlphaDummy1087
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1132 0)

theorem nb078_alphaDummy_1053_ne_1088 (h : Var) :
    (nb078AlphaDummy1053 h) ≠ (nb078AlphaDummy1088 h) := by
  unfold nb078AlphaDummy1088
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1133 h) 0)

theorem nb078_alphaDummy_1050_ne_1061 : nb078AlphaDummy1050 ≠ nb078AlphaDummy1061 := by
  unfold nb078AlphaDummy1061
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1129 0)

theorem nb078_alphaDummy_1053_ne_1062 (h : Var) :
    (nb078AlphaDummy1053 h) ≠ (nb078AlphaDummy1062 h) := by
  unfold nb078AlphaDummy1062
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1131 h) 0)

theorem nb078_alphaDummy_1051_ne_1094 : nb078AlphaDummy1051 ≠ nb078AlphaDummy1094 := by
  unfold nb078AlphaDummy1094
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1166 1)

theorem nb078_alphaDummy_1054_ne_1096 (h : Var) :
    (nb078AlphaDummy1054 h) ≠ (nb078AlphaDummy1096 h) := by
  unfold nb078AlphaDummy1096
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1168 h) 1)

theorem nb078_alphaDummy_1051_ne_1093 : nb078AlphaDummy1051 ≠ nb078AlphaDummy1093 := by
  unfold nb078AlphaDummy1093
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1166 0)

theorem nb078_alphaDummy_1054_ne_1095 (h : Var) :
    (nb078AlphaDummy1054 h) ≠ (nb078AlphaDummy1095 h) := by
  unfold nb078AlphaDummy1095
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1168 h) 0)

theorem nb078_alphaDummy_1051_ne_1123 : nb078AlphaDummy1051 ≠ nb078AlphaDummy1123 := by
  unfold nb078AlphaDummy1123
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1170 0)

theorem nb078_alphaDummy_1054_ne_1124 (h : Var) :
    (nb078AlphaDummy1054 h) ≠ (nb078AlphaDummy1124 h) := by
  unfold nb078AlphaDummy1124
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1171 h) 0)

theorem nb078_alphaDummy_1051_ne_1097 : nb078AlphaDummy1051 ≠ nb078AlphaDummy1097 := by
  unfold nb078AlphaDummy1097
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1167 0)

theorem nb078_alphaDummy_1054_ne_1098 (h : Var) :
    (nb078AlphaDummy1054 h) ≠ (nb078AlphaDummy1098 h) := by
  unfold nb078AlphaDummy1098
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1169 h) 0)

theorem nb078_alphaDummy_1050_ne_1208 : nb078AlphaDummy1050 ≠ nb078AlphaDummy1208 := by
  unfold nb078AlphaDummy1208
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1296 1)

theorem nb078_alphaDummy_1053_ne_1210 (h : Var) :
    (nb078AlphaDummy1053 h) ≠ (nb078AlphaDummy1210 h) := by
  unfold nb078AlphaDummy1210
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1298 h) 1)

theorem nb078_alphaDummy_1050_ne_1207 : nb078AlphaDummy1050 ≠ nb078AlphaDummy1207 := by
  unfold nb078AlphaDummy1207
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1296 0)

theorem nb078_alphaDummy_1053_ne_1209 (h : Var) :
    (nb078AlphaDummy1053 h) ≠ (nb078AlphaDummy1209 h) := by
  unfold nb078AlphaDummy1209
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1298 h) 0)

theorem nb078_alphaDummy_1050_ne_1237 : nb078AlphaDummy1050 ≠ nb078AlphaDummy1237 := by
  unfold nb078AlphaDummy1237
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1300 0)

theorem nb078_alphaDummy_1053_ne_1238 (h : Var) :
    (nb078AlphaDummy1053 h) ≠ (nb078AlphaDummy1238 h) := by
  unfold nb078AlphaDummy1238
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1301 h) 0)

theorem nb078_alphaDummy_1050_ne_1211 : nb078AlphaDummy1050 ≠ nb078AlphaDummy1211 := by
  unfold nb078AlphaDummy1211
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1297 0)

theorem nb078_alphaDummy_1053_ne_1212 (h : Var) :
    (nb078AlphaDummy1053 h) ≠ (nb078AlphaDummy1212 h) := by
  unfold nb078AlphaDummy1212
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1299 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0153`. -/
@[expose]
noncomputable def nb078SplitAlpha0153 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1050), (nb078AlphaDummy1053 h)),
        ((nb078AlphaDummy1049), (nb078AlphaDummy1052 h)),
        ((nb078AlphaDummy1055), (nb078AlphaDummy1056 h)),
        ((nb078AlphaDummy1047), (nb078AlphaDummy1048 h)),
        ((nb078AlphaDummy1045), (nb078AlphaDummy1046 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classEq (Class.cv (nb078AlphaDummy1055))
          (synCop (Class.cv (nb078AlphaDummy1049)) (Class.cv (nb078AlphaDummy1050))))
        (Wff.neg (synWex (nb078AlphaDummy1051) (synWa
              (synWbr (Class.cv (nb078AlphaDummy1049))
                (synCcnv (synCcnv (Class.cv (nb078AlphaDummy002))))
                (Class.cv (nb078AlphaDummy1051)))
              (synWbr (Class.cv (nb078AlphaDummy1051))
                (synCcnv (Class.cv (nb078AlphaDummy002)))
                (Class.cv (nb078AlphaDummy1050)))))))
      (Wff.imp (Wff.classEq (Class.cv (nb078AlphaDummy1056 h))
          (synCop (Class.cv (nb078AlphaDummy1052 h)) (Class.cv (nb078AlphaDummy1053 h))))
        (Wff.neg (synWex (nb078AlphaDummy1054 h) (synWa
              (synWbr (Class.cv (nb078AlphaDummy1052 h))
                (synCcnv (synCcnv (Class.cv h))) (Class.cv (nb078AlphaDummy1054 h)))
              (synWbr (Class.cv (nb078AlphaDummy1054 h)) (synCcnv (Class.cv h))
                (Class.cv (nb078AlphaDummy1053 h))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_1050_ne_1055)
            (Ne.symm (nb078_alphaDummy_1053_ne_1056 h)) <| TAlphaVar.there
            (Ne.symm nb078_alphaDummy_1049_ne_1055) (Ne.symm (nb078_alphaDummy_1052_ne_1056 h)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0134 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1050_ne_1058 (nb078_alphaDummy_1053_ne_1060 h) <|
          TAlphaVar.there nb078_alphaDummy_1050_ne_1057 (nb078_alphaDummy_1053_ne_1059 h) <|
          TAlphaVar.there nb078_alphaDummy_1050_ne_1087 (nb078_alphaDummy_1053_ne_1088 h) <|
          TAlphaVar.there nb078_alphaDummy_1050_ne_1061 (nb078_alphaDummy_1053_ne_1062 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy1049))).fv ∪ ((Class.cv
                (nb078AlphaDummy1050))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy1052 h))).fv ∪ ((Class.cv
                (nb078AlphaDummy1053 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0135 x y h)))) <|
  TAlphaWff.neg <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0136 x y h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1051_ne_1094 (nb078_alphaDummy_1054_ne_1096 h) <|
              TAlphaVar.there nb078_alphaDummy_1051_ne_1093 (nb078_alphaDummy_1054_ne_1095 h) <|
              TAlphaVar.there nb078_alphaDummy_1051_ne_1123 (nb078_alphaDummy_1054_ne_1124 h) <|
              TAlphaVar.there nb078_alphaDummy_1051_ne_1097 (nb078_alphaDummy_1054_ne_1098 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1049))).fv ∪ ((Class.cv
                    (nb078AlphaDummy1051))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1052 h))).fv ∪ ((Class.cv
                    (nb078AlphaDummy1054 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0137 x y h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.ex (TAlphaWff.neg (nb078SplitAlpha0146 x y h)))) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0147 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1050_ne_1208 (nb078_alphaDummy_1053_ne_1210 h) <|
          TAlphaVar.there nb078_alphaDummy_1050_ne_1207 (nb078_alphaDummy_1053_ne_1209 h) <|
          TAlphaVar.there nb078_alphaDummy_1050_ne_1237 (nb078_alphaDummy_1053_ne_1238 h) <|
          TAlphaVar.there nb078_alphaDummy_1050_ne_1211 (nb078_alphaDummy_1053_ne_1212 h) <|
          TAlphaVar.there
            (freshVar_injective (((synCcnv (Class.cv (nb078AlphaDummy002)))).fv ∪ ((synCcnv (synCcnv
                (Class.cv (nb078AlphaDummy002))))).fv) (by decide))
            (freshVar_injective (((synCcnv (Class.cv h))).fv ∪ ((synCcnv (synCcnv (Class.cv
                h)))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy1051))).fv ∪ ((Class.cv
                (nb078AlphaDummy1050))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy1054 h))).fv ∪ ((Class.cv
                (nb078AlphaDummy1053 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0148 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cab <|
  TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_848_ne_851)
            (Ne.symm (nb078_alphaDummy_850_ne_852 h)) <| TAlphaVar.there
            (Ne.symm nb078_alphaDummy_847_ne_851) (Ne.symm (nb078_alphaDummy_849_ne_852 h)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0149 x y h))) <|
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
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy847))).fv ∪ ((Class.cv
                (nb078AlphaDummy848))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy849 h))).fv ∪ ((Class.cv
                (nb078AlphaDummy850 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0150 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0151 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_847_ne_890 (nb078_alphaDummy_849_ne_892 h) <|
          TAlphaVar.there nb078_alphaDummy_847_ne_889 (nb078_alphaDummy_849_ne_891 h) <|
          TAlphaVar.there nb078_alphaDummy_847_ne_919 (nb078_alphaDummy_849_ne_920 h) <|
          TAlphaVar.there nb078_alphaDummy_847_ne_893 (nb078_alphaDummy_849_ne_894 h) <|
          TAlphaVar.there (freshVar_injective (((Class.cv (nb078AlphaDummy002))).fv) (by decide))
            (freshVar_injective (((Class.cv h)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy848))).fv ∪ ((Class.cv
                (nb078AlphaDummy847))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy850 h))).fv ∪ ((Class.cv
                (nb078AlphaDummy849 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0152 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
  TAlphaVar.there nb078_alphaDummy_002_ne_848 (nb078_alphaDummy_h_ne_850 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_847 (nb078_alphaDummy_h_ne_849 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_851 (nb078_alphaDummy_h_ne_852 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1051 (nb078_alphaDummy_h_ne_1054 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1050 (nb078_alphaDummy_h_ne_1053 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1049 (nb078_alphaDummy_h_ne_1052 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1055 (nb078_alphaDummy_h_ne_1056 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1047 (nb078_alphaDummy_h_ne_1048 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1045 (nb078_alphaDummy_h_ne_1046 h) (TAlphaVar.here _ _ _)

theorem nb078_wpp_notmem_3138 : (nb078AlphaDummy1047) ∉ ((synCid)).fv := by
  simpa only [fv_syn_cid] using (nb078_compact_fv_empty_0816)

theorem nb078_wpp_notmem_3139 (h : Var) : (nb078AlphaDummy1048 h) ∉ ((synCid)).fv :=
  by simpa only [fv_syn_cid] using (nb078_compact_fv_empty_0817 h)

theorem nb078_wpp_notmem_3140 : (nb078AlphaDummy1045) ∉ ((synCid)).fv := by
  simpa only [fv_syn_cid] using (nb078_compact_fv_empty_0818)

theorem nb078_wpp_notmem_3141 (h : Var) : (nb078AlphaDummy1046 h) ∉ ((synCid)).fv :=
  by simpa only [fv_syn_cid] using (nb078_compact_fv_empty_0819 h)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
