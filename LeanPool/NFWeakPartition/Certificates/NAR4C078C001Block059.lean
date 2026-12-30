/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.AlphaSupport.NAR4C078C001Part172Stage1

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part172`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_wpp_refl_0509`. -/
@[expose]
noncomputable def nb078WppRefl0509 (x : Var) (y : Var) (h : Var) :
    TReflOn
      [((nb078AlphaDummy1047), (nb078AlphaDummy1048 h)),
        ((nb078AlphaDummy1045), (nb078AlphaDummy1046 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      ((synCid)).fv :=
  TEnvFresh.reflOn (nb078_compact_envfresh_0509 x y h)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0154`. -/
@[expose]
noncomputable def nb078SplitAlpha0154 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1063), (nb078AlphaDummy1064 h)),
        ((nb078AlphaDummy1061), (nb078AlphaDummy1062 h)),
        ((nb078AlphaDummy1050), (nb078AlphaDummy1053 h)),
        ((nb078AlphaDummy1049), (nb078AlphaDummy1052 h)),
        ((nb078AlphaDummy1055), (nb078AlphaDummy1056 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1063))
          (Class.cab (nb078AlphaDummy1057)
            (synWrex (nb078AlphaDummy1058) (Class.cv (nb078AlphaDummy1049))
              (Wff.classEq (Class.cv (nb078AlphaDummy1057))
                (synCphi (Class.cv (nb078AlphaDummy1058))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1063)) (Class.cab (nb078AlphaDummy1057)
              (synWrex (nb078AlphaDummy1058) (Class.cv (nb078AlphaDummy1049))
                (Wff.classEq (Class.cv (nb078AlphaDummy1057))
                  (synCphi (Class.cv (nb078AlphaDummy1058)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1064 h))
          (Class.cab (nb078AlphaDummy1059 h)
            (synWrex (nb078AlphaDummy1060 h) (Class.cv (nb078AlphaDummy1052 h))
              (Wff.classEq (Class.cv (nb078AlphaDummy1059 h))
                (synCphi (Class.cv (nb078AlphaDummy1060 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1064 h))
            (Class.cab (nb078AlphaDummy1059 h)
              (synWrex (nb078AlphaDummy1060 h) (Class.cv (nb078AlphaDummy1052 h))
                (Wff.classEq (Class.cv (nb078AlphaDummy1059 h))
                  (synCphi (Class.cv (nb078AlphaDummy1060 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1049_ne_1058 (nb078_alphaDummy_1052_ne_1060 h) <|
      TAlphaVar.there nb078_alphaDummy_1049_ne_1057 (nb078_alphaDummy_1052_ne_1059 h) <|
      TAlphaVar.there nb078_alphaDummy_1049_ne_1063 (nb078_alphaDummy_1052_ne_1064 h) <|
      TAlphaVar.there nb078_alphaDummy_1049_ne_1061 (nb078_alphaDummy_1052_ne_1062 h) <|
      TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb078AlphaDummy002)))).fv ∪ ((synCcnv (synCcnv
            (Class.cv (nb078AlphaDummy002))))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv h))).fv ∪ ((synCcnv (synCcnv (Class.cv h)))).fv)
            (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy1049))).fv ∪ ((Class.cv
            (nb078AlphaDummy1050))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy1052 h))).fv ∪ ((Class.cv
            (nb078AlphaDummy1053 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1058_ne_1065 (nb078_alphaDummy_1060_ne_1067 h) <|
      TAlphaVar.there nb078_alphaDummy_1058_ne_1066 (nb078_alphaDummy_1060_ne_1068 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy1058))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy1060 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1065_ne_1072 (nb078_alphaDummy_1067_ne_1075 h) <|
              TAlphaVar.there nb078_alphaDummy_1065_ne_1071 (nb078_alphaDummy_1067_ne_1074 h) <|
              TAlphaVar.there nb078_alphaDummy_1065_ne_1069 (nb078_alphaDummy_1067_ne_1070 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_1072_ne_1079
                        (nb078_alphaDummy_1075_ne_1080 h) <| TAlphaVar.there
                        nb078_alphaDummy_1072_ne_1077 (nb078_alphaDummy_1075_ne_1078 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy1065))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy1067 h))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_1073_ne_1079 (nb078_alphaDummy_1076_ne_1080 h) <|
                  TAlphaVar.there nb078_alphaDummy_1073_ne_1077 (nb078_alphaDummy_1076_ne_1078 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1065))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1067 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1065))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1067 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1072_ne_1083 (nb078_alphaDummy_1075_ne_1084 h) <|
              TAlphaVar.there nb078_alphaDummy_1072_ne_1081 (nb078_alphaDummy_1075_ne_1082 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1065))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1067 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1073_ne_1085 (nb078_alphaDummy_1076_ne_1086 h) <|
          TAlphaVar.there nb078_alphaDummy_1073_ne_1081 (nb078_alphaDummy_1076_ne_1082 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1065_ne_1069 (nb078_alphaDummy_1067_ne_1070 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1065_ne_1069 (nb078_alphaDummy_1067_ne_1070 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1065_ne_1069 (nb078_alphaDummy_1067_ne_1070 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part173`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0155`. -/
@[expose]
noncomputable def nb078SplitAlpha0155 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1058), (nb078AlphaDummy1060 h)),
        ((nb078AlphaDummy1057), (nb078AlphaDummy1059 h)),
        ((nb078AlphaDummy1087), (nb078AlphaDummy1088 h)),
        ((nb078AlphaDummy1061), (nb078AlphaDummy1062 h)),
        ((nb078AlphaDummy1050), (nb078AlphaDummy1053 h)),
        ((nb078AlphaDummy1049), (nb078AlphaDummy1052 h)),
        ((nb078AlphaDummy1055), (nb078AlphaDummy1056 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.classEq (Class.cv (nb078AlphaDummy1057))
        (synCun (synCphi (Class.cv (nb078AlphaDummy1058))) (synCsn (synC0c))))
      (Wff.classEq (Class.cv (nb078AlphaDummy1059 h))
        (synCun (synCphi (Class.cv (nb078AlphaDummy1060 h))) (synCsn (synC0c)))) :=
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy1049))).fv ∪ ((Class.cv
            (nb078AlphaDummy1050))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy1052 h))).fv ∪ ((Class.cv
            (nb078AlphaDummy1053 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1058_ne_1065 (nb078_alphaDummy_1060_ne_1067 h) <|
          TAlphaVar.there nb078_alphaDummy_1058_ne_1066 (nb078_alphaDummy_1060_ne_1068 h) <|
          TAlphaVar.there nb078_alphaDummy_1058_ne_1091 (nb078_alphaDummy_1060_ne_1092 h) <|
          TAlphaVar.there nb078_alphaDummy_1058_ne_1089 (nb078_alphaDummy_1060_ne_1090 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy1058))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy1060 h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_1065_ne_1072 (nb078_alphaDummy_1067_ne_1075 h) <|
                  TAlphaVar.there nb078_alphaDummy_1065_ne_1071 (nb078_alphaDummy_1067_ne_1074 h) <|
                  TAlphaVar.there nb078_alphaDummy_1065_ne_1069 (nb078_alphaDummy_1067_ne_1070 h) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_1072_ne_1079
                            (nb078_alphaDummy_1075_ne_1080 h) <| TAlphaVar.there
                            nb078_alphaDummy_1072_ne_1077 (nb078_alphaDummy_1075_ne_1078 h) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy1065))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy1067 h))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_1073_ne_1079
                        (nb078_alphaDummy_1076_ne_1080 h) <| TAlphaVar.there
                        nb078_alphaDummy_1073_ne_1077 (nb078_alphaDummy_1076_ne_1078 h) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1065))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1067 h))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1065))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1067 h))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_1072_ne_1083 (nb078_alphaDummy_1075_ne_1084 h) <|
                  TAlphaVar.there nb078_alphaDummy_1072_ne_1081 (nb078_alphaDummy_1075_ne_1082 h) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1065))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1067 h))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1073_ne_1085 (nb078_alphaDummy_1076_ne_1086 h) <|
              TAlphaVar.there nb078_alphaDummy_1073_ne_1081 (nb078_alphaDummy_1076_ne_1082 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1065_ne_1069 (nb078_alphaDummy_1067_ne_1070 h) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1065_ne_1069 (nb078_alphaDummy_1067_ne_1070 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1065_ne_1069 (nb078_alphaDummy_1067_ne_1070 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part174`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0156`. -/
@[expose]
noncomputable def nb078SplitAlpha0156 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1099), (nb078AlphaDummy1100 h)),
        ((nb078AlphaDummy1097), (nb078AlphaDummy1098 h)),
        ((nb078AlphaDummy1051), (nb078AlphaDummy1054 h)),
        ((nb078AlphaDummy1050), (nb078AlphaDummy1053 h)),
        ((nb078AlphaDummy1049), (nb078AlphaDummy1052 h)),
        ((nb078AlphaDummy1055), (nb078AlphaDummy1056 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1099))
          (Class.cab (nb078AlphaDummy1093)
            (synWrex (nb078AlphaDummy1094) (Class.cv (nb078AlphaDummy1049))
              (Wff.classEq (Class.cv (nb078AlphaDummy1093))
                (synCphi (Class.cv (nb078AlphaDummy1094))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1099)) (Class.cab (nb078AlphaDummy1093)
              (synWrex (nb078AlphaDummy1094) (Class.cv (nb078AlphaDummy1049))
                (Wff.classEq (Class.cv (nb078AlphaDummy1093))
                  (synCphi (Class.cv (nb078AlphaDummy1094)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1100 h))
          (Class.cab (nb078AlphaDummy1095 h)
            (synWrex (nb078AlphaDummy1096 h) (Class.cv (nb078AlphaDummy1052 h))
              (Wff.classEq (Class.cv (nb078AlphaDummy1095 h))
                (synCphi (Class.cv (nb078AlphaDummy1096 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1100 h))
            (Class.cab (nb078AlphaDummy1095 h)
              (synWrex (nb078AlphaDummy1096 h) (Class.cv (nb078AlphaDummy1052 h))
                (Wff.classEq (Class.cv (nb078AlphaDummy1095 h))
                  (synCphi (Class.cv (nb078AlphaDummy1096 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1049_ne_1094 (nb078_alphaDummy_1052_ne_1096 h) <|
      TAlphaVar.there nb078_alphaDummy_1049_ne_1093 (nb078_alphaDummy_1052_ne_1095 h) <|
      TAlphaVar.there nb078_alphaDummy_1049_ne_1099 (nb078_alphaDummy_1052_ne_1100 h) <|
      TAlphaVar.there nb078_alphaDummy_1049_ne_1097 (nb078_alphaDummy_1052_ne_1098 h) <|
      TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb078AlphaDummy002)))).fv ∪ ((synCcnv (synCcnv
            (Class.cv (nb078AlphaDummy002))))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv h))).fv ∪ ((synCcnv (synCcnv (Class.cv h)))).fv)
            (by decide)) <| TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb078AlphaDummy002)))).fv ∪ ((synCcnv (synCcnv
            (Class.cv (nb078AlphaDummy002))))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv h))).fv ∪ ((synCcnv (synCcnv (Class.cv h)))).fv)
            (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy1049))).fv ∪ ((Class.cv
            (nb078AlphaDummy1051))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy1052 h))).fv ∪ ((Class.cv
            (nb078AlphaDummy1054 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1094_ne_1101 (nb078_alphaDummy_1096_ne_1103 h) <|
      TAlphaVar.there nb078_alphaDummy_1094_ne_1102 (nb078_alphaDummy_1096_ne_1104 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy1094))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy1096 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1101_ne_1108 (nb078_alphaDummy_1103_ne_1111 h) <|
              TAlphaVar.there nb078_alphaDummy_1101_ne_1107 (nb078_alphaDummy_1103_ne_1110 h) <|
              TAlphaVar.there nb078_alphaDummy_1101_ne_1105 (nb078_alphaDummy_1103_ne_1106 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_1108_ne_1115
                        (nb078_alphaDummy_1111_ne_1116 h) <| TAlphaVar.there
                        nb078_alphaDummy_1108_ne_1113 (nb078_alphaDummy_1111_ne_1114 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy1101))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy1103 h))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_1109_ne_1115 (nb078_alphaDummy_1112_ne_1116 h) <|
                  TAlphaVar.there nb078_alphaDummy_1109_ne_1113 (nb078_alphaDummy_1112_ne_1114 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1101))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1103 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1101))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1103 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1108_ne_1119 (nb078_alphaDummy_1111_ne_1120 h) <|
              TAlphaVar.there nb078_alphaDummy_1108_ne_1117 (nb078_alphaDummy_1111_ne_1118 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1101))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1103 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1109_ne_1121 (nb078_alphaDummy_1112_ne_1122 h) <|
          TAlphaVar.there nb078_alphaDummy_1109_ne_1117 (nb078_alphaDummy_1112_ne_1118 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1101_ne_1105 (nb078_alphaDummy_1103_ne_1106 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1101_ne_1105 (nb078_alphaDummy_1103_ne_1106 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1101_ne_1105 (nb078_alphaDummy_1103_ne_1106 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
