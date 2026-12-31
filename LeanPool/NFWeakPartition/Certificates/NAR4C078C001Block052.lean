/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.AlphaSupport.NAR4C078C001Part154Stage1

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part154`. -/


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

theorem nb078_alphaDummy_1049_ne_1058 : nb078AlphaDummy1049 ≠ nb078AlphaDummy1058 := by
  unfold nb078AlphaDummy1058
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1100 1)

theorem nb078_alphaDummy_1052_ne_1060 (h : Var) :
    (nb078AlphaDummy1052 h) ≠ (nb078AlphaDummy1060 h) := by
  unfold nb078AlphaDummy1060
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1102 h) 1)

theorem nb078_alphaDummy_1049_ne_1057 : nb078AlphaDummy1049 ≠ nb078AlphaDummy1057 := by
  unfold nb078AlphaDummy1057
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1100 0)

theorem nb078_alphaDummy_1052_ne_1059 (h : Var) :
    (nb078AlphaDummy1052 h) ≠ (nb078AlphaDummy1059 h) := by
  unfold nb078AlphaDummy1059
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1102 h) 0)

theorem nb078_alphaDummy_1049_ne_1063 : nb078AlphaDummy1049 ≠ nb078AlphaDummy1063 := by
  unfold nb078AlphaDummy1063
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1104 0)

theorem nb078_alphaDummy_1052_ne_1064 (h : Var) :
    (nb078AlphaDummy1052 h) ≠ (nb078AlphaDummy1064 h) := by
  unfold nb078AlphaDummy1064
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1105 h) 0)

theorem nb078_alphaDummy_1049_ne_1061 : nb078AlphaDummy1049 ≠ nb078AlphaDummy1061 := by
  unfold nb078AlphaDummy1061
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1101 0)

theorem nb078_alphaDummy_1052_ne_1062 (h : Var) :
    (nb078AlphaDummy1052 h) ≠ (nb078AlphaDummy1062 h) := by
  unfold nb078AlphaDummy1062
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1103 h) 0)

theorem nb078_alphaDummy_1058_ne_1065 : nb078AlphaDummy1058 ≠ nb078AlphaDummy1065 := by
  unfold nb078AlphaDummy1065
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1106 0)

theorem nb078_alphaDummy_1060_ne_1067 (h : Var) :
    (nb078AlphaDummy1060 h) ≠ (nb078AlphaDummy1067 h) := by
  unfold nb078AlphaDummy1067
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1107 h) 0)

theorem nb078_alphaDummy_1058_ne_1066 : nb078AlphaDummy1058 ≠ nb078AlphaDummy1066 := by
  unfold nb078AlphaDummy1066
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1106 1)

theorem nb078_alphaDummy_1060_ne_1068 (h : Var) :
    (nb078AlphaDummy1060 h) ≠ (nb078AlphaDummy1068 h) := by
  unfold nb078AlphaDummy1068
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1107 h) 1)

theorem nb078_alphaDummy_1065_ne_1072 : nb078AlphaDummy1065 ≠ nb078AlphaDummy1072 := by
  unfold nb078AlphaDummy1072
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1110 1)

theorem nb078_alphaDummy_1067_ne_1075 (h : Var) :
    (nb078AlphaDummy1067 h) ≠ (nb078AlphaDummy1075 h) := by
  unfold nb078AlphaDummy1075
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1111 h) 1)

theorem nb078_alphaDummy_1065_ne_1071 : nb078AlphaDummy1065 ≠ nb078AlphaDummy1071 := by
  unfold nb078AlphaDummy1071
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1110 0)

theorem nb078_alphaDummy_1067_ne_1074 (h : Var) :
    (nb078AlphaDummy1067 h) ≠ (nb078AlphaDummy1074 h) := by
  unfold nb078AlphaDummy1074
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1111 h) 0)

theorem nb078_alphaDummy_1065_ne_1069 : nb078AlphaDummy1065 ≠ nb078AlphaDummy1069 := by
  unfold nb078AlphaDummy1069
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1108 0)

theorem nb078_alphaDummy_1067_ne_1070 (h : Var) :
    (nb078AlphaDummy1067 h) ≠ (nb078AlphaDummy1070 h) := by
  unfold nb078AlphaDummy1070
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1109 h) 0)

theorem nb078_alphaDummy_1072_ne_1079 : nb078AlphaDummy1072 ≠ nb078AlphaDummy1079 := by
  unfold nb078AlphaDummy1079
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1114 0)

theorem nb078_alphaDummy_1075_ne_1080 (h : Var) :
    (nb078AlphaDummy1075 h) ≠ (nb078AlphaDummy1080 h) := by
  unfold nb078AlphaDummy1080
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1115 h) 0)

theorem nb078_alphaDummy_1072_ne_1077 : nb078AlphaDummy1072 ≠ nb078AlphaDummy1077 := by
  unfold nb078AlphaDummy1077
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1112 0)

theorem nb078_alphaDummy_1075_ne_1078 (h : Var) :
    (nb078AlphaDummy1075 h) ≠ (nb078AlphaDummy1078 h) := by
  unfold nb078AlphaDummy1078
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1113 h) 0)

theorem nb078_alphaDummy_1073_ne_1079 : nb078AlphaDummy1073 ≠ nb078AlphaDummy1079 := by
  unfold nb078AlphaDummy1079
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1118 0)

theorem nb078_alphaDummy_1076_ne_1080 (h : Var) :
    (nb078AlphaDummy1076 h) ≠ (nb078AlphaDummy1080 h) := by
  unfold nb078AlphaDummy1080
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1119 h) 0)

theorem nb078_alphaDummy_1073_ne_1077 : nb078AlphaDummy1073 ≠ nb078AlphaDummy1077 := by
  unfold nb078AlphaDummy1077
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1116 0)

theorem nb078_alphaDummy_1076_ne_1078 (h : Var) :
    (nb078AlphaDummy1076 h) ≠ (nb078AlphaDummy1078 h) := by
  unfold nb078AlphaDummy1078
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1117 h) 0)

theorem nb078_alphaDummy_1072_ne_1083 : nb078AlphaDummy1072 ≠ nb078AlphaDummy1083 := by
  unfold nb078AlphaDummy1083
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1122 0)

theorem nb078_alphaDummy_1075_ne_1084 (h : Var) :
    (nb078AlphaDummy1075 h) ≠ (nb078AlphaDummy1084 h) := by
  unfold nb078AlphaDummy1084
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1123 h) 0)

theorem nb078_alphaDummy_1072_ne_1081 : nb078AlphaDummy1072 ≠ nb078AlphaDummy1081 := by
  unfold nb078AlphaDummy1081
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1120 0)

theorem nb078_alphaDummy_1075_ne_1082 (h : Var) :
    (nb078AlphaDummy1075 h) ≠ (nb078AlphaDummy1082 h) := by
  unfold nb078AlphaDummy1082
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1121 h) 0)

theorem nb078_alphaDummy_1073_ne_1085 : nb078AlphaDummy1073 ≠ nb078AlphaDummy1085 := by
  unfold nb078AlphaDummy1085
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1126 0)

theorem nb078_alphaDummy_1076_ne_1086 (h : Var) :
    (nb078AlphaDummy1076 h) ≠ (nb078AlphaDummy1086 h) := by
  unfold nb078AlphaDummy1086
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1127 h) 0)

theorem nb078_alphaDummy_1073_ne_1081 : nb078AlphaDummy1073 ≠ nb078AlphaDummy1081 := by
  unfold nb078AlphaDummy1081
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1124 0)

theorem nb078_alphaDummy_1076_ne_1082 (h : Var) :
    (nb078AlphaDummy1076 h) ≠ (nb078AlphaDummy1082 h) := by
  unfold nb078AlphaDummy1082
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1125 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0134`. -/
@[expose]
noncomputable def nb078SplitAlpha0134 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1063), (nb078AlphaDummy1064 h)),
        ((nb078AlphaDummy1061), (nb078AlphaDummy1062 h)),
        ((nb078AlphaDummy1050), (nb078AlphaDummy1053 h)),
        ((nb078AlphaDummy1049), (nb078AlphaDummy1052 h)),
        ((nb078AlphaDummy1055), (nb078AlphaDummy1056 h)),
        ((nb078AlphaDummy1047), (nb078AlphaDummy1048 h)),
        ((nb078AlphaDummy1045), (nb078AlphaDummy1046 h)),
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

/-! Certificates from `NAR4C078C001Part155`. -/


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

theorem nb078_alphaDummy_1058_ne_1091 : nb078AlphaDummy1058 ≠ nb078AlphaDummy1091 := by
  unfold nb078AlphaDummy1091
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1136 0)

theorem nb078_alphaDummy_1060_ne_1092 (h : Var) :
    (nb078AlphaDummy1060 h) ≠ (nb078AlphaDummy1092 h) := by
  unfold nb078AlphaDummy1092
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1137 h) 0)

theorem nb078_alphaDummy_1058_ne_1089 : nb078AlphaDummy1058 ≠ nb078AlphaDummy1089 := by
  unfold nb078AlphaDummy1089
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1134 0)

theorem nb078_alphaDummy_1060_ne_1090 (h : Var) :
    (nb078AlphaDummy1060 h) ≠ (nb078AlphaDummy1090 h) := by
  unfold nb078AlphaDummy1090
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1135 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0135`. -/
@[expose]
noncomputable def nb078SplitAlpha0135 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1089), (nb078AlphaDummy1090 h)),
        ((nb078AlphaDummy1058), (nb078AlphaDummy1060 h)),
        ((nb078AlphaDummy1057), (nb078AlphaDummy1059 h)),
        ((nb078AlphaDummy1087), (nb078AlphaDummy1088 h)),
        ((nb078AlphaDummy1061), (nb078AlphaDummy1062 h)),
        ((nb078AlphaDummy1050), (nb078AlphaDummy1053 h)),
        ((nb078AlphaDummy1049), (nb078AlphaDummy1052 h)),
        ((nb078AlphaDummy1055), (nb078AlphaDummy1056 h)),
        ((nb078AlphaDummy1047), (nb078AlphaDummy1048 h)),
        ((nb078AlphaDummy1045), (nb078AlphaDummy1046 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1089))
          (synCcompl (synCphi (Class.cv (nb078AlphaDummy1058))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1089)) (synCcompl (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1090 h))
          (synCcompl (synCphi (Class.cv (nb078AlphaDummy1060 h))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1090 h))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.imp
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
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part156`. -/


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

theorem nb078_alphaDummy_1049_ne_1094 : nb078AlphaDummy1049 ≠ nb078AlphaDummy1094 := by
  unfold nb078AlphaDummy1094
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1138 1)

theorem nb078_alphaDummy_1052_ne_1096 (h : Var) :
    (nb078AlphaDummy1052 h) ≠ (nb078AlphaDummy1096 h) := by
  unfold nb078AlphaDummy1096
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1140 h) 1)

theorem nb078_alphaDummy_1049_ne_1093 : nb078AlphaDummy1049 ≠ nb078AlphaDummy1093 := by
  unfold nb078AlphaDummy1093
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1138 0)

theorem nb078_alphaDummy_1052_ne_1095 (h : Var) :
    (nb078AlphaDummy1052 h) ≠ (nb078AlphaDummy1095 h) := by
  unfold nb078AlphaDummy1095
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1140 h) 0)

theorem nb078_alphaDummy_1049_ne_1099 : nb078AlphaDummy1049 ≠ nb078AlphaDummy1099 := by
  unfold nb078AlphaDummy1099
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1142 0)

theorem nb078_alphaDummy_1052_ne_1100 (h : Var) :
    (nb078AlphaDummy1052 h) ≠ (nb078AlphaDummy1100 h) := by
  unfold nb078AlphaDummy1100
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1143 h) 0)

theorem nb078_alphaDummy_1049_ne_1097 : nb078AlphaDummy1049 ≠ nb078AlphaDummy1097 := by
  unfold nb078AlphaDummy1097
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1139 0)

theorem nb078_alphaDummy_1052_ne_1098 (h : Var) :
    (nb078AlphaDummy1052 h) ≠ (nb078AlphaDummy1098 h) := by
  unfold nb078AlphaDummy1098
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1141 h) 0)

theorem nb078_alphaDummy_1094_ne_1101 : nb078AlphaDummy1094 ≠ nb078AlphaDummy1101 := by
  unfold nb078AlphaDummy1101
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1144 0)

theorem nb078_alphaDummy_1096_ne_1103 (h : Var) :
    (nb078AlphaDummy1096 h) ≠ (nb078AlphaDummy1103 h) := by
  unfold nb078AlphaDummy1103
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1145 h) 0)

theorem nb078_alphaDummy_1094_ne_1102 : nb078AlphaDummy1094 ≠ nb078AlphaDummy1102 := by
  unfold nb078AlphaDummy1102
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1144 1)

theorem nb078_alphaDummy_1096_ne_1104 (h : Var) :
    (nb078AlphaDummy1096 h) ≠ (nb078AlphaDummy1104 h) := by
  unfold nb078AlphaDummy1104
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1145 h) 1)

theorem nb078_alphaDummy_1101_ne_1108 : nb078AlphaDummy1101 ≠ nb078AlphaDummy1108 := by
  unfold nb078AlphaDummy1108
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1148 1)

theorem nb078_alphaDummy_1103_ne_1111 (h : Var) :
    (nb078AlphaDummy1103 h) ≠ (nb078AlphaDummy1111 h) := by
  unfold nb078AlphaDummy1111
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1149 h) 1)

theorem nb078_alphaDummy_1101_ne_1107 : nb078AlphaDummy1101 ≠ nb078AlphaDummy1107 := by
  unfold nb078AlphaDummy1107
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1148 0)

theorem nb078_alphaDummy_1103_ne_1110 (h : Var) :
    (nb078AlphaDummy1103 h) ≠ (nb078AlphaDummy1110 h) := by
  unfold nb078AlphaDummy1110
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1149 h) 0)

theorem nb078_alphaDummy_1101_ne_1105 : nb078AlphaDummy1101 ≠ nb078AlphaDummy1105 := by
  unfold nb078AlphaDummy1105
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1146 0)

theorem nb078_alphaDummy_1103_ne_1106 (h : Var) :
    (nb078AlphaDummy1103 h) ≠ (nb078AlphaDummy1106 h) := by
  unfold nb078AlphaDummy1106
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1147 h) 0)

theorem nb078_alphaDummy_1108_ne_1115 : nb078AlphaDummy1108 ≠ nb078AlphaDummy1115 := by
  unfold nb078AlphaDummy1115
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1152 0)

theorem nb078_alphaDummy_1111_ne_1116 (h : Var) :
    (nb078AlphaDummy1111 h) ≠ (nb078AlphaDummy1116 h) := by
  unfold nb078AlphaDummy1116
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1153 h) 0)

theorem nb078_alphaDummy_1108_ne_1113 : nb078AlphaDummy1108 ≠ nb078AlphaDummy1113 := by
  unfold nb078AlphaDummy1113
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1150 0)

theorem nb078_alphaDummy_1111_ne_1114 (h : Var) :
    (nb078AlphaDummy1111 h) ≠ (nb078AlphaDummy1114 h) := by
  unfold nb078AlphaDummy1114
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1151 h) 0)

theorem nb078_alphaDummy_1109_ne_1115 : nb078AlphaDummy1109 ≠ nb078AlphaDummy1115 := by
  unfold nb078AlphaDummy1115
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1156 0)

theorem nb078_alphaDummy_1112_ne_1116 (h : Var) :
    (nb078AlphaDummy1112 h) ≠ (nb078AlphaDummy1116 h) := by
  unfold nb078AlphaDummy1116
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1157 h) 0)

theorem nb078_alphaDummy_1109_ne_1113 : nb078AlphaDummy1109 ≠ nb078AlphaDummy1113 := by
  unfold nb078AlphaDummy1113
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1154 0)

theorem nb078_alphaDummy_1112_ne_1114 (h : Var) :
    (nb078AlphaDummy1112 h) ≠ (nb078AlphaDummy1114 h) := by
  unfold nb078AlphaDummy1114
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1155 h) 0)

theorem nb078_alphaDummy_1108_ne_1119 : nb078AlphaDummy1108 ≠ nb078AlphaDummy1119 := by
  unfold nb078AlphaDummy1119
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1160 0)

theorem nb078_alphaDummy_1111_ne_1120 (h : Var) :
    (nb078AlphaDummy1111 h) ≠ (nb078AlphaDummy1120 h) := by
  unfold nb078AlphaDummy1120
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1161 h) 0)

theorem nb078_alphaDummy_1108_ne_1117 : nb078AlphaDummy1108 ≠ nb078AlphaDummy1117 := by
  unfold nb078AlphaDummy1117
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1158 0)

theorem nb078_alphaDummy_1111_ne_1118 (h : Var) :
    (nb078AlphaDummy1111 h) ≠ (nb078AlphaDummy1118 h) := by
  unfold nb078AlphaDummy1118
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1159 h) 0)

theorem nb078_alphaDummy_1109_ne_1121 : nb078AlphaDummy1109 ≠ nb078AlphaDummy1121 := by
  unfold nb078AlphaDummy1121
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1164 0)

theorem nb078_alphaDummy_1112_ne_1122 (h : Var) :
    (nb078AlphaDummy1112 h) ≠ (nb078AlphaDummy1122 h) := by
  unfold nb078AlphaDummy1122
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1165 h) 0)

theorem nb078_alphaDummy_1109_ne_1117 : nb078AlphaDummy1109 ≠ nb078AlphaDummy1117 := by
  unfold nb078AlphaDummy1117
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1162 0)

theorem nb078_alphaDummy_1112_ne_1118 (h : Var) :
    (nb078AlphaDummy1112 h) ≠ (nb078AlphaDummy1118 h) := by
  unfold nb078AlphaDummy1118
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1163 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0136`. -/
@[expose]
noncomputable def nb078SplitAlpha0136 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1099), (nb078AlphaDummy1100 h)),
        ((nb078AlphaDummy1097), (nb078AlphaDummy1098 h)),
        ((nb078AlphaDummy1051), (nb078AlphaDummy1054 h)),
        ((nb078AlphaDummy1050), (nb078AlphaDummy1053 h)),
        ((nb078AlphaDummy1049), (nb078AlphaDummy1052 h)),
        ((nb078AlphaDummy1055), (nb078AlphaDummy1056 h)),
        ((nb078AlphaDummy1047), (nb078AlphaDummy1048 h)),
        ((nb078AlphaDummy1045), (nb078AlphaDummy1046 h)),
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
