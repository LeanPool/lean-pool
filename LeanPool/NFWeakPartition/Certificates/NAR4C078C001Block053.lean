/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block052

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part157`. -/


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

theorem nb078_alphaDummy_1094_ne_1127 : nb078AlphaDummy1094 ≠ nb078AlphaDummy1127 := by
  unfold nb078AlphaDummy1127
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1174 0)

theorem nb078_alphaDummy_1096_ne_1128 (h : Var) :
    (nb078AlphaDummy1096 h) ≠ (nb078AlphaDummy1128 h) := by
  unfold nb078AlphaDummy1128
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1175 h) 0)

theorem nb078_alphaDummy_1094_ne_1125 : nb078AlphaDummy1094 ≠ nb078AlphaDummy1125 := by
  unfold nb078AlphaDummy1125
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1172 0)

theorem nb078_alphaDummy_1096_ne_1126 (h : Var) :
    (nb078AlphaDummy1096 h) ≠ (nb078AlphaDummy1126 h) := by
  unfold nb078AlphaDummy1126
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1173 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0137`. -/
@[expose]
noncomputable def nb078SplitAlpha0137 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1127), (nb078AlphaDummy1128 h)),
        ((nb078AlphaDummy1125), (nb078AlphaDummy1126 h)),
        ((nb078AlphaDummy1094), (nb078AlphaDummy1096 h)),
        ((nb078AlphaDummy1093), (nb078AlphaDummy1095 h)),
        ((nb078AlphaDummy1123), (nb078AlphaDummy1124 h)),
        ((nb078AlphaDummy1097), (nb078AlphaDummy1098 h)),
        ((nb078AlphaDummy1051), (nb078AlphaDummy1054 h)),
        ((nb078AlphaDummy1050), (nb078AlphaDummy1053 h)),
        ((nb078AlphaDummy1049), (nb078AlphaDummy1052 h)),
        ((nb078AlphaDummy1055), (nb078AlphaDummy1056 h)),
        ((nb078AlphaDummy1047), (nb078AlphaDummy1048 h)),
        ((nb078AlphaDummy1045), (nb078AlphaDummy1046 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1127))
          (synCphi (Class.cv (nb078AlphaDummy1094)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1127))
            (synCphi (Class.cv (nb078AlphaDummy1094))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1128 h))
          (synCphi (Class.cv (nb078AlphaDummy1096 h)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1128 h))
            (synCphi (Class.cv (nb078AlphaDummy1096 h)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1094_ne_1101 (nb078_alphaDummy_1096_ne_1103 h) <|
      TAlphaVar.there nb078_alphaDummy_1094_ne_1102 (nb078_alphaDummy_1096_ne_1104 h) <|
      TAlphaVar.there nb078_alphaDummy_1094_ne_1127 (nb078_alphaDummy_1096_ne_1128 h) <|
      TAlphaVar.there nb078_alphaDummy_1094_ne_1125 (nb078_alphaDummy_1096_ne_1126 h) <|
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

/-! Certificates from `NAR4C078C001Part158`. -/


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

theorem nb078_alphaDummy_1129_ne_1136 : nb078AlphaDummy1129 ≠ nb078AlphaDummy1136 := by
  unfold nb078AlphaDummy1136
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1180 1)

theorem nb078_alphaDummy_1131_ne_1138 (h : Var) :
    (nb078AlphaDummy1131 h) ≠ (nb078AlphaDummy1138 h) := by
  unfold nb078AlphaDummy1138
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1182 h) 1)

theorem nb078_alphaDummy_1129_ne_1135 : nb078AlphaDummy1129 ≠ nb078AlphaDummy1135 := by
  unfold nb078AlphaDummy1135
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1180 0)

theorem nb078_alphaDummy_1131_ne_1137 (h : Var) :
    (nb078AlphaDummy1131 h) ≠ (nb078AlphaDummy1137 h) := by
  unfold nb078AlphaDummy1137
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1182 h) 0)

theorem nb078_alphaDummy_1129_ne_1141 : nb078AlphaDummy1129 ≠ nb078AlphaDummy1141 := by
  unfold nb078AlphaDummy1141
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1184 0)

theorem nb078_alphaDummy_1131_ne_1142 (h : Var) :
    (nb078AlphaDummy1131 h) ≠ (nb078AlphaDummy1142 h) := by
  unfold nb078AlphaDummy1142
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1185 h) 0)

theorem nb078_alphaDummy_1129_ne_1139 : nb078AlphaDummy1129 ≠ nb078AlphaDummy1139 := by
  unfold nb078AlphaDummy1139
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1181 0)

theorem nb078_alphaDummy_1131_ne_1140 (h : Var) :
    (nb078AlphaDummy1131 h) ≠ (nb078AlphaDummy1140 h) := by
  unfold nb078AlphaDummy1140
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1183 h) 0)

theorem nb078_alphaDummy_1136_ne_1143 : nb078AlphaDummy1136 ≠ nb078AlphaDummy1143 := by
  unfold nb078AlphaDummy1143
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1186 0)

theorem nb078_alphaDummy_1138_ne_1145 (h : Var) :
    (nb078AlphaDummy1138 h) ≠ (nb078AlphaDummy1145 h) := by
  unfold nb078AlphaDummy1145
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1187 h) 0)

theorem nb078_alphaDummy_1136_ne_1144 : nb078AlphaDummy1136 ≠ nb078AlphaDummy1144 := by
  unfold nb078AlphaDummy1144
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1186 1)

theorem nb078_alphaDummy_1138_ne_1146 (h : Var) :
    (nb078AlphaDummy1138 h) ≠ (nb078AlphaDummy1146 h) := by
  unfold nb078AlphaDummy1146
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1187 h) 1)

theorem nb078_alphaDummy_1143_ne_1150 : nb078AlphaDummy1143 ≠ nb078AlphaDummy1150 := by
  unfold nb078AlphaDummy1150
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1190 1)

theorem nb078_alphaDummy_1145_ne_1153 (h : Var) :
    (nb078AlphaDummy1145 h) ≠ (nb078AlphaDummy1153 h) := by
  unfold nb078AlphaDummy1153
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1191 h) 1)

theorem nb078_alphaDummy_1143_ne_1149 : nb078AlphaDummy1143 ≠ nb078AlphaDummy1149 := by
  unfold nb078AlphaDummy1149
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1190 0)

theorem nb078_alphaDummy_1145_ne_1152 (h : Var) :
    (nb078AlphaDummy1145 h) ≠ (nb078AlphaDummy1152 h) := by
  unfold nb078AlphaDummy1152
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1191 h) 0)

theorem nb078_alphaDummy_1143_ne_1147 : nb078AlphaDummy1143 ≠ nb078AlphaDummy1147 := by
  unfold nb078AlphaDummy1147
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1188 0)

theorem nb078_alphaDummy_1145_ne_1148 (h : Var) :
    (nb078AlphaDummy1145 h) ≠ (nb078AlphaDummy1148 h) := by
  unfold nb078AlphaDummy1148
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1189 h) 0)

theorem nb078_alphaDummy_1150_ne_1157 : nb078AlphaDummy1150 ≠ nb078AlphaDummy1157 := by
  unfold nb078AlphaDummy1157
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1194 0)

theorem nb078_alphaDummy_1153_ne_1158 (h : Var) :
    (nb078AlphaDummy1153 h) ≠ (nb078AlphaDummy1158 h) := by
  unfold nb078AlphaDummy1158
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1195 h) 0)

theorem nb078_alphaDummy_1150_ne_1155 : nb078AlphaDummy1150 ≠ nb078AlphaDummy1155 := by
  unfold nb078AlphaDummy1155
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1192 0)

theorem nb078_alphaDummy_1153_ne_1156 (h : Var) :
    (nb078AlphaDummy1153 h) ≠ (nb078AlphaDummy1156 h) := by
  unfold nb078AlphaDummy1156
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1193 h) 0)

theorem nb078_alphaDummy_1151_ne_1157 : nb078AlphaDummy1151 ≠ nb078AlphaDummy1157 := by
  unfold nb078AlphaDummy1157
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1198 0)

theorem nb078_alphaDummy_1154_ne_1158 (h : Var) :
    (nb078AlphaDummy1154 h) ≠ (nb078AlphaDummy1158 h) := by
  unfold nb078AlphaDummy1158
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1199 h) 0)

theorem nb078_alphaDummy_1151_ne_1155 : nb078AlphaDummy1151 ≠ nb078AlphaDummy1155 := by
  unfold nb078AlphaDummy1155
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1196 0)

theorem nb078_alphaDummy_1154_ne_1156 (h : Var) :
    (nb078AlphaDummy1154 h) ≠ (nb078AlphaDummy1156 h) := by
  unfold nb078AlphaDummy1156
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1197 h) 0)

theorem nb078_alphaDummy_1150_ne_1161 : nb078AlphaDummy1150 ≠ nb078AlphaDummy1161 := by
  unfold nb078AlphaDummy1161
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1202 0)

theorem nb078_alphaDummy_1153_ne_1162 (h : Var) :
    (nb078AlphaDummy1153 h) ≠ (nb078AlphaDummy1162 h) := by
  unfold nb078AlphaDummy1162
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1203 h) 0)

theorem nb078_alphaDummy_1150_ne_1159 : nb078AlphaDummy1150 ≠ nb078AlphaDummy1159 := by
  unfold nb078AlphaDummy1159
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1200 0)

theorem nb078_alphaDummy_1153_ne_1160 (h : Var) :
    (nb078AlphaDummy1153 h) ≠ (nb078AlphaDummy1160 h) := by
  unfold nb078AlphaDummy1160
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1201 h) 0)

theorem nb078_alphaDummy_1151_ne_1163 : nb078AlphaDummy1151 ≠ nb078AlphaDummy1163 := by
  unfold nb078AlphaDummy1163
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1206 0)

theorem nb078_alphaDummy_1154_ne_1164 (h : Var) :
    (nb078AlphaDummy1154 h) ≠ (nb078AlphaDummy1164 h) := by
  unfold nb078AlphaDummy1164
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1207 h) 0)

theorem nb078_alphaDummy_1151_ne_1159 : nb078AlphaDummy1151 ≠ nb078AlphaDummy1159 := by
  unfold nb078AlphaDummy1159
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1204 0)

theorem nb078_alphaDummy_1154_ne_1160 (h : Var) :
    (nb078AlphaDummy1154 h) ≠ (nb078AlphaDummy1160 h) := by
  unfold nb078AlphaDummy1160
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1205 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0138`. -/
@[expose]
noncomputable def nb078SplitAlpha0138 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1141), (nb078AlphaDummy1142 h)),
        ((nb078AlphaDummy1139), (nb078AlphaDummy1140 h)),
        ((nb078AlphaDummy1130), (nb078AlphaDummy1132 h)),
        ((nb078AlphaDummy1129), (nb078AlphaDummy1131 h)),
        ((nb078AlphaDummy1133), (nb078AlphaDummy1134 h)),
        ((nb078AlphaDummy1051), (nb078AlphaDummy1054 h)),
        ((nb078AlphaDummy1050), (nb078AlphaDummy1053 h)),
        ((nb078AlphaDummy1049), (nb078AlphaDummy1052 h)),
        ((nb078AlphaDummy1055), (nb078AlphaDummy1056 h)),
        ((nb078AlphaDummy1047), (nb078AlphaDummy1048 h)),
        ((nb078AlphaDummy1045), (nb078AlphaDummy1046 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1141))
          (Class.cab (nb078AlphaDummy1135)
            (synWrex (nb078AlphaDummy1136) (Class.cv (nb078AlphaDummy1129))
              (Wff.classEq (Class.cv (nb078AlphaDummy1135))
                (synCphi (Class.cv (nb078AlphaDummy1136))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1141)) (Class.cab (nb078AlphaDummy1135)
              (synWrex (nb078AlphaDummy1136) (Class.cv (nb078AlphaDummy1129))
                (Wff.classEq (Class.cv (nb078AlphaDummy1135))
                  (synCphi (Class.cv (nb078AlphaDummy1136)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1142 h))
          (Class.cab (nb078AlphaDummy1137 h)
            (synWrex (nb078AlphaDummy1138 h) (Class.cv (nb078AlphaDummy1131 h))
              (Wff.classEq (Class.cv (nb078AlphaDummy1137 h))
                (synCphi (Class.cv (nb078AlphaDummy1138 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1142 h))
            (Class.cab (nb078AlphaDummy1137 h)
              (synWrex (nb078AlphaDummy1138 h) (Class.cv (nb078AlphaDummy1131 h))
                (Wff.classEq (Class.cv (nb078AlphaDummy1137 h))
                  (synCphi (Class.cv (nb078AlphaDummy1138 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1129_ne_1136 (nb078_alphaDummy_1131_ne_1138 h) <|
      TAlphaVar.there nb078_alphaDummy_1129_ne_1135 (nb078_alphaDummy_1131_ne_1137 h) <|
      TAlphaVar.there nb078_alphaDummy_1129_ne_1141 (nb078_alphaDummy_1131_ne_1142 h) <|
      TAlphaVar.there nb078_alphaDummy_1129_ne_1139 (nb078_alphaDummy_1131_ne_1140 h) <|
      TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb078AlphaDummy002)))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy1129))).fv ∪ ((Class.cv
            (nb078AlphaDummy1130))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy1131 h))).fv ∪ ((Class.cv
            (nb078AlphaDummy1132 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1136_ne_1143 (nb078_alphaDummy_1138_ne_1145 h) <|
      TAlphaVar.there nb078_alphaDummy_1136_ne_1144 (nb078_alphaDummy_1138_ne_1146 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy1136))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy1138 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1143_ne_1150 (nb078_alphaDummy_1145_ne_1153 h) <|
              TAlphaVar.there nb078_alphaDummy_1143_ne_1149 (nb078_alphaDummy_1145_ne_1152 h) <|
              TAlphaVar.there nb078_alphaDummy_1143_ne_1147 (nb078_alphaDummy_1145_ne_1148 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_1150_ne_1157
                        (nb078_alphaDummy_1153_ne_1158 h) <| TAlphaVar.there
                        nb078_alphaDummy_1150_ne_1155 (nb078_alphaDummy_1153_ne_1156 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy1143))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy1145 h))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_1151_ne_1157 (nb078_alphaDummy_1154_ne_1158 h) <|
                  TAlphaVar.there nb078_alphaDummy_1151_ne_1155 (nb078_alphaDummy_1154_ne_1156 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1143))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1145 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1143))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1145 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1150_ne_1161 (nb078_alphaDummy_1153_ne_1162 h) <|
              TAlphaVar.there nb078_alphaDummy_1150_ne_1159 (nb078_alphaDummy_1153_ne_1160 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1143))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1145 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1151_ne_1163 (nb078_alphaDummy_1154_ne_1164 h) <|
          TAlphaVar.there nb078_alphaDummy_1151_ne_1159 (nb078_alphaDummy_1154_ne_1160 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1143_ne_1147 (nb078_alphaDummy_1145_ne_1148 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1143_ne_1147 (nb078_alphaDummy_1145_ne_1148 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1143_ne_1147 (nb078_alphaDummy_1145_ne_1148 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part159`. -/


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

theorem nb078_alphaDummy_1136_ne_1169 : nb078AlphaDummy1136 ≠ nb078AlphaDummy1169 := by
  unfold nb078AlphaDummy1169
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1216 0)

theorem nb078_alphaDummy_1138_ne_1170 (h : Var) :
    (nb078AlphaDummy1138 h) ≠ (nb078AlphaDummy1170 h) := by
  unfold nb078AlphaDummy1170
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1217 h) 0)

theorem nb078_alphaDummy_1136_ne_1167 : nb078AlphaDummy1136 ≠ nb078AlphaDummy1167 := by
  unfold nb078AlphaDummy1167
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1214 0)

theorem nb078_alphaDummy_1138_ne_1168 (h : Var) :
    (nb078AlphaDummy1138 h) ≠ (nb078AlphaDummy1168 h) := by
  unfold nb078AlphaDummy1168
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1215 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0139`. -/
@[expose]
noncomputable def nb078SplitAlpha0139 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1169), (nb078AlphaDummy1170 h)),
        ((nb078AlphaDummy1167), (nb078AlphaDummy1168 h)),
        ((nb078AlphaDummy1136), (nb078AlphaDummy1138 h)),
        ((nb078AlphaDummy1135), (nb078AlphaDummy1137 h)),
        ((nb078AlphaDummy1165), (nb078AlphaDummy1166 h)),
        ((nb078AlphaDummy1139), (nb078AlphaDummy1140 h)),
        ((nb078AlphaDummy1130), (nb078AlphaDummy1132 h)),
        ((nb078AlphaDummy1129), (nb078AlphaDummy1131 h)),
        ((nb078AlphaDummy1133), (nb078AlphaDummy1134 h)),
        ((nb078AlphaDummy1051), (nb078AlphaDummy1054 h)),
        ((nb078AlphaDummy1050), (nb078AlphaDummy1053 h)),
        ((nb078AlphaDummy1049), (nb078AlphaDummy1052 h)),
        ((nb078AlphaDummy1055), (nb078AlphaDummy1056 h)),
        ((nb078AlphaDummy1047), (nb078AlphaDummy1048 h)),
        ((nb078AlphaDummy1045), (nb078AlphaDummy1046 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1169))
          (synCphi (Class.cv (nb078AlphaDummy1136)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1169))
            (synCphi (Class.cv (nb078AlphaDummy1136))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1170 h))
          (synCphi (Class.cv (nb078AlphaDummy1138 h)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1170 h))
            (synCphi (Class.cv (nb078AlphaDummy1138 h)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1136_ne_1143 (nb078_alphaDummy_1138_ne_1145 h) <|
      TAlphaVar.there nb078_alphaDummy_1136_ne_1144 (nb078_alphaDummy_1138_ne_1146 h) <|
      TAlphaVar.there nb078_alphaDummy_1136_ne_1169 (nb078_alphaDummy_1138_ne_1170 h) <|
      TAlphaVar.there nb078_alphaDummy_1136_ne_1167 (nb078_alphaDummy_1138_ne_1168 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy1136))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy1138 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1143_ne_1150 (nb078_alphaDummy_1145_ne_1153 h) <|
              TAlphaVar.there nb078_alphaDummy_1143_ne_1149 (nb078_alphaDummy_1145_ne_1152 h) <|
              TAlphaVar.there nb078_alphaDummy_1143_ne_1147 (nb078_alphaDummy_1145_ne_1148 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_1150_ne_1157
                        (nb078_alphaDummy_1153_ne_1158 h) <| TAlphaVar.there
                        nb078_alphaDummy_1150_ne_1155 (nb078_alphaDummy_1153_ne_1156 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy1143))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy1145 h))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_1151_ne_1157 (nb078_alphaDummy_1154_ne_1158 h) <|
                  TAlphaVar.there nb078_alphaDummy_1151_ne_1155 (nb078_alphaDummy_1154_ne_1156 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1143))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1145 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1143))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1145 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1150_ne_1161 (nb078_alphaDummy_1153_ne_1162 h) <|
              TAlphaVar.there nb078_alphaDummy_1150_ne_1159 (nb078_alphaDummy_1153_ne_1160 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1143))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1145 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1151_ne_1163 (nb078_alphaDummy_1154_ne_1164 h) <|
          TAlphaVar.there nb078_alphaDummy_1151_ne_1159 (nb078_alphaDummy_1154_ne_1160 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1143_ne_1147 (nb078_alphaDummy_1145_ne_1148 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1143_ne_1147 (nb078_alphaDummy_1145_ne_1148 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1143_ne_1147 (nb078_alphaDummy_1145_ne_1148 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
