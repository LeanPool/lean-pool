/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block053

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part160`. -/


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

theorem nb078_alphaDummy_1130_ne_1172 : nb078AlphaDummy1130 ≠ nb078AlphaDummy1172 := by
  unfold nb078AlphaDummy1172
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1218 1)

theorem nb078_alphaDummy_1132_ne_1174 (h : Var) :
    (nb078AlphaDummy1132 h) ≠ (nb078AlphaDummy1174 h) := by
  unfold nb078AlphaDummy1174
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1220 h) 1)

theorem nb078_alphaDummy_1130_ne_1171 : nb078AlphaDummy1130 ≠ nb078AlphaDummy1171 := by
  unfold nb078AlphaDummy1171
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1218 0)

theorem nb078_alphaDummy_1132_ne_1173 (h : Var) :
    (nb078AlphaDummy1132 h) ≠ (nb078AlphaDummy1173 h) := by
  unfold nb078AlphaDummy1173
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1220 h) 0)

theorem nb078_alphaDummy_1130_ne_1177 : nb078AlphaDummy1130 ≠ nb078AlphaDummy1177 := by
  unfold nb078AlphaDummy1177
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1222 0)

theorem nb078_alphaDummy_1132_ne_1178 (h : Var) :
    (nb078AlphaDummy1132 h) ≠ (nb078AlphaDummy1178 h) := by
  unfold nb078AlphaDummy1178
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1223 h) 0)

theorem nb078_alphaDummy_1130_ne_1175 : nb078AlphaDummy1130 ≠ nb078AlphaDummy1175 := by
  unfold nb078AlphaDummy1175
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1219 0)

theorem nb078_alphaDummy_1132_ne_1176 (h : Var) :
    (nb078AlphaDummy1132 h) ≠ (nb078AlphaDummy1176 h) := by
  unfold nb078AlphaDummy1176
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1221 h) 0)

theorem nb078_alphaDummy_1172_ne_1179 : nb078AlphaDummy1172 ≠ nb078AlphaDummy1179 := by
  unfold nb078AlphaDummy1179
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1224 0)

theorem nb078_alphaDummy_1174_ne_1181 (h : Var) :
    (nb078AlphaDummy1174 h) ≠ (nb078AlphaDummy1181 h) := by
  unfold nb078AlphaDummy1181
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1225 h) 0)

theorem nb078_alphaDummy_1172_ne_1180 : nb078AlphaDummy1172 ≠ nb078AlphaDummy1180 := by
  unfold nb078AlphaDummy1180
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1224 1)

theorem nb078_alphaDummy_1174_ne_1182 (h : Var) :
    (nb078AlphaDummy1174 h) ≠ (nb078AlphaDummy1182 h) := by
  unfold nb078AlphaDummy1182
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1225 h) 1)

theorem nb078_alphaDummy_1179_ne_1186 : nb078AlphaDummy1179 ≠ nb078AlphaDummy1186 := by
  unfold nb078AlphaDummy1186
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1228 1)

theorem nb078_alphaDummy_1181_ne_1189 (h : Var) :
    (nb078AlphaDummy1181 h) ≠ (nb078AlphaDummy1189 h) := by
  unfold nb078AlphaDummy1189
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1229 h) 1)

theorem nb078_alphaDummy_1179_ne_1185 : nb078AlphaDummy1179 ≠ nb078AlphaDummy1185 := by
  unfold nb078AlphaDummy1185
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1228 0)

theorem nb078_alphaDummy_1181_ne_1188 (h : Var) :
    (nb078AlphaDummy1181 h) ≠ (nb078AlphaDummy1188 h) := by
  unfold nb078AlphaDummy1188
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1229 h) 0)

theorem nb078_alphaDummy_1179_ne_1183 : nb078AlphaDummy1179 ≠ nb078AlphaDummy1183 := by
  unfold nb078AlphaDummy1183
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1226 0)

theorem nb078_alphaDummy_1181_ne_1184 (h : Var) :
    (nb078AlphaDummy1181 h) ≠ (nb078AlphaDummy1184 h) := by
  unfold nb078AlphaDummy1184
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1227 h) 0)

theorem nb078_alphaDummy_1186_ne_1193 : nb078AlphaDummy1186 ≠ nb078AlphaDummy1193 := by
  unfold nb078AlphaDummy1193
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1232 0)

theorem nb078_alphaDummy_1189_ne_1194 (h : Var) :
    (nb078AlphaDummy1189 h) ≠ (nb078AlphaDummy1194 h) := by
  unfold nb078AlphaDummy1194
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1233 h) 0)

theorem nb078_alphaDummy_1186_ne_1191 : nb078AlphaDummy1186 ≠ nb078AlphaDummy1191 := by
  unfold nb078AlphaDummy1191
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1230 0)

theorem nb078_alphaDummy_1189_ne_1192 (h : Var) :
    (nb078AlphaDummy1189 h) ≠ (nb078AlphaDummy1192 h) := by
  unfold nb078AlphaDummy1192
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1231 h) 0)

theorem nb078_alphaDummy_1187_ne_1193 : nb078AlphaDummy1187 ≠ nb078AlphaDummy1193 := by
  unfold nb078AlphaDummy1193
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1236 0)

theorem nb078_alphaDummy_1190_ne_1194 (h : Var) :
    (nb078AlphaDummy1190 h) ≠ (nb078AlphaDummy1194 h) := by
  unfold nb078AlphaDummy1194
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1237 h) 0)

theorem nb078_alphaDummy_1187_ne_1191 : nb078AlphaDummy1187 ≠ nb078AlphaDummy1191 := by
  unfold nb078AlphaDummy1191
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1234 0)

theorem nb078_alphaDummy_1190_ne_1192 (h : Var) :
    (nb078AlphaDummy1190 h) ≠ (nb078AlphaDummy1192 h) := by
  unfold nb078AlphaDummy1192
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1235 h) 0)

theorem nb078_alphaDummy_1186_ne_1197 : nb078AlphaDummy1186 ≠ nb078AlphaDummy1197 := by
  unfold nb078AlphaDummy1197
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1240 0)

theorem nb078_alphaDummy_1189_ne_1198 (h : Var) :
    (nb078AlphaDummy1189 h) ≠ (nb078AlphaDummy1198 h) := by
  unfold nb078AlphaDummy1198
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1241 h) 0)

theorem nb078_alphaDummy_1186_ne_1195 : nb078AlphaDummy1186 ≠ nb078AlphaDummy1195 := by
  unfold nb078AlphaDummy1195
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1238 0)

theorem nb078_alphaDummy_1189_ne_1196 (h : Var) :
    (nb078AlphaDummy1189 h) ≠ (nb078AlphaDummy1196 h) := by
  unfold nb078AlphaDummy1196
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1239 h) 0)

theorem nb078_alphaDummy_1187_ne_1199 : nb078AlphaDummy1187 ≠ nb078AlphaDummy1199 := by
  unfold nb078AlphaDummy1199
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1244 0)

theorem nb078_alphaDummy_1190_ne_1200 (h : Var) :
    (nb078AlphaDummy1190 h) ≠ (nb078AlphaDummy1200 h) := by
  unfold nb078AlphaDummy1200
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1245 h) 0)

theorem nb078_alphaDummy_1187_ne_1195 : nb078AlphaDummy1187 ≠ nb078AlphaDummy1195 := by
  unfold nb078AlphaDummy1195
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1242 0)

theorem nb078_alphaDummy_1190_ne_1196 (h : Var) :
    (nb078AlphaDummy1190 h) ≠ (nb078AlphaDummy1196 h) := by
  unfold nb078AlphaDummy1196
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1243 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0140`. -/
@[expose]
noncomputable def nb078SplitAlpha0140 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1177), (nb078AlphaDummy1178 h)),
        ((nb078AlphaDummy1175), (nb078AlphaDummy1176 h)),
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
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1177))
          (Class.cab (nb078AlphaDummy1171)
            (synWrex (nb078AlphaDummy1172) (Class.cv (nb078AlphaDummy1130))
              (Wff.classEq (Class.cv (nb078AlphaDummy1171))
                (synCphi (Class.cv (nb078AlphaDummy1172))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1177)) (Class.cab (nb078AlphaDummy1171)
              (synWrex (nb078AlphaDummy1172) (Class.cv (nb078AlphaDummy1130))
                (Wff.classEq (Class.cv (nb078AlphaDummy1171))
                  (synCphi (Class.cv (nb078AlphaDummy1172)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1178 h))
          (Class.cab (nb078AlphaDummy1173 h)
            (synWrex (nb078AlphaDummy1174 h) (Class.cv (nb078AlphaDummy1132 h))
              (Wff.classEq (Class.cv (nb078AlphaDummy1173 h))
                (synCphi (Class.cv (nb078AlphaDummy1174 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1178 h))
            (Class.cab (nb078AlphaDummy1173 h)
              (synWrex (nb078AlphaDummy1174 h) (Class.cv (nb078AlphaDummy1132 h))
                (Wff.classEq (Class.cv (nb078AlphaDummy1173 h))
                  (synCphi (Class.cv (nb078AlphaDummy1174 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1130_ne_1172 (nb078_alphaDummy_1132_ne_1174 h) <|
      TAlphaVar.there nb078_alphaDummy_1130_ne_1171 (nb078_alphaDummy_1132_ne_1173 h) <|
      TAlphaVar.there nb078_alphaDummy_1130_ne_1177 (nb078_alphaDummy_1132_ne_1178 h) <|
      TAlphaVar.there nb078_alphaDummy_1130_ne_1175 (nb078_alphaDummy_1132_ne_1176 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy1130))).fv ∪ ((Class.cv
            (nb078AlphaDummy1129))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy1132 h))).fv ∪ ((Class.cv
            (nb078AlphaDummy1131 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1172_ne_1179 (nb078_alphaDummy_1174_ne_1181 h) <|
      TAlphaVar.there nb078_alphaDummy_1172_ne_1180 (nb078_alphaDummy_1174_ne_1182 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy1172))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy1174 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1179_ne_1186 (nb078_alphaDummy_1181_ne_1189 h) <|
              TAlphaVar.there nb078_alphaDummy_1179_ne_1185 (nb078_alphaDummy_1181_ne_1188 h) <|
              TAlphaVar.there nb078_alphaDummy_1179_ne_1183 (nb078_alphaDummy_1181_ne_1184 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_1186_ne_1193
                        (nb078_alphaDummy_1189_ne_1194 h) <| TAlphaVar.there
                        nb078_alphaDummy_1186_ne_1191 (nb078_alphaDummy_1189_ne_1192 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy1179))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy1181 h))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_1187_ne_1193 (nb078_alphaDummy_1190_ne_1194 h) <|
                  TAlphaVar.there nb078_alphaDummy_1187_ne_1191 (nb078_alphaDummy_1190_ne_1192 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1179))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1181 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1179))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1181 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1186_ne_1197 (nb078_alphaDummy_1189_ne_1198 h) <|
              TAlphaVar.there nb078_alphaDummy_1186_ne_1195 (nb078_alphaDummy_1189_ne_1196 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1179))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1181 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1187_ne_1199 (nb078_alphaDummy_1190_ne_1200 h) <|
          TAlphaVar.there nb078_alphaDummy_1187_ne_1195 (nb078_alphaDummy_1190_ne_1196 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1179_ne_1183 (nb078_alphaDummy_1181_ne_1184 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1179_ne_1183 (nb078_alphaDummy_1181_ne_1184 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1179_ne_1183 (nb078_alphaDummy_1181_ne_1184 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part161`. -/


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

theorem nb078_alphaDummy_1172_ne_1205 : nb078AlphaDummy1172 ≠ nb078AlphaDummy1205 := by
  unfold nb078AlphaDummy1205
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1254 0)

theorem nb078_alphaDummy_1174_ne_1206 (h : Var) :
    (nb078AlphaDummy1174 h) ≠ (nb078AlphaDummy1206 h) := by
  unfold nb078AlphaDummy1206
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1255 h) 0)

theorem nb078_alphaDummy_1172_ne_1203 : nb078AlphaDummy1172 ≠ nb078AlphaDummy1203 := by
  unfold nb078AlphaDummy1203
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1252 0)

theorem nb078_alphaDummy_1174_ne_1204 (h : Var) :
    (nb078AlphaDummy1174 h) ≠ (nb078AlphaDummy1204 h) := by
  unfold nb078AlphaDummy1204
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1253 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0141`. -/
@[expose]
noncomputable def nb078SplitAlpha0141 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1205), (nb078AlphaDummy1206 h)),
        ((nb078AlphaDummy1203), (nb078AlphaDummy1204 h)),
        ((nb078AlphaDummy1172), (nb078AlphaDummy1174 h)),
        ((nb078AlphaDummy1171), (nb078AlphaDummy1173 h)),
        ((nb078AlphaDummy1201), (nb078AlphaDummy1202 h)),
        ((nb078AlphaDummy1175), (nb078AlphaDummy1176 h)),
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
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1205))
          (synCphi (Class.cv (nb078AlphaDummy1172)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1205))
            (synCphi (Class.cv (nb078AlphaDummy1172))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1206 h))
          (synCphi (Class.cv (nb078AlphaDummy1174 h)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1206 h))
            (synCphi (Class.cv (nb078AlphaDummy1174 h)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1172_ne_1179 (nb078_alphaDummy_1174_ne_1181 h) <|
      TAlphaVar.there nb078_alphaDummy_1172_ne_1180 (nb078_alphaDummy_1174_ne_1182 h) <|
      TAlphaVar.there nb078_alphaDummy_1172_ne_1205 (nb078_alphaDummy_1174_ne_1206 h) <|
      TAlphaVar.there nb078_alphaDummy_1172_ne_1203 (nb078_alphaDummy_1174_ne_1204 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy1172))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy1174 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1179_ne_1186 (nb078_alphaDummy_1181_ne_1189 h) <|
              TAlphaVar.there nb078_alphaDummy_1179_ne_1185 (nb078_alphaDummy_1181_ne_1188 h) <|
              TAlphaVar.there nb078_alphaDummy_1179_ne_1183 (nb078_alphaDummy_1181_ne_1184 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_1186_ne_1193
                        (nb078_alphaDummy_1189_ne_1194 h) <| TAlphaVar.there
                        nb078_alphaDummy_1186_ne_1191 (nb078_alphaDummy_1189_ne_1192 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy1179))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy1181 h))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_1187_ne_1193 (nb078_alphaDummy_1190_ne_1194 h) <|
                  TAlphaVar.there nb078_alphaDummy_1187_ne_1191 (nb078_alphaDummy_1190_ne_1192 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1179))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1181 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1179))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1181 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1186_ne_1197 (nb078_alphaDummy_1189_ne_1198 h) <|
              TAlphaVar.there nb078_alphaDummy_1186_ne_1195 (nb078_alphaDummy_1189_ne_1196 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1179))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1181 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1187_ne_1199 (nb078_alphaDummy_1190_ne_1200 h) <|
          TAlphaVar.there nb078_alphaDummy_1187_ne_1195 (nb078_alphaDummy_1190_ne_1196 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1179_ne_1183 (nb078_alphaDummy_1181_ne_1184 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1179_ne_1183 (nb078_alphaDummy_1181_ne_1184 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1179_ne_1183 (nb078_alphaDummy_1181_ne_1184 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part162`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0142`. -/
@[expose]
noncomputable def nb078SplitAlpha0142 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy859), (nb078AlphaDummy860 h)),
        ((nb078AlphaDummy857), (nb078AlphaDummy858 h)),
        ((nb078AlphaDummy848), (nb078AlphaDummy850 h)),
        ((nb078AlphaDummy847), (nb078AlphaDummy849 h)),
        ((nb078AlphaDummy851), (nb078AlphaDummy852 h)),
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
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy859))
          (Class.cab (nb078AlphaDummy853)
            (synWrex (nb078AlphaDummy854) (Class.cv (nb078AlphaDummy847))
              (Wff.classEq (Class.cv (nb078AlphaDummy853))
                (synCphi (Class.cv (nb078AlphaDummy854))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy859)) (Class.cab (nb078AlphaDummy853)
              (synWrex (nb078AlphaDummy854) (Class.cv (nb078AlphaDummy847))
                (Wff.classEq (Class.cv (nb078AlphaDummy853))
                  (synCphi (Class.cv (nb078AlphaDummy854)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy860 h))
          (Class.cab (nb078AlphaDummy855 h)
            (synWrex (nb078AlphaDummy856 h) (Class.cv (nb078AlphaDummy849 h))
              (Wff.classEq (Class.cv (nb078AlphaDummy855 h))
                (synCphi (Class.cv (nb078AlphaDummy856 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy860 h))
            (Class.cab (nb078AlphaDummy855 h)
              (synWrex (nb078AlphaDummy856 h) (Class.cv (nb078AlphaDummy849 h))
                (Wff.classEq (Class.cv (nb078AlphaDummy855 h))
                  (synCphi (Class.cv (nb078AlphaDummy856 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_847_ne_854 (nb078_alphaDummy_849_ne_856 h) <|
      TAlphaVar.there nb078_alphaDummy_847_ne_853 (nb078_alphaDummy_849_ne_855 h) <|
      TAlphaVar.there nb078_alphaDummy_847_ne_859 (nb078_alphaDummy_849_ne_860 h) <|
      TAlphaVar.there nb078_alphaDummy_847_ne_857 (nb078_alphaDummy_849_ne_858 h) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy002))).fv) (by decide))
        (freshVar_injective (((Class.cv h)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy847))).fv ∪ ((Class.cv
            (nb078AlphaDummy848))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy849 h))).fv ∪ ((Class.cv (nb078AlphaDummy850
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_854_ne_861 (nb078_alphaDummy_856_ne_863 h) <|
      TAlphaVar.there nb078_alphaDummy_854_ne_862 (nb078_alphaDummy_856_ne_864 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy854))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy856 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_861_ne_868 (nb078_alphaDummy_863_ne_871 h) <|
              TAlphaVar.there nb078_alphaDummy_861_ne_867 (nb078_alphaDummy_863_ne_870 h) <|
              TAlphaVar.there nb078_alphaDummy_861_ne_865 (nb078_alphaDummy_863_ne_866 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_868_ne_875 (nb078_alphaDummy_871_ne_876 h) <|
                      TAlphaVar.there nb078_alphaDummy_868_ne_873 (nb078_alphaDummy_871_ne_874 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy861))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy863 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_869_ne_875 (nb078_alphaDummy_872_ne_876 h) <|
                  TAlphaVar.there nb078_alphaDummy_869_ne_873 (nb078_alphaDummy_872_ne_874 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy861))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy863 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy861))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy863 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_868_ne_879 (nb078_alphaDummy_871_ne_880 h) <|
              TAlphaVar.there nb078_alphaDummy_868_ne_877 (nb078_alphaDummy_871_ne_878 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy861))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy863 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_869_ne_881 (nb078_alphaDummy_872_ne_882 h) <|
          TAlphaVar.there nb078_alphaDummy_869_ne_877 (nb078_alphaDummy_872_ne_878 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_861_ne_865 (nb078_alphaDummy_863_ne_866 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_861_ne_865 (nb078_alphaDummy_863_ne_866 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_861_ne_865 (nb078_alphaDummy_863_ne_866 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
