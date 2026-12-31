/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block055

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part165`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0145`. -/
@[expose]
noncomputable def nb078SplitAlpha0145 (x : Var) (y : Var) (h : Var) :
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

theorem nb078_alphaDummy_1130_ne_1133 : nb078AlphaDummy1130 ≠ nb078AlphaDummy1133 := by
  unfold nb078AlphaDummy1133
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1178 0)

theorem nb078_alphaDummy_1132_ne_1134 (h : Var) :
    (nb078AlphaDummy1132 h) ≠ (nb078AlphaDummy1134 h) := by
  unfold nb078AlphaDummy1134
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1179 h) 0)

theorem nb078_alphaDummy_1129_ne_1133 : nb078AlphaDummy1129 ≠ nb078AlphaDummy1133 := by
  unfold nb078AlphaDummy1133
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1176 0)

theorem nb078_alphaDummy_1131_ne_1134 (h : Var) :
    (nb078AlphaDummy1131 h) ≠ (nb078AlphaDummy1134 h) := by
  unfold nb078AlphaDummy1134
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1177 h) 0)

theorem nb078_alphaDummy_1130_ne_1136 : nb078AlphaDummy1130 ≠ nb078AlphaDummy1136 := by
  unfold nb078AlphaDummy1136
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1208 1)

theorem nb078_alphaDummy_1132_ne_1138 (h : Var) :
    (nb078AlphaDummy1132 h) ≠ (nb078AlphaDummy1138 h) := by
  unfold nb078AlphaDummy1138
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1210 h) 1)

theorem nb078_alphaDummy_1130_ne_1135 : nb078AlphaDummy1130 ≠ nb078AlphaDummy1135 := by
  unfold nb078AlphaDummy1135
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1208 0)

theorem nb078_alphaDummy_1132_ne_1137 (h : Var) :
    (nb078AlphaDummy1132 h) ≠ (nb078AlphaDummy1137 h) := by
  unfold nb078AlphaDummy1137
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1210 h) 0)

theorem nb078_alphaDummy_1130_ne_1165 : nb078AlphaDummy1130 ≠ nb078AlphaDummy1165 := by
  unfold nb078AlphaDummy1165
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1212 0)

theorem nb078_alphaDummy_1132_ne_1166 (h : Var) :
    (nb078AlphaDummy1132 h) ≠ (nb078AlphaDummy1166 h) := by
  unfold nb078AlphaDummy1166
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1213 h) 0)

theorem nb078_alphaDummy_1130_ne_1139 : nb078AlphaDummy1130 ≠ nb078AlphaDummy1139 := by
  unfold nb078AlphaDummy1139
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1209 0)

theorem nb078_alphaDummy_1132_ne_1140 (h : Var) :
    (nb078AlphaDummy1132 h) ≠ (nb078AlphaDummy1140 h) := by
  unfold nb078AlphaDummy1140
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1211 h) 0)

theorem nb078_alphaDummy_1129_ne_1172 : nb078AlphaDummy1129 ≠ nb078AlphaDummy1172 := by
  unfold nb078AlphaDummy1172
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1246 1)

theorem nb078_alphaDummy_1131_ne_1174 (h : Var) :
    (nb078AlphaDummy1131 h) ≠ (nb078AlphaDummy1174 h) := by
  unfold nb078AlphaDummy1174
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1248 h) 1)

theorem nb078_alphaDummy_1129_ne_1171 : nb078AlphaDummy1129 ≠ nb078AlphaDummy1171 := by
  unfold nb078AlphaDummy1171
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1246 0)

theorem nb078_alphaDummy_1131_ne_1173 (h : Var) :
    (nb078AlphaDummy1131 h) ≠ (nb078AlphaDummy1173 h) := by
  unfold nb078AlphaDummy1173
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1248 h) 0)

theorem nb078_alphaDummy_1129_ne_1201 : nb078AlphaDummy1129 ≠ nb078AlphaDummy1201 := by
  unfold nb078AlphaDummy1201
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1250 0)

theorem nb078_alphaDummy_1131_ne_1202 (h : Var) :
    (nb078AlphaDummy1131 h) ≠ (nb078AlphaDummy1202 h) := by
  unfold nb078AlphaDummy1202
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1251 h) 0)

theorem nb078_alphaDummy_1129_ne_1175 : nb078AlphaDummy1129 ≠ nb078AlphaDummy1175 := by
  unfold nb078AlphaDummy1175
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1247 0)

theorem nb078_alphaDummy_1131_ne_1176 (h : Var) :
    (nb078AlphaDummy1131 h) ≠ (nb078AlphaDummy1176 h) := by
  unfold nb078AlphaDummy1176
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1249 h) 0)

theorem nb078_alphaDummy_002_ne_1130 : nb078AlphaDummy002 ≠ nb078AlphaDummy1130 := by
  unfold nb078AlphaDummy1130
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1266 1)

theorem nb078_alphaDummy_h_ne_1132 (h : Var) : h ≠ (nb078AlphaDummy1132 h) := by
  unfold nb078AlphaDummy1132
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1267 h) 1)

theorem nb078_alphaDummy_002_ne_1129 : nb078AlphaDummy002 ≠ nb078AlphaDummy1129 := by
  unfold nb078AlphaDummy1129
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1266 0)

theorem nb078_alphaDummy_h_ne_1131 (h : Var) : h ≠ (nb078AlphaDummy1131 h) := by
  unfold nb078AlphaDummy1131
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1267 h) 0)

theorem nb078_alphaDummy_002_ne_1133 : nb078AlphaDummy002 ≠ nb078AlphaDummy1133 := by
  unfold nb078AlphaDummy1133
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1264 0)

theorem nb078_alphaDummy_h_ne_1134 (h : Var) : h ≠ (nb078AlphaDummy1134 h) := by
  unfold nb078AlphaDummy1134
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1265 h) 0)

theorem nb078_alphaDummy_002_ne_1051 : nb078AlphaDummy002 ≠ nb078AlphaDummy1051 := by
  unfold nb078AlphaDummy1051
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1260 2)

theorem nb078_alphaDummy_h_ne_1054 (h : Var) : h ≠ (nb078AlphaDummy1054 h) := by
  unfold nb078AlphaDummy1054
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1262 h) 2)

theorem nb078_alphaDummy_002_ne_1050 : nb078AlphaDummy002 ≠ nb078AlphaDummy1050 := by
  unfold nb078AlphaDummy1050
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1260 1)

theorem nb078_alphaDummy_h_ne_1053 (h : Var) : h ≠ (nb078AlphaDummy1053 h) := by
  unfold nb078AlphaDummy1053
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1262 h) 1)

theorem nb078_alphaDummy_002_ne_1049 : nb078AlphaDummy002 ≠ nb078AlphaDummy1049 := by
  unfold nb078AlphaDummy1049
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1260 0)

theorem nb078_alphaDummy_h_ne_1052 (h : Var) : h ≠ (nb078AlphaDummy1052 h) := by
  unfold nb078AlphaDummy1052
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1262 h) 0)

theorem nb078_alphaDummy_002_ne_1055 : nb078AlphaDummy002 ≠ nb078AlphaDummy1055 := by
  unfold nb078AlphaDummy1055
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1261 0)

theorem nb078_alphaDummy_h_ne_1056 (h : Var) : h ≠ (nb078AlphaDummy1056 h) := by
  unfold nb078AlphaDummy1056
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1263 h) 0)

theorem nb078_alphaDummy_002_ne_1047 : nb078AlphaDummy002 ≠ nb078AlphaDummy1047 := by
  unfold nb078AlphaDummy1047
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1258 0)

theorem nb078_alphaDummy_h_ne_1048 (h : Var) : h ≠ (nb078AlphaDummy1048 h) := by
  unfold nb078AlphaDummy1048
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1259 h) 0)

theorem nb078_alphaDummy_002_ne_1045 : nb078AlphaDummy002 ≠ nb078AlphaDummy1045 := by
  unfold nb078AlphaDummy1045
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1256 0)

theorem nb078_alphaDummy_h_ne_1046 (h : Var) : h ≠ (nb078AlphaDummy1046 h) := by
  unfold nb078AlphaDummy1046
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1257 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0146`. -/
@[expose]
noncomputable def nb078SplitAlpha0146 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1130), (nb078AlphaDummy1132 h)),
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
      (Wff.imp (Wff.classEq (Class.cv (nb078AlphaDummy1133))
          (synCop (Class.cv (nb078AlphaDummy1129)) (Class.cv (nb078AlphaDummy1130))))
        (Wff.neg (synWbr (Class.cv (nb078AlphaDummy1130))
            (synCcnv (Class.cv (nb078AlphaDummy002))) (Class.cv (nb078AlphaDummy1129)))))
      (Wff.imp (Wff.classEq (Class.cv (nb078AlphaDummy1134 h))
          (synCop (Class.cv (nb078AlphaDummy1131 h)) (Class.cv (nb078AlphaDummy1132 h))))
        (Wff.neg (synWbr (Class.cv (nb078AlphaDummy1132 h)) (synCcnv (Class.cv h))
            (Class.cv (nb078AlphaDummy1131 h))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_1130_ne_1133)
            (Ne.symm (nb078_alphaDummy_1132_ne_1134 h)) <| TAlphaVar.there
            (Ne.symm nb078_alphaDummy_1129_ne_1133) (Ne.symm (nb078_alphaDummy_1131_ne_1134 h)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0138 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1130_ne_1136 (nb078_alphaDummy_1132_ne_1138 h) <|
          TAlphaVar.there nb078_alphaDummy_1130_ne_1135 (nb078_alphaDummy_1132_ne_1137 h) <|
          TAlphaVar.there nb078_alphaDummy_1130_ne_1165 (nb078_alphaDummy_1132_ne_1166 h) <|
          TAlphaVar.there nb078_alphaDummy_1130_ne_1139 (nb078_alphaDummy_1132_ne_1140 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy1129))).fv ∪ ((Class.cv
                (nb078AlphaDummy1130))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy1131 h))).fv ∪ ((Class.cv
                (nb078AlphaDummy1132 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0139 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.neg <|
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0140 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1129_ne_1172 (nb078_alphaDummy_1131_ne_1174 h) <|
          TAlphaVar.there nb078_alphaDummy_1129_ne_1171 (nb078_alphaDummy_1131_ne_1173 h) <|
          TAlphaVar.there nb078_alphaDummy_1129_ne_1201 (nb078_alphaDummy_1131_ne_1202 h) <|
          TAlphaVar.there nb078_alphaDummy_1129_ne_1175 (nb078_alphaDummy_1131_ne_1176 h) <|
          TAlphaVar.there
            (freshVar_injective (((synCcnv (Class.cv (nb078AlphaDummy002)))).fv) (by decide))
            (freshVar_injective (((synCcnv (Class.cv h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy1130))).fv ∪ ((Class.cv
                (nb078AlphaDummy1129))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy1132 h))).fv ∪ ((Class.cv
                (nb078AlphaDummy1131 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0141 x y h))) <|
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
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0142 x y h))) <|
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
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0143 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0144 x y h))) <|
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
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0145 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
  TAlphaVar.there nb078_alphaDummy_002_ne_848 (nb078_alphaDummy_h_ne_850 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_847 (nb078_alphaDummy_h_ne_849 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_851 (nb078_alphaDummy_h_ne_852 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1130 (nb078_alphaDummy_h_ne_1132 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1129 (nb078_alphaDummy_h_ne_1131 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1133 (nb078_alphaDummy_h_ne_1134 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1051 (nb078_alphaDummy_h_ne_1054 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1050 (nb078_alphaDummy_h_ne_1053 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1049 (nb078_alphaDummy_h_ne_1052 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1055 (nb078_alphaDummy_h_ne_1056 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1047 (nb078_alphaDummy_h_ne_1048 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1045 (nb078_alphaDummy_h_ne_1046 h) (TAlphaVar.here _ _ _)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part166`. -/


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

theorem nb078_alphaDummy_1051_ne_1208 : nb078AlphaDummy1051 ≠ nb078AlphaDummy1208 := by
  unfold nb078AlphaDummy1208
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1268 1)

theorem nb078_alphaDummy_1054_ne_1210 (h : Var) :
    (nb078AlphaDummy1054 h) ≠ (nb078AlphaDummy1210 h) := by
  unfold nb078AlphaDummy1210
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1270 h) 1)

theorem nb078_alphaDummy_1051_ne_1207 : nb078AlphaDummy1051 ≠ nb078AlphaDummy1207 := by
  unfold nb078AlphaDummy1207
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1268 0)

theorem nb078_alphaDummy_1054_ne_1209 (h : Var) :
    (nb078AlphaDummy1054 h) ≠ (nb078AlphaDummy1209 h) := by
  unfold nb078AlphaDummy1209
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1270 h) 0)

theorem nb078_alphaDummy_1051_ne_1213 : nb078AlphaDummy1051 ≠ nb078AlphaDummy1213 := by
  unfold nb078AlphaDummy1213
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1272 0)

theorem nb078_alphaDummy_1054_ne_1214 (h : Var) :
    (nb078AlphaDummy1054 h) ≠ (nb078AlphaDummy1214 h) := by
  unfold nb078AlphaDummy1214
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1273 h) 0)

theorem nb078_alphaDummy_1051_ne_1211 : nb078AlphaDummy1051 ≠ nb078AlphaDummy1211 := by
  unfold nb078AlphaDummy1211
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1269 0)

theorem nb078_alphaDummy_1054_ne_1212 (h : Var) :
    (nb078AlphaDummy1054 h) ≠ (nb078AlphaDummy1212 h) := by
  unfold nb078AlphaDummy1212
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1271 h) 0)

theorem nb078_alphaDummy_1208_ne_1215 : nb078AlphaDummy1208 ≠ nb078AlphaDummy1215 := by
  unfold nb078AlphaDummy1215
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1274 0)

theorem nb078_alphaDummy_1210_ne_1217 (h : Var) :
    (nb078AlphaDummy1210 h) ≠ (nb078AlphaDummy1217 h) := by
  unfold nb078AlphaDummy1217
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1275 h) 0)

theorem nb078_alphaDummy_1208_ne_1216 : nb078AlphaDummy1208 ≠ nb078AlphaDummy1216 := by
  unfold nb078AlphaDummy1216
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1274 1)

theorem nb078_alphaDummy_1210_ne_1218 (h : Var) :
    (nb078AlphaDummy1210 h) ≠ (nb078AlphaDummy1218 h) := by
  unfold nb078AlphaDummy1218
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1275 h) 1)

theorem nb078_alphaDummy_1215_ne_1222 : nb078AlphaDummy1215 ≠ nb078AlphaDummy1222 := by
  unfold nb078AlphaDummy1222
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1278 1)

theorem nb078_alphaDummy_1217_ne_1225 (h : Var) :
    (nb078AlphaDummy1217 h) ≠ (nb078AlphaDummy1225 h) := by
  unfold nb078AlphaDummy1225
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1279 h) 1)

theorem nb078_alphaDummy_1215_ne_1221 : nb078AlphaDummy1215 ≠ nb078AlphaDummy1221 := by
  unfold nb078AlphaDummy1221
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1278 0)

theorem nb078_alphaDummy_1217_ne_1224 (h : Var) :
    (nb078AlphaDummy1217 h) ≠ (nb078AlphaDummy1224 h) := by
  unfold nb078AlphaDummy1224
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1279 h) 0)

theorem nb078_alphaDummy_1215_ne_1219 : nb078AlphaDummy1215 ≠ nb078AlphaDummy1219 := by
  unfold nb078AlphaDummy1219
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1276 0)

theorem nb078_alphaDummy_1217_ne_1220 (h : Var) :
    (nb078AlphaDummy1217 h) ≠ (nb078AlphaDummy1220 h) := by
  unfold nb078AlphaDummy1220
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1277 h) 0)

theorem nb078_alphaDummy_1222_ne_1229 : nb078AlphaDummy1222 ≠ nb078AlphaDummy1229 := by
  unfold nb078AlphaDummy1229
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1282 0)

theorem nb078_alphaDummy_1225_ne_1230 (h : Var) :
    (nb078AlphaDummy1225 h) ≠ (nb078AlphaDummy1230 h) := by
  unfold nb078AlphaDummy1230
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1283 h) 0)

theorem nb078_alphaDummy_1222_ne_1227 : nb078AlphaDummy1222 ≠ nb078AlphaDummy1227 := by
  unfold nb078AlphaDummy1227
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1280 0)

theorem nb078_alphaDummy_1225_ne_1228 (h : Var) :
    (nb078AlphaDummy1225 h) ≠ (nb078AlphaDummy1228 h) := by
  unfold nb078AlphaDummy1228
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1281 h) 0)

theorem nb078_alphaDummy_1223_ne_1229 : nb078AlphaDummy1223 ≠ nb078AlphaDummy1229 := by
  unfold nb078AlphaDummy1229
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1286 0)

theorem nb078_alphaDummy_1226_ne_1230 (h : Var) :
    (nb078AlphaDummy1226 h) ≠ (nb078AlphaDummy1230 h) := by
  unfold nb078AlphaDummy1230
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1287 h) 0)

theorem nb078_alphaDummy_1223_ne_1227 : nb078AlphaDummy1223 ≠ nb078AlphaDummy1227 := by
  unfold nb078AlphaDummy1227
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1284 0)

theorem nb078_alphaDummy_1226_ne_1228 (h : Var) :
    (nb078AlphaDummy1226 h) ≠ (nb078AlphaDummy1228 h) := by
  unfold nb078AlphaDummy1228
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1285 h) 0)

theorem nb078_alphaDummy_1222_ne_1233 : nb078AlphaDummy1222 ≠ nb078AlphaDummy1233 := by
  unfold nb078AlphaDummy1233
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1290 0)

theorem nb078_alphaDummy_1225_ne_1234 (h : Var) :
    (nb078AlphaDummy1225 h) ≠ (nb078AlphaDummy1234 h) := by
  unfold nb078AlphaDummy1234
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1291 h) 0)

theorem nb078_alphaDummy_1222_ne_1231 : nb078AlphaDummy1222 ≠ nb078AlphaDummy1231 := by
  unfold nb078AlphaDummy1231
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1288 0)

theorem nb078_alphaDummy_1225_ne_1232 (h : Var) :
    (nb078AlphaDummy1225 h) ≠ (nb078AlphaDummy1232 h) := by
  unfold nb078AlphaDummy1232
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1289 h) 0)

theorem nb078_alphaDummy_1223_ne_1235 : nb078AlphaDummy1223 ≠ nb078AlphaDummy1235 := by
  unfold nb078AlphaDummy1235
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1294 0)

theorem nb078_alphaDummy_1226_ne_1236 (h : Var) :
    (nb078AlphaDummy1226 h) ≠ (nb078AlphaDummy1236 h) := by
  unfold nb078AlphaDummy1236
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1295 h) 0)

theorem nb078_alphaDummy_1223_ne_1231 : nb078AlphaDummy1223 ≠ nb078AlphaDummy1231 := by
  unfold nb078AlphaDummy1231
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1292 0)

theorem nb078_alphaDummy_1226_ne_1232 (h : Var) :
    (nb078AlphaDummy1226 h) ≠ (nb078AlphaDummy1232 h) := by
  unfold nb078AlphaDummy1232
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1293 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0147`. -/
@[expose]
noncomputable def nb078SplitAlpha0147 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1213), (nb078AlphaDummy1214 h)),
        ((nb078AlphaDummy1211), (nb078AlphaDummy1212 h)),
        ((nb078AlphaDummy1051), (nb078AlphaDummy1054 h)),
        ((nb078AlphaDummy1050), (nb078AlphaDummy1053 h)),
        ((nb078AlphaDummy1049), (nb078AlphaDummy1052 h)),
        ((nb078AlphaDummy1055), (nb078AlphaDummy1056 h)),
        ((nb078AlphaDummy1047), (nb078AlphaDummy1048 h)),
        ((nb078AlphaDummy1045), (nb078AlphaDummy1046 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1213))
          (Class.cab (nb078AlphaDummy1207)
            (synWrex (nb078AlphaDummy1208) (Class.cv (nb078AlphaDummy1051))
              (Wff.classEq (Class.cv (nb078AlphaDummy1207))
                (synCphi (Class.cv (nb078AlphaDummy1208))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1213)) (Class.cab (nb078AlphaDummy1207)
              (synWrex (nb078AlphaDummy1208) (Class.cv (nb078AlphaDummy1051))
                (Wff.classEq (Class.cv (nb078AlphaDummy1207))
                  (synCphi (Class.cv (nb078AlphaDummy1208)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1214 h))
          (Class.cab (nb078AlphaDummy1209 h)
            (synWrex (nb078AlphaDummy1210 h) (Class.cv (nb078AlphaDummy1054 h))
              (Wff.classEq (Class.cv (nb078AlphaDummy1209 h))
                (synCphi (Class.cv (nb078AlphaDummy1210 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1214 h))
            (Class.cab (nb078AlphaDummy1209 h)
              (synWrex (nb078AlphaDummy1210 h) (Class.cv (nb078AlphaDummy1054 h))
                (Wff.classEq (Class.cv (nb078AlphaDummy1209 h))
                  (synCphi (Class.cv (nb078AlphaDummy1210 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1051_ne_1208 (nb078_alphaDummy_1054_ne_1210 h) <|
      TAlphaVar.there nb078_alphaDummy_1051_ne_1207 (nb078_alphaDummy_1054_ne_1209 h) <|
      TAlphaVar.there nb078_alphaDummy_1051_ne_1213 (nb078_alphaDummy_1054_ne_1214 h) <|
      TAlphaVar.there nb078_alphaDummy_1051_ne_1211 (nb078_alphaDummy_1054_ne_1212 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy1051))).fv ∪ ((Class.cv
            (nb078AlphaDummy1050))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy1054 h))).fv ∪ ((Class.cv
            (nb078AlphaDummy1053 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1208_ne_1215 (nb078_alphaDummy_1210_ne_1217 h) <|
      TAlphaVar.there nb078_alphaDummy_1208_ne_1216 (nb078_alphaDummy_1210_ne_1218 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy1208))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy1210 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1215_ne_1222 (nb078_alphaDummy_1217_ne_1225 h) <|
              TAlphaVar.there nb078_alphaDummy_1215_ne_1221 (nb078_alphaDummy_1217_ne_1224 h) <|
              TAlphaVar.there nb078_alphaDummy_1215_ne_1219 (nb078_alphaDummy_1217_ne_1220 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_1222_ne_1229
                        (nb078_alphaDummy_1225_ne_1230 h) <| TAlphaVar.there
                        nb078_alphaDummy_1222_ne_1227 (nb078_alphaDummy_1225_ne_1228 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy1215))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy1217 h))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_1223_ne_1229 (nb078_alphaDummy_1226_ne_1230 h) <|
                  TAlphaVar.there nb078_alphaDummy_1223_ne_1227 (nb078_alphaDummy_1226_ne_1228 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1215))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1217 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1215))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1217 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1222_ne_1233 (nb078_alphaDummy_1225_ne_1234 h) <|
              TAlphaVar.there nb078_alphaDummy_1222_ne_1231 (nb078_alphaDummy_1225_ne_1232 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy1215))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy1217 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1223_ne_1235 (nb078_alphaDummy_1226_ne_1236 h) <|
          TAlphaVar.there nb078_alphaDummy_1223_ne_1231 (nb078_alphaDummy_1226_ne_1232 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1215_ne_1219 (nb078_alphaDummy_1217_ne_1220 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1215_ne_1219 (nb078_alphaDummy_1217_ne_1220 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1215_ne_1219 (nb078_alphaDummy_1217_ne_1220 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
