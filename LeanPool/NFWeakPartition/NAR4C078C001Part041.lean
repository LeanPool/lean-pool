/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block012

/-! NF weak partition development: NAR4C078C001Part041. -/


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

theorem nb078_alphaDummy_168_ne_201 : nb078AlphaDummy168 ≠ nb078AlphaDummy201 := by
  unfold nb078AlphaDummy201
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0208 0)

theorem nb078_alphaDummy_170_ne_202 (f : Var) :
    (nb078AlphaDummy170 f) ≠ (nb078AlphaDummy202 f) := by
  unfold nb078AlphaDummy202
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0209 f) 0)

theorem nb078_alphaDummy_168_ne_199 : nb078AlphaDummy168 ≠ nb078AlphaDummy199 := by
  unfold nb078AlphaDummy199
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0206 0)

theorem nb078_alphaDummy_170_ne_200 (f : Var) :
    (nb078AlphaDummy170 f) ≠ (nb078AlphaDummy200 f) := by
  unfold nb078AlphaDummy200
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0207 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0009`. -/
@[expose]
noncomputable def nb078SplitAlpha0009 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy199), (nb078AlphaDummy200 f)),
        ((nb078AlphaDummy168), (nb078AlphaDummy170 f)),
        ((nb078AlphaDummy167), (nb078AlphaDummy169 f)),
        ((nb078AlphaDummy197), (nb078AlphaDummy198 f)),
        ((nb078AlphaDummy171), (nb078AlphaDummy172 f)),
        ((nb078AlphaDummy011), (nb078AlphaDummy014 f)),
        ((nb078AlphaDummy010), (nb078AlphaDummy013 f)),
        ((nb078AlphaDummy009), (nb078AlphaDummy012 f)),
        ((nb078AlphaDummy015), (nb078AlphaDummy016 f)),
        ((nb078AlphaDummy007), (nb078AlphaDummy008 f)),
        ((nb078AlphaDummy005), (nb078AlphaDummy006 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.classMem (Class.cv (nb078AlphaDummy199))
        (synCcompl (synCphi (Class.cv (nb078AlphaDummy168)))))
      (Wff.classMem (Class.cv (nb078AlphaDummy200 f))
        (synCcompl (synCphi (Class.cv (nb078AlphaDummy170 f))))) :=
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_168_ne_175 (nb078_alphaDummy_170_ne_177 f) <|
      TAlphaVar.there nb078_alphaDummy_168_ne_176 (nb078_alphaDummy_170_ne_178 f) <|
      TAlphaVar.there nb078_alphaDummy_168_ne_201 (nb078_alphaDummy_170_ne_202 f) <|
      TAlphaVar.there nb078_alphaDummy_168_ne_199 (nb078_alphaDummy_170_ne_200 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy168))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy170 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_175_ne_182 (nb078_alphaDummy_177_ne_185 f) <|
              TAlphaVar.there nb078_alphaDummy_175_ne_181 (nb078_alphaDummy_177_ne_184 f) <|
              TAlphaVar.there nb078_alphaDummy_175_ne_179 (nb078_alphaDummy_177_ne_180 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_182_ne_189 (nb078_alphaDummy_185_ne_190 f) <|
                      TAlphaVar.there nb078_alphaDummy_182_ne_187 (nb078_alphaDummy_185_ne_188 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy175))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy177 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_183_ne_189 (nb078_alphaDummy_186_ne_190 f) <|
                  TAlphaVar.there nb078_alphaDummy_183_ne_187 (nb078_alphaDummy_186_ne_188 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy175))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy175))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_182_ne_193 (nb078_alphaDummy_185_ne_194 f) <|
              TAlphaVar.there nb078_alphaDummy_182_ne_191 (nb078_alphaDummy_185_ne_192 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy175))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_183_ne_195 (nb078_alphaDummy_186_ne_196 f) <|
          TAlphaVar.there nb078_alphaDummy_183_ne_191 (nb078_alphaDummy_186_ne_192 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_175_ne_179 (nb078_alphaDummy_177_ne_180 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_175_ne_179 (nb078_alphaDummy_177_ne_180 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_175_ne_179 (nb078_alphaDummy_177_ne_180 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb078_alphaDummy_010_ne_015 : nb078AlphaDummy010 ≠ nb078AlphaDummy015 := by
  unfold nb078AlphaDummy015
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0002 0)

theorem nb078_alphaDummy_013_ne_016 (f : Var) :
    (nb078AlphaDummy013 f) ≠ (nb078AlphaDummy016 f) := by
  unfold nb078AlphaDummy016
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0003 f) 0)

theorem nb078_alphaDummy_009_ne_015 : nb078AlphaDummy009 ≠ nb078AlphaDummy015 := by
  unfold nb078AlphaDummy015
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0000 0)

theorem nb078_alphaDummy_012_ne_016 (f : Var) :
    (nb078AlphaDummy012 f) ≠ (nb078AlphaDummy016 f) := by
  unfold nb078AlphaDummy016
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0001 f) 0)

theorem nb078_alphaDummy_010_ne_018 : nb078AlphaDummy010 ≠ nb078AlphaDummy018 := by
  unfold nb078AlphaDummy018
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0032 1)

theorem nb078_alphaDummy_013_ne_020 (f : Var) :
    (nb078AlphaDummy013 f) ≠ (nb078AlphaDummy020 f) := by
  unfold nb078AlphaDummy020
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0034 f) 1)

theorem nb078_alphaDummy_010_ne_017 : nb078AlphaDummy010 ≠ nb078AlphaDummy017 := by
  unfold nb078AlphaDummy017
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0032 0)

theorem nb078_alphaDummy_013_ne_019 (f : Var) :
    (nb078AlphaDummy013 f) ≠ (nb078AlphaDummy019 f) := by
  unfold nb078AlphaDummy019
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0034 f) 0)

theorem nb078_alphaDummy_010_ne_047 : nb078AlphaDummy010 ≠ nb078AlphaDummy047 := by
  unfold nb078AlphaDummy047
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0036 0)

theorem nb078_alphaDummy_013_ne_048 (f : Var) :
    (nb078AlphaDummy013 f) ≠ (nb078AlphaDummy048 f) := by
  unfold nb078AlphaDummy048
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0037 f) 0)

theorem nb078_alphaDummy_010_ne_021 : nb078AlphaDummy010 ≠ nb078AlphaDummy021 := by
  unfold nb078AlphaDummy021
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0033 0)

theorem nb078_alphaDummy_013_ne_022 (f : Var) :
    (nb078AlphaDummy013 f) ≠ (nb078AlphaDummy022 f) := by
  unfold nb078AlphaDummy022
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0035 f) 0)

theorem nb078_alphaDummy_011_ne_054 : nb078AlphaDummy011 ≠ nb078AlphaDummy054 := by
  unfold nb078AlphaDummy054
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0070 1)

theorem nb078_alphaDummy_014_ne_056 (f : Var) :
    (nb078AlphaDummy014 f) ≠ (nb078AlphaDummy056 f) := by
  unfold nb078AlphaDummy056
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0072 f) 1)

theorem nb078_alphaDummy_011_ne_053 : nb078AlphaDummy011 ≠ nb078AlphaDummy053 := by
  unfold nb078AlphaDummy053
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0070 0)

theorem nb078_alphaDummy_014_ne_055 (f : Var) :
    (nb078AlphaDummy014 f) ≠ (nb078AlphaDummy055 f) := by
  unfold nb078AlphaDummy055
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0072 f) 0)

theorem nb078_alphaDummy_011_ne_083 : nb078AlphaDummy011 ≠ nb078AlphaDummy083 := by
  unfold nb078AlphaDummy083
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0074 0)

theorem nb078_alphaDummy_014_ne_084 (f : Var) :
    (nb078AlphaDummy014 f) ≠ (nb078AlphaDummy084 f) := by
  unfold nb078AlphaDummy084
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0075 f) 0)

theorem nb078_alphaDummy_011_ne_057 : nb078AlphaDummy011 ≠ nb078AlphaDummy057 := by
  unfold nb078AlphaDummy057
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0071 0)

theorem nb078_alphaDummy_014_ne_058 (f : Var) :
    (nb078AlphaDummy014 f) ≠ (nb078AlphaDummy058 f) := by
  unfold nb078AlphaDummy058
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0073 f) 0)

theorem nb078_alphaDummy_090_ne_093 : nb078AlphaDummy090 ≠ nb078AlphaDummy093 := by
  unfold nb078AlphaDummy093
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0082 0)

theorem nb078_alphaDummy_092_ne_094 (f : Var) :
    (nb078AlphaDummy092 f) ≠ (nb078AlphaDummy094 f) := by
  unfold nb078AlphaDummy094
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0083 f) 0)

theorem nb078_alphaDummy_089_ne_093 : nb078AlphaDummy089 ≠ nb078AlphaDummy093 := by
  unfold nb078AlphaDummy093
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0080 0)

theorem nb078_alphaDummy_091_ne_094 (f : Var) :
    (nb078AlphaDummy091 f) ≠ (nb078AlphaDummy094 f) := by
  unfold nb078AlphaDummy094
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0081 f) 0)

theorem nb078_alphaDummy_090_ne_096 : nb078AlphaDummy090 ≠ nb078AlphaDummy096 := by
  unfold nb078AlphaDummy096
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0112 1)

theorem nb078_alphaDummy_092_ne_098 (f : Var) :
    (nb078AlphaDummy092 f) ≠ (nb078AlphaDummy098 f) := by
  unfold nb078AlphaDummy098
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0114 f) 1)

theorem nb078_alphaDummy_090_ne_095 : nb078AlphaDummy090 ≠ nb078AlphaDummy095 := by
  unfold nb078AlphaDummy095
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0112 0)

theorem nb078_alphaDummy_092_ne_097 (f : Var) :
    (nb078AlphaDummy092 f) ≠ (nb078AlphaDummy097 f) := by
  unfold nb078AlphaDummy097
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0114 f) 0)

theorem nb078_alphaDummy_090_ne_125 : nb078AlphaDummy090 ≠ nb078AlphaDummy125 := by
  unfold nb078AlphaDummy125
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0116 0)

theorem nb078_alphaDummy_092_ne_126 (f : Var) :
    (nb078AlphaDummy092 f) ≠ (nb078AlphaDummy126 f) := by
  unfold nb078AlphaDummy126
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0117 f) 0)

theorem nb078_alphaDummy_090_ne_099 : nb078AlphaDummy090 ≠ nb078AlphaDummy099 := by
  unfold nb078AlphaDummy099
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0113 0)

theorem nb078_alphaDummy_092_ne_100 (f : Var) :
    (nb078AlphaDummy092 f) ≠ (nb078AlphaDummy100 f) := by
  unfold nb078AlphaDummy100
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0115 f) 0)

theorem nb078_alphaDummy_089_ne_132 : nb078AlphaDummy089 ≠ nb078AlphaDummy132 := by
  unfold nb078AlphaDummy132
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0150 1)

theorem nb078_alphaDummy_091_ne_134 (f : Var) :
    (nb078AlphaDummy091 f) ≠ (nb078AlphaDummy134 f) := by
  unfold nb078AlphaDummy134
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0152 f) 1)

theorem nb078_alphaDummy_089_ne_131 : nb078AlphaDummy089 ≠ nb078AlphaDummy131 := by
  unfold nb078AlphaDummy131
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0150 0)

theorem nb078_alphaDummy_091_ne_133 (f : Var) :
    (nb078AlphaDummy091 f) ≠ (nb078AlphaDummy133 f) := by
  unfold nb078AlphaDummy133
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0152 f) 0)

theorem nb078_alphaDummy_089_ne_161 : nb078AlphaDummy089 ≠ nb078AlphaDummy161 := by
  unfold nb078AlphaDummy161
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0154 0)

theorem nb078_alphaDummy_091_ne_162 (f : Var) :
    (nb078AlphaDummy091 f) ≠ (nb078AlphaDummy162 f) := by
  unfold nb078AlphaDummy162
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0155 f) 0)

theorem nb078_alphaDummy_089_ne_135 : nb078AlphaDummy089 ≠ nb078AlphaDummy135 := by
  unfold nb078AlphaDummy135
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0151 0)

theorem nb078_alphaDummy_091_ne_136 (f : Var) :
    (nb078AlphaDummy091 f) ≠ (nb078AlphaDummy136 f) := by
  unfold nb078AlphaDummy136
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0153 f) 0)

theorem nb078_alphaDummy_000_ne_090 : nb078AlphaDummy000 ≠ nb078AlphaDummy090 := by
  unfold nb078AlphaDummy090
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0170 1)

theorem nb078_alphaDummy_f_ne_092 (f : Var) : f ≠ (nb078AlphaDummy092 f) := by
  unfold nb078AlphaDummy092
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0171 f) 1)

theorem nb078_alphaDummy_000_ne_089 : nb078AlphaDummy000 ≠ nb078AlphaDummy089 := by
  unfold nb078AlphaDummy089
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0170 0)

theorem nb078_alphaDummy_f_ne_091 (f : Var) : f ≠ (nb078AlphaDummy091 f) := by
  unfold nb078AlphaDummy091
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0171 f) 0)

theorem nb078_alphaDummy_000_ne_093 : nb078AlphaDummy000 ≠ nb078AlphaDummy093 := by
  unfold nb078AlphaDummy093
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0168 0)

theorem nb078_alphaDummy_f_ne_094 (f : Var) : f ≠ (nb078AlphaDummy094 f) := by
  unfold nb078AlphaDummy094
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0169 f) 0)

theorem nb078_alphaDummy_000_ne_011 : nb078AlphaDummy000 ≠ nb078AlphaDummy011 := by
  unfold nb078AlphaDummy011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0164 2)

theorem nb078_alphaDummy_f_ne_014 (f : Var) : f ≠ (nb078AlphaDummy014 f) := by
  unfold nb078AlphaDummy014
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0166 f) 2)

theorem nb078_alphaDummy_000_ne_010 : nb078AlphaDummy000 ≠ nb078AlphaDummy010 := by
  unfold nb078AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0164 1)

theorem nb078_alphaDummy_f_ne_013 (f : Var) : f ≠ (nb078AlphaDummy013 f) := by
  unfold nb078AlphaDummy013
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0166 f) 1)

theorem nb078_alphaDummy_000_ne_009 : nb078AlphaDummy000 ≠ nb078AlphaDummy009 := by
  unfold nb078AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0164 0)

theorem nb078_alphaDummy_f_ne_012 (f : Var) : f ≠ (nb078AlphaDummy012 f) := by
  unfold nb078AlphaDummy012
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0166 f) 0)

theorem nb078_alphaDummy_000_ne_015 : nb078AlphaDummy000 ≠ nb078AlphaDummy015 := by
  unfold nb078AlphaDummy015
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0165 0)

theorem nb078_alphaDummy_f_ne_016 (f : Var) : f ≠ (nb078AlphaDummy016 f) := by
  unfold nb078AlphaDummy016
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0167 f) 0)

theorem nb078_alphaDummy_000_ne_007 : nb078AlphaDummy000 ≠ nb078AlphaDummy007 := by
  unfold nb078AlphaDummy007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0162 0)

theorem nb078_alphaDummy_f_ne_008 (f : Var) : f ≠ (nb078AlphaDummy008 f) := by
  unfold nb078AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0163 f) 0)

theorem nb078_alphaDummy_000_ne_005 : nb078AlphaDummy000 ≠ nb078AlphaDummy005 := by
  unfold nb078AlphaDummy005
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0160 0)

theorem nb078_alphaDummy_f_ne_006 (f : Var) : f ≠ (nb078AlphaDummy006 f) := by
  unfold nb078AlphaDummy006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0161 f) 0)

theorem nb078_alphaDummy_010_ne_168 : nb078AlphaDummy010 ≠ nb078AlphaDummy168 := by
  unfold nb078AlphaDummy168
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0200 1)

theorem nb078_alphaDummy_013_ne_170 (f : Var) :
    (nb078AlphaDummy013 f) ≠ (nb078AlphaDummy170 f) := by
  unfold nb078AlphaDummy170
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0202 f) 1)

theorem nb078_alphaDummy_010_ne_167 : nb078AlphaDummy010 ≠ nb078AlphaDummy167 := by
  unfold nb078AlphaDummy167
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0200 0)

theorem nb078_alphaDummy_013_ne_169 (f : Var) :
    (nb078AlphaDummy013 f) ≠ (nb078AlphaDummy169 f) := by
  unfold nb078AlphaDummy169
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0202 f) 0)

theorem nb078_alphaDummy_010_ne_197 : nb078AlphaDummy010 ≠ nb078AlphaDummy197 := by
  unfold nb078AlphaDummy197
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0204 0)

theorem nb078_alphaDummy_013_ne_198 (f : Var) :
    (nb078AlphaDummy013 f) ≠ (nb078AlphaDummy198 f) := by
  unfold nb078AlphaDummy198
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0205 f) 0)

theorem nb078_alphaDummy_010_ne_171 : nb078AlphaDummy010 ≠ nb078AlphaDummy171 := by
  unfold nb078AlphaDummy171
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0201 0)

theorem nb078_alphaDummy_013_ne_172 (f : Var) :
    (nb078AlphaDummy013 f) ≠ (nb078AlphaDummy172 f) := by
  unfold nb078AlphaDummy172
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0203 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0010`. -/
@[expose]
noncomputable def nb078SplitAlpha0010 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy010), (nb078AlphaDummy013 f)),
        ((nb078AlphaDummy009), (nb078AlphaDummy012 f)),
        ((nb078AlphaDummy015), (nb078AlphaDummy016 f)),
        ((nb078AlphaDummy007), (nb078AlphaDummy008 f)),
        ((nb078AlphaDummy005), (nb078AlphaDummy006 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classEq (Class.cv (nb078AlphaDummy015))
          (synCop (Class.cv (nb078AlphaDummy009)) (Class.cv (nb078AlphaDummy010))))
        (Wff.neg (synWex (nb078AlphaDummy011) (synWa
              (synWbr (Class.cv (nb078AlphaDummy009))
                (synCcnv (Class.cv (nb078AlphaDummy000)))
                (Class.cv (nb078AlphaDummy011))) (synWbr (Class.cv (nb078AlphaDummy011))
                (Class.cv (nb078AlphaDummy000)) (Class.cv (nb078AlphaDummy010)))))))
      (Wff.imp (Wff.classEq (Class.cv (nb078AlphaDummy016 f))
          (synCop (Class.cv (nb078AlphaDummy012 f)) (Class.cv (nb078AlphaDummy013 f))))
        (Wff.neg (synWex (nb078AlphaDummy014 f) (synWa
              (synWbr (Class.cv (nb078AlphaDummy012 f)) (synCcnv (Class.cv f))
                (Class.cv (nb078AlphaDummy014 f)))
              (synWbr (Class.cv (nb078AlphaDummy014 f)) (Class.cv f)
                (Class.cv (nb078AlphaDummy013 f))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_010_ne_015)
            (Ne.symm (nb078_alphaDummy_013_ne_016 f)) <| TAlphaVar.there
            (Ne.symm nb078_alphaDummy_009_ne_015) (Ne.symm (nb078_alphaDummy_012_ne_016 f)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0000 x y f))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_010_ne_018 (nb078_alphaDummy_013_ne_020 f) <|
          TAlphaVar.there nb078_alphaDummy_010_ne_017 (nb078_alphaDummy_013_ne_019 f) <|
          TAlphaVar.there nb078_alphaDummy_010_ne_047 (nb078_alphaDummy_013_ne_048 f) <|
          TAlphaVar.there nb078_alphaDummy_010_ne_021 (nb078_alphaDummy_013_ne_022 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy009))).fv ∪ ((Class.cv
                (nb078AlphaDummy010))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy012 f))).fv ∪ ((Class.cv
                (nb078AlphaDummy013 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0001 x y f)))) <|
  TAlphaWff.neg <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0002 x y f))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_011_ne_054 (nb078_alphaDummy_014_ne_056 f) <|
              TAlphaVar.there nb078_alphaDummy_011_ne_053 (nb078_alphaDummy_014_ne_055 f) <|
              TAlphaVar.there nb078_alphaDummy_011_ne_083 (nb078_alphaDummy_014_ne_084 f) <|
              TAlphaVar.there nb078_alphaDummy_011_ne_057 (nb078_alphaDummy_014_ne_058 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy009))).fv ∪ ((Class.cv
                    (nb078AlphaDummy011))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy012 f))).fv ∪ ((Class.cv
                    (nb078AlphaDummy014 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb078SplitAlpha0003 x y f) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_090_ne_093)
                (Ne.symm (nb078_alphaDummy_092_ne_094 f)) <| TAlphaVar.there
                (Ne.symm nb078_alphaDummy_089_ne_093) (Ne.symm (nb078_alphaDummy_091_ne_094 f)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0004 x y f))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_090_ne_096 (nb078_alphaDummy_092_ne_098 f) <|
              TAlphaVar.there nb078_alphaDummy_090_ne_095 (nb078_alphaDummy_092_ne_097 f) <|
              TAlphaVar.there nb078_alphaDummy_090_ne_125 (nb078_alphaDummy_092_ne_126 f) <|
              TAlphaVar.there nb078_alphaDummy_090_ne_099 (nb078_alphaDummy_092_ne_100 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy089))).fv ∪ ((Class.cv
                    (nb078AlphaDummy090))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy091 f))).fv ∪ ((Class.cv
                    (nb078AlphaDummy092 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0005 x y f))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0006 x y f))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_089_ne_132 (nb078_alphaDummy_091_ne_134 f) <|
              TAlphaVar.there nb078_alphaDummy_089_ne_131 (nb078_alphaDummy_091_ne_133 f) <|
              TAlphaVar.there nb078_alphaDummy_089_ne_161 (nb078_alphaDummy_091_ne_162 f) <|
              TAlphaVar.there nb078_alphaDummy_089_ne_135 (nb078_alphaDummy_091_ne_136 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy000))).fv) (by decide))
                (freshVar_injective (((Class.cv f)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy090))).fv ∪ ((Class.cv
                    (nb078AlphaDummy089))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy092 f))).fv ∪ ((Class.cv
                    (nb078AlphaDummy091 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0007 x y f))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_000_ne_090 (nb078_alphaDummy_f_ne_092 f) <|
      TAlphaVar.there nb078_alphaDummy_000_ne_089 (nb078_alphaDummy_f_ne_091 f) <|
      TAlphaVar.there nb078_alphaDummy_000_ne_093 (nb078_alphaDummy_f_ne_094 f) <|
      TAlphaVar.there nb078_alphaDummy_000_ne_011 (nb078_alphaDummy_f_ne_014 f) <|
      TAlphaVar.there nb078_alphaDummy_000_ne_010 (nb078_alphaDummy_f_ne_013 f) <|
      TAlphaVar.there nb078_alphaDummy_000_ne_009 (nb078_alphaDummy_f_ne_012 f) <|
      TAlphaVar.there nb078_alphaDummy_000_ne_015 (nb078_alphaDummy_f_ne_016 f) <|
      TAlphaVar.there nb078_alphaDummy_000_ne_007 (nb078_alphaDummy_f_ne_008 f) <|
      TAlphaVar.there nb078_alphaDummy_000_ne_005 (nb078_alphaDummy_f_ne_006 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0008 x y f))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_010_ne_168 (nb078_alphaDummy_013_ne_170 f) <|
          TAlphaVar.there nb078_alphaDummy_010_ne_167 (nb078_alphaDummy_013_ne_169 f) <|
          TAlphaVar.there nb078_alphaDummy_010_ne_197 (nb078_alphaDummy_013_ne_198 f) <|
          TAlphaVar.there nb078_alphaDummy_010_ne_171 (nb078_alphaDummy_013_ne_172 f) <|
          TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy000))).fv ∪ ((synCcnv (Class.cv
                (nb078AlphaDummy000)))).fv) (by decide))
            (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy011))).fv ∪ ((Class.cv
                (nb078AlphaDummy010))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy014 f))).fv ∪ ((Class.cv
                (nb078AlphaDummy013 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb078SplitAlpha0009 x y f) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
  TAlphaVar.there nb078_alphaDummy_000_ne_011 (nb078_alphaDummy_f_ne_014 f) <|
  TAlphaVar.there nb078_alphaDummy_000_ne_010 (nb078_alphaDummy_f_ne_013 f) <|
  TAlphaVar.there nb078_alphaDummy_000_ne_009 (nb078_alphaDummy_f_ne_012 f) <|
  TAlphaVar.there nb078_alphaDummy_000_ne_015 (nb078_alphaDummy_f_ne_016 f) <|
  TAlphaVar.there nb078_alphaDummy_000_ne_007 (nb078_alphaDummy_f_ne_008 f) <|
  TAlphaVar.there nb078_alphaDummy_000_ne_005 (nb078_alphaDummy_f_ne_006 f) (TAlphaVar.here _ _ _)

theorem nb078_wpp_notmem_0506 : (nb078AlphaDummy007) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy007, fv_syn_cid] using (nb078_compact_fv_empty_0026)

theorem nb078_wpp_notmem_0507 (f : Var) : (nb078AlphaDummy008 f) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy008, fv_syn_cid] using (nb078_compact_fv_empty_0027 f)

theorem nb078_wpp_notmem_0508 : (nb078AlphaDummy005) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy005, fv_syn_cid] using (nb078_compact_fv_empty_0028)

theorem nb078_wpp_notmem_0509 (f : Var) : (nb078AlphaDummy006 f) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy006, fv_syn_cid] using (nb078_compact_fv_empty_0029 f)

theorem nb078_wpp_notmem_0510 : (nb078AlphaDummy000) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy000, fv_syn_cid] using (nb078_compact_fv_empty_0030)

theorem nb078_wpp_notmem_0511 (f : Var) : f ∉ ((synCid)).fv := by
  simpa only [fv_syn_cid] using (nb078_compact_fv_empty_0031 f)

theorem nb078_wpp_notmem_0512 : (nb078AlphaDummy004) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy004, fv_syn_cid] using (nb078_compact_fv_empty_0032)

theorem nb078_wpp_notmem_0513 (y : Var) : y ∉ ((synCid)).fv := by
  simpa only [fv_syn_cid] using (nb078_compact_fv_empty_0033 y)

theorem nb078_wpp_notmem_0514 : (nb078AlphaDummy003) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy003, fv_syn_cid] using (nb078_compact_fv_empty_0034)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
