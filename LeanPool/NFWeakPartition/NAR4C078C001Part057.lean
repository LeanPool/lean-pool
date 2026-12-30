/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block017

/-! NF weak partition development: NAR4C078C001Part057. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0026`. -/
@[expose]
noncomputable def nb078SplitAlpha0026 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy163), (nb078AlphaDummy164 f)),
        ((nb078AlphaDummy132), (nb078AlphaDummy134 f)),
        ((nb078AlphaDummy131), (nb078AlphaDummy133 f)),
        ((nb078AlphaDummy161), (nb078AlphaDummy162 f)),
        ((nb078AlphaDummy135), (nb078AlphaDummy136 f)),
        ((nb078AlphaDummy090), (nb078AlphaDummy092 f)),
        ((nb078AlphaDummy089), (nb078AlphaDummy091 f)),
        ((nb078AlphaDummy093), (nb078AlphaDummy094 f)),
        ((nb078AlphaDummy204), (nb078AlphaDummy206 f)),
        ((nb078AlphaDummy203), (nb078AlphaDummy205 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy163))
          (synCcompl (synCphi (Class.cv (nb078AlphaDummy132))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy163)) (synCcompl (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy164 f))
          (synCcompl (synCphi (Class.cv (nb078AlphaDummy134 f))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy164 f))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_132_ne_139 (nb078_alphaDummy_134_ne_141 f) <|
          TAlphaVar.there nb078_alphaDummy_132_ne_140 (nb078_alphaDummy_134_ne_142 f) <|
          TAlphaVar.there nb078_alphaDummy_132_ne_165 (nb078_alphaDummy_134_ne_166 f) <|
          TAlphaVar.there nb078_alphaDummy_132_ne_163 (nb078_alphaDummy_134_ne_164 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy132))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy134 f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_139_ne_146 (nb078_alphaDummy_141_ne_149 f) <|
                  TAlphaVar.there nb078_alphaDummy_139_ne_145 (nb078_alphaDummy_141_ne_148 f) <|
                  TAlphaVar.there nb078_alphaDummy_139_ne_143 (nb078_alphaDummy_141_ne_144 f) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_146_ne_153
                            (nb078_alphaDummy_149_ne_154 f) <| TAlphaVar.there
                            nb078_alphaDummy_146_ne_151 (nb078_alphaDummy_149_ne_152 f) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy139))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy141 f))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_147_ne_153 (nb078_alphaDummy_150_ne_154 f) <|
                      TAlphaVar.there nb078_alphaDummy_147_ne_151 (nb078_alphaDummy_150_ne_152 f) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy139))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy139))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_146_ne_157 (nb078_alphaDummy_149_ne_158 f) <|
                  TAlphaVar.there nb078_alphaDummy_146_ne_155 (nb078_alphaDummy_149_ne_156 f) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy139))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_147_ne_159 (nb078_alphaDummy_150_ne_160 f) <|
              TAlphaVar.there nb078_alphaDummy_147_ne_155 (nb078_alphaDummy_150_ne_156 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_139_ne_143 (nb078_alphaDummy_141_ne_144 f) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_139_ne_143 (nb078_alphaDummy_141_ne_144 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_139_ne_143 (nb078_alphaDummy_141_ne_144 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb078_alphaDummy_000_ne_204 : nb078AlphaDummy000 ≠ nb078AlphaDummy204 := by
  unfold nb078AlphaDummy204
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0248 1)

theorem nb078_alphaDummy_f_ne_206 (f : Var) : f ≠ (nb078AlphaDummy206 f) := by
  unfold nb078AlphaDummy206
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0249 f) 1)

theorem nb078_alphaDummy_000_ne_203 : nb078AlphaDummy000 ≠ nb078AlphaDummy203 := by
  unfold nb078AlphaDummy203
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0248 0)

theorem nb078_alphaDummy_f_ne_205 (f : Var) : f ≠ (nb078AlphaDummy205 f) := by
  unfold nb078AlphaDummy205
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0249 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0027`. -/
@[expose]
noncomputable def nb078SplitAlpha0027 (x : Var) (y : Var) (f : Var) (dv_f_y : f ≠ y) :
    TAlphaWff
      [((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (synWfun (Class.cv (nb078AlphaDummy000))) (Wff.neg
          (Wff.classEq (synCdm (Class.cv (nb078AlphaDummy000)))
            (Class.cv (nb078AlphaDummy004)))))
      (Wff.imp (synWfun (Class.cv f))
        (Wff.neg (Wff.classEq (synCdm (Class.cv f)) (Class.cv y)))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex (TAlphaWff.ex (TAlphaWff.neg (nb078SplitAlpha0010 x y f)))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfReflOn _ (synCid) (nb078WppRefl0035 x y f)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_010_ne_015)
                (Ne.symm (nb078_alphaDummy_013_ne_016 f)) <| TAlphaVar.there
                (Ne.symm nb078_alphaDummy_009_ne_015) (Ne.symm (nb078_alphaDummy_012_ne_016 f)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0011 x y f))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex (TAlphaWff.neg (nb078SplitAlpha0012 x y f))) <| TAlphaWff.ex <|
      TAlphaWff.conj
        (TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0013 x y f))) <|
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
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab (nb078SplitAlpha0014 x y f)) <| TAlphaClass.cab <| TAlphaWff.ex <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_090_ne_093)
                    (Ne.symm (nb078_alphaDummy_092_ne_094 f)) <| TAlphaVar.there
                    (Ne.symm nb078_alphaDummy_089_ne_093)
                    (Ne.symm (nb078_alphaDummy_091_ne_094 f)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0015 x y f))) <|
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
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0016 x y f))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
                (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0017 x y f))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_089_ne_132 (nb078_alphaDummy_091_ne_134 f) <|
                  TAlphaVar.there nb078_alphaDummy_089_ne_131 (nb078_alphaDummy_091_ne_133 f) <|
                  TAlphaVar.there nb078_alphaDummy_089_ne_161 (nb078_alphaDummy_091_ne_162 f) <|
                  TAlphaVar.there nb078_alphaDummy_089_ne_135 (nb078_alphaDummy_091_ne_136 f) <|
                  TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0018 x y f))) <|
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
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0019 x y f))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_010_ne_168 (nb078_alphaDummy_013_ne_170 f) <|
              TAlphaVar.there nb078_alphaDummy_010_ne_167 (nb078_alphaDummy_013_ne_169 f) <|
              TAlphaVar.there nb078_alphaDummy_010_ne_197 (nb078_alphaDummy_013_ne_198 f) <|
              TAlphaVar.there nb078_alphaDummy_010_ne_171 (nb078_alphaDummy_013_ne_172 f) <|
              TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab (nb078SplitAlpha0020 x y f)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_000_ne_011 (nb078_alphaDummy_f_ne_014 f) <|
      TAlphaVar.there nb078_alphaDummy_000_ne_010 (nb078_alphaDummy_f_ne_013 f) <|
      TAlphaVar.there nb078_alphaDummy_000_ne_009 (nb078_alphaDummy_f_ne_012 f) <|
      TAlphaVar.there nb078_alphaDummy_000_ne_015 (nb078_alphaDummy_f_ne_016 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
        (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0022 x y f)))) <|
      TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_090_ne_093)
                (Ne.symm (nb078_alphaDummy_092_ne_094 f)) <| TAlphaVar.there
                (Ne.symm nb078_alphaDummy_089_ne_093) (Ne.symm (nb078_alphaDummy_091_ne_094 f)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0023 x y f))) <|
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
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0024 x y f))) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0025 x y f))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_089_ne_132 (nb078_alphaDummy_091_ne_134 f) <|
              TAlphaVar.there nb078_alphaDummy_089_ne_131 (nb078_alphaDummy_091_ne_133 f) <|
              TAlphaVar.there nb078_alphaDummy_089_ne_161 (nb078_alphaDummy_091_ne_162 f) <|
              TAlphaVar.there nb078_alphaDummy_089_ne_135 (nb078_alphaDummy_091_ne_136 f) <|
              TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0026 x y f))) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_000_ne_090 (nb078_alphaDummy_f_ne_092 f) <|
      TAlphaVar.there nb078_alphaDummy_000_ne_089 (nb078_alphaDummy_f_ne_091 f) <|
      TAlphaVar.there nb078_alphaDummy_000_ne_093 (nb078_alphaDummy_f_ne_094 f) <|
      TAlphaVar.there nb078_alphaDummy_000_ne_204 (nb078_alphaDummy_f_ne_206 f) <|
      TAlphaVar.there nb078_alphaDummy_000_ne_203 (nb078_alphaDummy_f_ne_205 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cv <|
  TAlphaVar.there (freshVar_injective _ (by decide)) (Ne.symm dv_f_y) (TAlphaVar.here _ _ _)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
