/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C090C001Block013

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C090C001Part045`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0021`. -/
@[expose]
noncomputable def nb090SplitAlpha0021 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy239 A), (nb090AlphaDummy240 h)),
        ((nb090AlphaDummy208 A), (nb090AlphaDummy210 h)),
        ((nb090AlphaDummy207 A), (nb090AlphaDummy209 h)),
        ((nb090AlphaDummy237 A), (nb090AlphaDummy238 h)),
        ((nb090AlphaDummy211 A), (nb090AlphaDummy212 h)),
        ((nb090AlphaDummy051 A), (nb090AlphaDummy054 h)),
        ((nb090AlphaDummy050 A), (nb090AlphaDummy053 h)),
        ((nb090AlphaDummy049 A), (nb090AlphaDummy052 h)),
        ((nb090AlphaDummy055 A), (nb090AlphaDummy056 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy239 A))
          (synCcompl (synCphi (Class.cv (nb090AlphaDummy208 A))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy239 A)) (synCcompl (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy240 h))
          (synCcompl (synCphi (Class.cv (nb090AlphaDummy210 h))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy240 h))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_208_ne_215 A) (nb090_alphaDummy_210_ne_217 h) <|
          TAlphaVar.there (nb090_alphaDummy_208_ne_216 A) (nb090_alphaDummy_210_ne_218 h) <|
          TAlphaVar.there (nb090_alphaDummy_208_ne_241 A) (nb090_alphaDummy_210_ne_242 h) <|
          TAlphaVar.there (nb090_alphaDummy_208_ne_239 A) (nb090_alphaDummy_210_ne_240 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy208 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy210 h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_215_ne_222 A) (nb090_alphaDummy_217_ne_225 h) <|
                  TAlphaVar.there (nb090_alphaDummy_215_ne_221 A) (nb090_alphaDummy_217_ne_224 h) <|
                  TAlphaVar.there (nb090_alphaDummy_215_ne_219 A) (nb090_alphaDummy_217_ne_220 h) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_222_ne_229 A)
                            (nb090_alphaDummy_225_ne_230 h) <| TAlphaVar.there
                            (nb090_alphaDummy_222_ne_227 A) (nb090_alphaDummy_225_ne_228 h) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb090AlphaDummy215 A))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb090AlphaDummy217 h))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_223_ne_229 A)
                        (nb090_alphaDummy_226_ne_230 h) <| TAlphaVar.there
                        (nb090_alphaDummy_223_ne_227 A) (nb090_alphaDummy_226_ne_228 h) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy215 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb090AlphaDummy217 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy215 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb090AlphaDummy217 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_222_ne_233 A) (nb090_alphaDummy_225_ne_234 h) <|
                  TAlphaVar.there (nb090_alphaDummy_222_ne_231 A) (nb090_alphaDummy_225_ne_232 h) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy215 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb090AlphaDummy217 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_223_ne_235 A) (nb090_alphaDummy_226_ne_236 h) <|
              TAlphaVar.there (nb090_alphaDummy_223_ne_231 A) (nb090_alphaDummy_226_ne_232 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_215_ne_219 A) (nb090_alphaDummy_217_ne_220 h) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_215_ne_219 A) (nb090_alphaDummy_217_ne_220 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_215_ne_219 A) (nb090_alphaDummy_217_ne_220 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0022`. -/
@[expose]
noncomputable def nb090SplitAlpha0022 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.classEq (synCin (synCcom (Class.cv (nb090AlphaDummy000 A))
            (synCcnv (Class.cv (nb090AlphaDummy000 A)))) (synCid))
        (synCcom (Class.cv (nb090AlphaDummy000 A))
          (synCcnv (Class.cv (nb090AlphaDummy000 A)))))
      (Wff.classEq (synCin (synCcom (Class.cv h) (synCcnv (Class.cv h))) (synCid))
        (synCcom (Class.cv h) (synCcnv (Class.cv h)))) :=
  TAlphaWff.classEq
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex (TAlphaWff.ex (TAlphaWff.neg (nb090SplitAlpha0011 v u A h)))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfReflOn
        ([((nb090AlphaDummy047 A), (nb090AlphaDummy048 h)), ((nb090AlphaDummy045 A),
            (nb090AlphaDummy046 h)), ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
            ((nb090AlphaDummy001 A), u), ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))])
        (synCid) (nb090WppRefl0043 v u A h)) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb090_alphaDummy_050_ne_055 A))
            (Ne.symm (nb090_alphaDummy_053_ne_056 h)) <| TAlphaVar.there
            (Ne.symm (nb090_alphaDummy_049_ne_055 A)) (Ne.symm (nb090_alphaDummy_052_ne_056 h)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0012 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_050_ne_058 A) (nb090_alphaDummy_053_ne_060 h) <|
          TAlphaVar.there (nb090_alphaDummy_050_ne_057 A) (nb090_alphaDummy_053_ne_059 h) <|
          TAlphaVar.there (nb090_alphaDummy_050_ne_087 A) (nb090_alphaDummy_053_ne_088 h) <|
          TAlphaVar.there (nb090_alphaDummy_050_ne_061 A) (nb090_alphaDummy_053_ne_062 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy049 A))).fv ∪ ((Class.cv
                (nb090AlphaDummy050 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy052 h))).fv ∪ ((Class.cv
                (nb090AlphaDummy053 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab (nb090SplitAlpha0013 v u A h)) <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0014 v u A h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_051_ne_094 A) (nb090_alphaDummy_054_ne_096 h) <|
              TAlphaVar.there (nb090_alphaDummy_051_ne_093 A) (nb090_alphaDummy_054_ne_095 h) <|
              TAlphaVar.there (nb090_alphaDummy_051_ne_123 A) (nb090_alphaDummy_054_ne_124 h) <|
              TAlphaVar.there (nb090_alphaDummy_051_ne_097 A) (nb090_alphaDummy_054_ne_098 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy049 A))).fv ∪ ((Class.cv
                    (nb090AlphaDummy051 A))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy052 h))).fv ∪ ((Class.cv
                    (nb090AlphaDummy054 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0015 v u A h)))) <|
      TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb090_alphaDummy_130_ne_133 A))
                (Ne.symm (nb090_alphaDummy_132_ne_134 h)) <| TAlphaVar.there
                (Ne.symm (nb090_alphaDummy_129_ne_133 A))
                (Ne.symm (nb090_alphaDummy_131_ne_134 h)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0016 v u A h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_130_ne_136 A) (nb090_alphaDummy_132_ne_138 h) <|
              TAlphaVar.there (nb090_alphaDummy_130_ne_135 A) (nb090_alphaDummy_132_ne_137 h) <|
              TAlphaVar.there (nb090_alphaDummy_130_ne_165 A) (nb090_alphaDummy_132_ne_166 h) <|
              TAlphaVar.there (nb090_alphaDummy_130_ne_139 A) (nb090_alphaDummy_132_ne_140 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy129 A))).fv ∪ ((Class.cv
                    (nb090AlphaDummy130 A))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy131 h))).fv ∪ ((Class.cv
                    (nb090AlphaDummy132 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0017 v u A h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0018 v u A h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_129_ne_172 A) (nb090_alphaDummy_131_ne_174 h) <|
              TAlphaVar.there (nb090_alphaDummy_129_ne_171 A) (nb090_alphaDummy_131_ne_173 h) <|
              TAlphaVar.there (nb090_alphaDummy_129_ne_201 A) (nb090_alphaDummy_131_ne_202 h) <|
              TAlphaVar.there (nb090_alphaDummy_129_ne_175 A) (nb090_alphaDummy_131_ne_176 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy000 A))).fv) (by decide))
                (freshVar_injective (((Class.cv h)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy130 A))).fv ∪ ((Class.cv
                    (nb090AlphaDummy129 A))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy132 h))).fv ∪ ((Class.cv
                    (nb090AlphaDummy131 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0019 v u A h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_000_ne_130 A) (nb090_alphaDummy_h_ne_132 h) <|
      TAlphaVar.there (nb090_alphaDummy_000_ne_129 A) (nb090_alphaDummy_h_ne_131 h) <|
      TAlphaVar.there (nb090_alphaDummy_000_ne_133 A) (nb090_alphaDummy_h_ne_134 h) <|
      TAlphaVar.there (nb090_alphaDummy_000_ne_051 A) (nb090_alphaDummy_h_ne_054 h) <|
      TAlphaVar.there (nb090_alphaDummy_000_ne_050 A) (nb090_alphaDummy_h_ne_053 h) <|
      TAlphaVar.there (nb090_alphaDummy_000_ne_049 A) (nb090_alphaDummy_h_ne_052 h) <|
      TAlphaVar.there (nb090_alphaDummy_000_ne_055 A) (nb090_alphaDummy_h_ne_056 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0020 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_050_ne_208 A) (nb090_alphaDummy_053_ne_210 h) <|
          TAlphaVar.there (nb090_alphaDummy_050_ne_207 A) (nb090_alphaDummy_053_ne_209 h) <|
          TAlphaVar.there (nb090_alphaDummy_050_ne_237 A) (nb090_alphaDummy_053_ne_238 h) <|
          TAlphaVar.there (nb090_alphaDummy_050_ne_211 A) (nb090_alphaDummy_053_ne_212 h) <|
          TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy000 A))).fv ∪ ((synCcnv (Class.cv
                (nb090AlphaDummy000 A)))).fv) (by decide))
            (freshVar_injective (((Class.cv h)).fv ∪ ((synCcnv (Class.cv h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy051 A))).fv ∪ ((Class.cv
                (nb090AlphaDummy050 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy054 h))).fv ∪ ((Class.cv
                (nb090AlphaDummy053 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0021 v u A h)))) <|
  TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_000_ne_051 A) (nb090_alphaDummy_h_ne_054 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_050 A) (nb090_alphaDummy_h_ne_053 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_049 A) (nb090_alphaDummy_h_ne_052 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_055 A) (nb090_alphaDummy_h_ne_056 h) <|
  TAlphaVar.here _ _ _


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part046`. -/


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

theorem nb090_alphaDummy_244_ne_248 (A : Class) :
    (nb090AlphaDummy244 A) ≠ (nb090AlphaDummy248 A) := by
  unfold nb090AlphaDummy248
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0252 A) 1)

theorem nb090_alphaDummy_246_ne_250 (h : Var) :
    (nb090AlphaDummy246 h) ≠ (nb090AlphaDummy250 h) := by
  unfold nb090AlphaDummy250
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0254 h) 1)

theorem nb090_alphaDummy_244_ne_247 (A : Class) :
    (nb090AlphaDummy244 A) ≠ (nb090AlphaDummy247 A) := by
  unfold nb090AlphaDummy247
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0252 A) 0)

theorem nb090_alphaDummy_246_ne_249 (h : Var) :
    (nb090AlphaDummy246 h) ≠ (nb090AlphaDummy249 h) := by
  unfold nb090AlphaDummy249
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0254 h) 0)

theorem nb090_alphaDummy_244_ne_253 (A : Class) :
    (nb090AlphaDummy244 A) ≠ (nb090AlphaDummy253 A) := by
  unfold nb090AlphaDummy253
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0256 A) 0)

theorem nb090_alphaDummy_246_ne_254 (h : Var) :
    (nb090AlphaDummy246 h) ≠ (nb090AlphaDummy254 h) := by
  unfold nb090AlphaDummy254
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0257 h) 0)

theorem nb090_alphaDummy_244_ne_251 (A : Class) :
    (nb090AlphaDummy244 A) ≠ (nb090AlphaDummy251 A) := by
  unfold nb090AlphaDummy251
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0253 A) 0)

theorem nb090_alphaDummy_246_ne_252 (h : Var) :
    (nb090AlphaDummy246 h) ≠ (nb090AlphaDummy252 h) := by
  unfold nb090AlphaDummy252
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0255 h) 0)

theorem nb090_alphaDummy_248_ne_255 (A : Class) :
    (nb090AlphaDummy248 A) ≠ (nb090AlphaDummy255 A) := by
  unfold nb090AlphaDummy255
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0258 A) 0)

theorem nb090_alphaDummy_250_ne_257 (h : Var) :
    (nb090AlphaDummy250 h) ≠ (nb090AlphaDummy257 h) := by
  unfold nb090AlphaDummy257
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0259 h) 0)

theorem nb090_alphaDummy_248_ne_256 (A : Class) :
    (nb090AlphaDummy248 A) ≠ (nb090AlphaDummy256 A) := by
  unfold nb090AlphaDummy256
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0258 A) 1)

theorem nb090_alphaDummy_250_ne_258 (h : Var) :
    (nb090AlphaDummy250 h) ≠ (nb090AlphaDummy258 h) := by
  unfold nb090AlphaDummy258
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0259 h) 1)

theorem nb090_alphaDummy_255_ne_262 (A : Class) :
    (nb090AlphaDummy255 A) ≠ (nb090AlphaDummy262 A) := by
  unfold nb090AlphaDummy262
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0262 A) 1)

theorem nb090_alphaDummy_257_ne_265 (h : Var) :
    (nb090AlphaDummy257 h) ≠ (nb090AlphaDummy265 h) := by
  unfold nb090AlphaDummy265
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0263 h) 1)

theorem nb090_alphaDummy_255_ne_261 (A : Class) :
    (nb090AlphaDummy255 A) ≠ (nb090AlphaDummy261 A) := by
  unfold nb090AlphaDummy261
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0262 A) 0)

theorem nb090_alphaDummy_257_ne_264 (h : Var) :
    (nb090AlphaDummy257 h) ≠ (nb090AlphaDummy264 h) := by
  unfold nb090AlphaDummy264
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0263 h) 0)

theorem nb090_alphaDummy_255_ne_259 (A : Class) :
    (nb090AlphaDummy255 A) ≠ (nb090AlphaDummy259 A) := by
  unfold nb090AlphaDummy259
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0260 A) 0)

theorem nb090_alphaDummy_257_ne_260 (h : Var) :
    (nb090AlphaDummy257 h) ≠ (nb090AlphaDummy260 h) := by
  unfold nb090AlphaDummy260
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0261 h) 0)

theorem nb090_alphaDummy_262_ne_269 (A : Class) :
    (nb090AlphaDummy262 A) ≠ (nb090AlphaDummy269 A) := by
  unfold nb090AlphaDummy269
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0266 A) 0)

theorem nb090_alphaDummy_265_ne_270 (h : Var) :
    (nb090AlphaDummy265 h) ≠ (nb090AlphaDummy270 h) := by
  unfold nb090AlphaDummy270
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0267 h) 0)

theorem nb090_alphaDummy_262_ne_267 (A : Class) :
    (nb090AlphaDummy262 A) ≠ (nb090AlphaDummy267 A) := by
  unfold nb090AlphaDummy267
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0264 A) 0)

theorem nb090_alphaDummy_265_ne_268 (h : Var) :
    (nb090AlphaDummy265 h) ≠ (nb090AlphaDummy268 h) := by
  unfold nb090AlphaDummy268
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0265 h) 0)

theorem nb090_alphaDummy_263_ne_269 (A : Class) :
    (nb090AlphaDummy263 A) ≠ (nb090AlphaDummy269 A) := by
  unfold nb090AlphaDummy269
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0270 A) 0)

theorem nb090_alphaDummy_266_ne_270 (h : Var) :
    (nb090AlphaDummy266 h) ≠ (nb090AlphaDummy270 h) := by
  unfold nb090AlphaDummy270
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0271 h) 0)

theorem nb090_alphaDummy_263_ne_267 (A : Class) :
    (nb090AlphaDummy263 A) ≠ (nb090AlphaDummy267 A) := by
  unfold nb090AlphaDummy267
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0268 A) 0)

theorem nb090_alphaDummy_266_ne_268 (h : Var) :
    (nb090AlphaDummy266 h) ≠ (nb090AlphaDummy268 h) := by
  unfold nb090AlphaDummy268
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0269 h) 0)

theorem nb090_alphaDummy_262_ne_273 (A : Class) :
    (nb090AlphaDummy262 A) ≠ (nb090AlphaDummy273 A) := by
  unfold nb090AlphaDummy273
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0274 A) 0)

theorem nb090_alphaDummy_265_ne_274 (h : Var) :
    (nb090AlphaDummy265 h) ≠ (nb090AlphaDummy274 h) := by
  unfold nb090AlphaDummy274
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0275 h) 0)

theorem nb090_alphaDummy_262_ne_271 (A : Class) :
    (nb090AlphaDummy262 A) ≠ (nb090AlphaDummy271 A) := by
  unfold nb090AlphaDummy271
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0272 A) 0)

theorem nb090_alphaDummy_265_ne_272 (h : Var) :
    (nb090AlphaDummy265 h) ≠ (nb090AlphaDummy272 h) := by
  unfold nb090AlphaDummy272
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0273 h) 0)

theorem nb090_alphaDummy_263_ne_275 (A : Class) :
    (nb090AlphaDummy263 A) ≠ (nb090AlphaDummy275 A) := by
  unfold nb090AlphaDummy275
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0278 A) 0)

theorem nb090_alphaDummy_266_ne_276 (h : Var) :
    (nb090AlphaDummy266 h) ≠ (nb090AlphaDummy276 h) := by
  unfold nb090AlphaDummy276
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0279 h) 0)

theorem nb090_alphaDummy_263_ne_271 (A : Class) :
    (nb090AlphaDummy263 A) ≠ (nb090AlphaDummy271 A) := by
  unfold nb090AlphaDummy271
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0276 A) 0)

theorem nb090_alphaDummy_266_ne_272 (h : Var) :
    (nb090AlphaDummy266 h) ≠ (nb090AlphaDummy272 h) := by
  unfold nb090AlphaDummy272
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0277 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0023`. -/
@[expose]
noncomputable def nb090SplitAlpha0023 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy251 A), (nb090AlphaDummy252 h)),
        ((nb090AlphaDummy244 A), (nb090AlphaDummy246 h)),
        ((nb090AlphaDummy243 A), (nb090AlphaDummy245 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.classMem (Class.cv (nb090AlphaDummy251 A)) (synCcompl
          (Class.cab (nb090AlphaDummy247 A)
            (synWrex (nb090AlphaDummy248 A) (Class.cv (nb090AlphaDummy244 A))
              (Wff.classEq (Class.cv (nb090AlphaDummy247 A))
                (synCphi (Class.cv (nb090AlphaDummy248 A))))))))
      (Wff.classMem (Class.cv (nb090AlphaDummy252 h)) (synCcompl
          (Class.cab (nb090AlphaDummy249 h)
            (synWrex (nb090AlphaDummy250 h) (Class.cv (nb090AlphaDummy246 h))
              (Wff.classEq (Class.cv (nb090AlphaDummy249 h))
                (synCphi (Class.cv (nb090AlphaDummy250 h)))))))) :=
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_244_ne_248 A) (nb090_alphaDummy_246_ne_250 h) <|
      TAlphaVar.there (nb090_alphaDummy_244_ne_247 A) (nb090_alphaDummy_246_ne_249 h) <|
      TAlphaVar.there (nb090_alphaDummy_244_ne_253 A) (nb090_alphaDummy_246_ne_254 h) <|
      TAlphaVar.there (nb090_alphaDummy_244_ne_251 A) (nb090_alphaDummy_246_ne_252 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy244 A))).fv ∪ ((Class.cv (nb090AlphaDummy243
            A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy246 h))).fv ∪ ((Class.cv (nb090AlphaDummy245
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_248_ne_255 A) (nb090_alphaDummy_250_ne_257 h) <|
      TAlphaVar.there (nb090_alphaDummy_248_ne_256 A) (nb090_alphaDummy_250_ne_258 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy248 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy250 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_255_ne_262 A) (nb090_alphaDummy_257_ne_265 h) <|
              TAlphaVar.there (nb090_alphaDummy_255_ne_261 A) (nb090_alphaDummy_257_ne_264 h) <|
              TAlphaVar.there (nb090_alphaDummy_255_ne_259 A) (nb090_alphaDummy_257_ne_260 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_262_ne_269 A)
                        (nb090_alphaDummy_265_ne_270 h) <| TAlphaVar.there
                        (nb090_alphaDummy_262_ne_267 A) (nb090_alphaDummy_265_ne_268 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy255 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy257 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_263_ne_269 A) (nb090_alphaDummy_266_ne_270 h) <|
                  TAlphaVar.there (nb090_alphaDummy_263_ne_267 A) (nb090_alphaDummy_266_ne_268 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy255 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy257 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy255 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy257 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_262_ne_273 A) (nb090_alphaDummy_265_ne_274 h) <|
              TAlphaVar.there (nb090_alphaDummy_262_ne_271 A) (nb090_alphaDummy_265_ne_272 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy255 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy257 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_263_ne_275 A) (nb090_alphaDummy_266_ne_276 h) <|
          TAlphaVar.there (nb090_alphaDummy_263_ne_271 A) (nb090_alphaDummy_266_ne_272 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_255_ne_259 A) (nb090_alphaDummy_257_ne_260 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_255_ne_259 A) (nb090_alphaDummy_257_ne_260 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_255_ne_259 A) (nb090_alphaDummy_257_ne_260 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
