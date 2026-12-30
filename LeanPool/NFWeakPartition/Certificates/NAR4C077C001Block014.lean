/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C077C001Block013

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C077C001Part040`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0026`. -/
@[expose]
noncomputable def nb077SplitAlpha0026 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
      [((nb077AlphaDummy189 F I), (nb077AlphaDummy190 x)),
        ((nb077AlphaDummy187 F I), (nb077AlphaDummy188 x)),
        ((nb077AlphaDummy141 F I), (nb077AlphaDummy144 x)),
        ((nb077AlphaDummy140 F I), (nb077AlphaDummy143 x)),
        ((nb077AlphaDummy139 F I), (nb077AlphaDummy142 x)),
        ((nb077AlphaDummy145 F I), (nb077AlphaDummy146 x)),
        ((nb077AlphaDummy061 F I), (nb077AlphaDummy064 x)),
        ((nb077AlphaDummy060 F I), (nb077AlphaDummy063 x)),
        ((nb077AlphaDummy059 F I), (nb077AlphaDummy062 x)),
        ((nb077AlphaDummy065 F I), (nb077AlphaDummy066 x)),
        ((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
        ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy189 F I))
          (Class.cab (nb077AlphaDummy183 F I)
            (synWrex (nb077AlphaDummy184 F I) (Class.cv (nb077AlphaDummy139 F I))
              (Wff.classEq (Class.cv (nb077AlphaDummy183 F I))
                (synCphi (Class.cv (nb077AlphaDummy184 F I))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy189 F I))
            (Class.cab (nb077AlphaDummy183 F I)
              (synWrex (nb077AlphaDummy184 F I) (Class.cv (nb077AlphaDummy139 F I))
                (Wff.classEq (Class.cv (nb077AlphaDummy183 F I))
                  (synCphi (Class.cv (nb077AlphaDummy184 F I)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy190 x))
          (Class.cab (nb077AlphaDummy185 x)
            (synWrex (nb077AlphaDummy186 x) (Class.cv (nb077AlphaDummy142 x))
              (Wff.classEq (Class.cv (nb077AlphaDummy185 x))
                (synCphi (Class.cv (nb077AlphaDummy186 x))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy190 x))
            (Class.cab (nb077AlphaDummy185 x)
              (synWrex (nb077AlphaDummy186 x) (Class.cv (nb077AlphaDummy142 x))
                (Wff.classEq (Class.cv (nb077AlphaDummy185 x))
                  (synCphi (Class.cv (nb077AlphaDummy186 x))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_139_ne_184 F I) (nb077_alphaDummy_142_ne_186 x) <|
      TAlphaVar.there (nb077_alphaDummy_139_ne_183 F I) (nb077_alphaDummy_142_ne_185 x) <|
      TAlphaVar.there (nb077_alphaDummy_139_ne_189 F I) (nb077_alphaDummy_142_ne_190 x) <|
      TAlphaVar.there (nb077_alphaDummy_139_ne_187 F I) (nb077_alphaDummy_142_ne_188 x) <|
      TAlphaVar.there
        (freshVar_injective (((synCmpt (nb077AlphaDummy000 F I) (synCvv) (synCplc (Class.cv
            (nb077AlphaDummy000 F I)) (synC1c)))).fv ∪ ((synC1st)).fv) (by decide))
        (freshVar_injective (((synCmpt x (synCvv) (synCplc (Class.cv x) (synC1c)))).fv ∪
            ((synC1st)).fv) (by decide)) <| TAlphaVar.there
        (freshVar_injective (((synCmpt (nb077AlphaDummy000 F I) (synCvv) (synCplc (Class.cv
            (nb077AlphaDummy000 F I)) (synC1c)))).fv ∪ ((synC1st)).fv) (by decide))
        (freshVar_injective (((synCmpt x (synCvv) (synCplc (Class.cv x) (synC1c)))).fv ∪
            ((synC1st)).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy139 F I))).fv ∪ ((Class.cv
            (nb077AlphaDummy141 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy142 x))).fv ∪ ((Class.cv (nb077AlphaDummy144
            x))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_184_ne_191 F I) (nb077_alphaDummy_186_ne_193 x) <|
      TAlphaVar.there (nb077_alphaDummy_184_ne_192 F I) (nb077_alphaDummy_186_ne_194 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy184 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy186 x))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_191_ne_198 F I) (nb077_alphaDummy_193_ne_201 x) <|
              TAlphaVar.there (nb077_alphaDummy_191_ne_197 F I) (nb077_alphaDummy_193_ne_200 x) <|
              TAlphaVar.there (nb077_alphaDummy_191_ne_195 F I) (nb077_alphaDummy_193_ne_196 x) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb077_alphaDummy_198_ne_205 F I)
                        (nb077_alphaDummy_201_ne_206 x) <| TAlphaVar.there
                        (nb077_alphaDummy_198_ne_203 F I) (nb077_alphaDummy_201_ne_204 x) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb077AlphaDummy191 F I))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb077AlphaDummy193 x))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb077_alphaDummy_199_ne_205 F I)
                    (nb077_alphaDummy_202_ne_206 x) <| TAlphaVar.there
                    (nb077_alphaDummy_199_ne_203 F I) (nb077_alphaDummy_202_ne_204 x) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy191 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy193 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy191 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy193 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_198_ne_209 F I) (nb077_alphaDummy_201_ne_210 x) <|
              TAlphaVar.there (nb077_alphaDummy_198_ne_207 F I) (nb077_alphaDummy_201_ne_208 x) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy191 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy193 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_199_ne_211 F I) (nb077_alphaDummy_202_ne_212 x) <|
          TAlphaVar.there (nb077_alphaDummy_199_ne_207 F I) (nb077_alphaDummy_202_ne_208 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_191_ne_195 F I) (nb077_alphaDummy_193_ne_196 x) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_191_ne_195 F I) (nb077_alphaDummy_193_ne_196 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_191_ne_195 F I) (nb077_alphaDummy_193_ne_196 x) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C077C001Part041`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0027`. -/
@[expose]
noncomputable def nb077SplitAlpha0027 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
      [((nb077AlphaDummy217 F I), (nb077AlphaDummy218 x)),
        ((nb077AlphaDummy215 F I), (nb077AlphaDummy216 x)),
        ((nb077AlphaDummy184 F I), (nb077AlphaDummy186 x)),
        ((nb077AlphaDummy183 F I), (nb077AlphaDummy185 x)),
        ((nb077AlphaDummy213 F I), (nb077AlphaDummy214 x)),
        ((nb077AlphaDummy187 F I), (nb077AlphaDummy188 x)),
        ((nb077AlphaDummy141 F I), (nb077AlphaDummy144 x)),
        ((nb077AlphaDummy140 F I), (nb077AlphaDummy143 x)),
        ((nb077AlphaDummy139 F I), (nb077AlphaDummy142 x)),
        ((nb077AlphaDummy145 F I), (nb077AlphaDummy146 x)),
        ((nb077AlphaDummy061 F I), (nb077AlphaDummy064 x)),
        ((nb077AlphaDummy060 F I), (nb077AlphaDummy063 x)),
        ((nb077AlphaDummy059 F I), (nb077AlphaDummy062 x)),
        ((nb077AlphaDummy065 F I), (nb077AlphaDummy066 x)),
        ((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
        ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy217 F I))
          (synCphi (Class.cv (nb077AlphaDummy184 F I)))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy217 F I))
            (synCphi (Class.cv (nb077AlphaDummy184 F I))))))
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy218 x))
          (synCphi (Class.cv (nb077AlphaDummy186 x)))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy218 x))
            (synCphi (Class.cv (nb077AlphaDummy186 x)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_184_ne_191 F I) (nb077_alphaDummy_186_ne_193 x) <|
      TAlphaVar.there (nb077_alphaDummy_184_ne_192 F I) (nb077_alphaDummy_186_ne_194 x) <|
      TAlphaVar.there (nb077_alphaDummy_184_ne_217 F I) (nb077_alphaDummy_186_ne_218 x) <|
      TAlphaVar.there (nb077_alphaDummy_184_ne_215 F I) (nb077_alphaDummy_186_ne_216 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy184 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy186 x))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_191_ne_198 F I) (nb077_alphaDummy_193_ne_201 x) <|
              TAlphaVar.there (nb077_alphaDummy_191_ne_197 F I) (nb077_alphaDummy_193_ne_200 x) <|
              TAlphaVar.there (nb077_alphaDummy_191_ne_195 F I) (nb077_alphaDummy_193_ne_196 x) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb077_alphaDummy_198_ne_205 F I)
                        (nb077_alphaDummy_201_ne_206 x) <| TAlphaVar.there
                        (nb077_alphaDummy_198_ne_203 F I) (nb077_alphaDummy_201_ne_204 x) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb077AlphaDummy191 F I))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb077AlphaDummy193 x))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb077_alphaDummy_199_ne_205 F I)
                    (nb077_alphaDummy_202_ne_206 x) <| TAlphaVar.there
                    (nb077_alphaDummy_199_ne_203 F I) (nb077_alphaDummy_202_ne_204 x) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy191 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy193 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy191 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy193 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_198_ne_209 F I) (nb077_alphaDummy_201_ne_210 x) <|
              TAlphaVar.there (nb077_alphaDummy_198_ne_207 F I) (nb077_alphaDummy_201_ne_208 x) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy191 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy193 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_199_ne_211 F I) (nb077_alphaDummy_202_ne_212 x) <|
          TAlphaVar.there (nb077_alphaDummy_199_ne_207 F I) (nb077_alphaDummy_202_ne_208 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_191_ne_195 F I) (nb077_alphaDummy_193_ne_196 x) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_191_ne_195 F I) (nb077_alphaDummy_193_ne_196 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_191_ne_195 F I) (nb077_alphaDummy_193_ne_196 x) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb077_compact_envfresh_0099 (x : Var) (F : Class) (I : Class) :
    TEnvFresh
      [((nb077AlphaDummy141 F I), (nb077AlphaDummy144 x)),
        ((nb077AlphaDummy140 F I), (nb077AlphaDummy143 x)),
        ((nb077AlphaDummy139 F I), (nb077AlphaDummy142 x)),
        ((nb077AlphaDummy145 F I), (nb077AlphaDummy146 x)),
        ((nb077AlphaDummy061 F I), (nb077AlphaDummy064 x)),
        ((nb077AlphaDummy060 F I), (nb077AlphaDummy063 x)),
        ((nb077AlphaDummy059 F I), (nb077AlphaDummy062 x)),
        ((nb077AlphaDummy065 F I), (nb077AlphaDummy066 x)),
        ((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
        ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      ((synC1st)).fv :=
  by
  exact
    (TEnvFresh.consFresh (nb077AlphaDummy141 F I) (nb077AlphaDummy144 x)
      (nb077_wpp_notmem_0556 F I) (nb077_wpp_notmem_0557 x)
      (TEnvFresh.consFresh (nb077AlphaDummy140 F I) (nb077AlphaDummy143 x)
        (nb077_wpp_notmem_0558 F I) (nb077_wpp_notmem_0559 x)
        (TEnvFresh.consFresh (nb077AlphaDummy139 F I) (nb077AlphaDummy142 x)
          (nb077_wpp_notmem_0560 F I) (nb077_wpp_notmem_0561 x)
          (TEnvFresh.consFresh (nb077AlphaDummy145 F I) (nb077AlphaDummy146 x)
            (nb077_wpp_notmem_0562 F I) (nb077_wpp_notmem_0563 x)
            (TEnvFresh.consFresh (nb077AlphaDummy061 F I) (nb077AlphaDummy064 x)
              (nb077_wpp_notmem_0564 F I) (nb077_wpp_notmem_0565 x)
              (TEnvFresh.consFresh (nb077AlphaDummy060 F I) (nb077AlphaDummy063 x)
                (nb077_wpp_notmem_0566 F I) (nb077_wpp_notmem_0567 x)
                (TEnvFresh.consFresh (nb077AlphaDummy059 F I) (nb077AlphaDummy062 x)
                  (nb077_wpp_notmem_0568 F I) (nb077_wpp_notmem_0569 x)
                  (TEnvFresh.consFresh (nb077AlphaDummy065 F I)
                    (nb077AlphaDummy066 x) (nb077_wpp_notmem_0570 F I)
                    (nb077_wpp_notmem_0571 x) (TEnvFresh.consFresh (nb077AlphaDummy057 F I)
                      (nb077AlphaDummy058 x F) (nb077_wpp_notmem_0572 F I)
                      (nb077_wpp_notmem_0573 x F)
                      (TEnvFresh.consFresh (nb077AlphaDummy055 F I)
                        (nb077AlphaDummy056 x F) (nb077_wpp_notmem_0574 F I)
                        (nb077_wpp_notmem_0575 x F)
                        (TEnvFresh.consFresh (nb077AlphaDummy016 F I)
                          (nb077AlphaDummy018 x F I) (nb077_wpp_notmem_0576 F I)
                          (nb077_wpp_notmem_0577 x F I)
                          (TEnvFresh.consFresh (nb077AlphaDummy015 F I)
                            (nb077AlphaDummy017 x F I) (nb077_wpp_notmem_0578 F I)
                            (nb077_wpp_notmem_0579 x F I)
                            (TEnvFresh.consFresh (nb077AlphaDummy001 F I)
                              (nb077AlphaDummy002 x F I) (nb077_wpp_notmem_0584 F I)
                              (nb077_wpp_notmem_0585 x F I)
                              (TEnvFresh.consFresh (nb077AlphaDummy004 F I)
                                (nb077AlphaDummy006 x F I) (nb077_wpp_notmem_0586 F I)
                                (nb077_wpp_notmem_0587 x F I)
                                (TEnvFresh.consFresh (nb077AlphaDummy003 F I)
                                  (nb077AlphaDummy005 x F I) (nb077_wpp_notmem_0588 F I)
                                  (nb077_wpp_notmem_0589 x F I)
                                  (TEnvFresh.nil ((synC1st)).fv))))))))))))))))

/-- Checked nominal proof certificate identified upstream as `nb077_wpp_refl_0099`. -/
@[expose]
noncomputable def nb077WppRefl0099 (x : Var) (F : Class) (I : Class) :
    TReflOn
      [((nb077AlphaDummy141 F I), (nb077AlphaDummy144 x)),
        ((nb077AlphaDummy140 F I), (nb077AlphaDummy143 x)),
        ((nb077AlphaDummy139 F I), (nb077AlphaDummy142 x)),
        ((nb077AlphaDummy145 F I), (nb077AlphaDummy146 x)),
        ((nb077AlphaDummy061 F I), (nb077AlphaDummy064 x)),
        ((nb077AlphaDummy060 F I), (nb077AlphaDummy063 x)),
        ((nb077AlphaDummy059 F I), (nb077AlphaDummy062 x)),
        ((nb077AlphaDummy065 F I), (nb077AlphaDummy066 x)),
        ((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
        ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      ((synC1st)).fv :=
  TEnvFresh.reflOn (nb077_compact_envfresh_0099 x F I)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
