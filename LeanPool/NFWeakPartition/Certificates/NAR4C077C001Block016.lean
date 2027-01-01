/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C077C001Block015

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C077C001Part045`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0031`. -/
@[expose]
noncomputable def nb077SplitAlpha0031 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
      [((nb077AlphaDummy293 F I), (nb077AlphaDummy294 x)),
        ((nb077AlphaDummy291 F I), (nb077AlphaDummy292 x)),
        ((nb077AlphaDummy260 F I), (nb077AlphaDummy262 x)),
        ((nb077AlphaDummy259 F I), (nb077AlphaDummy261 x)),
        ((nb077AlphaDummy289 F I), (nb077AlphaDummy290 x)),
        ((nb077AlphaDummy263 F I), (nb077AlphaDummy264 x)),
        ((nb077AlphaDummy255 F I), (nb077AlphaDummy256 x)),
        ((nb077AlphaDummy000 F I), x),
        ((nb077AlphaDummy257 F I), (nb077AlphaDummy258 x)),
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
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy293 F I))
          (synCphi (Class.cv (nb077AlphaDummy260 F I)))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy293 F I))
            (synCphi (Class.cv (nb077AlphaDummy260 F I))))))
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy294 x))
          (synCphi (Class.cv (nb077AlphaDummy262 x)))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy294 x))
            (synCphi (Class.cv (nb077AlphaDummy262 x)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_260_ne_267 F I) (nb077_alphaDummy_262_ne_269 x) <|
      TAlphaVar.there (nb077_alphaDummy_260_ne_268 F I) (nb077_alphaDummy_262_ne_270 x) <|
      TAlphaVar.there (nb077_alphaDummy_260_ne_293 F I) (nb077_alphaDummy_262_ne_294 x) <|
      TAlphaVar.there (nb077_alphaDummy_260_ne_291 F I) (nb077_alphaDummy_262_ne_292 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy260 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy262 x))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_267_ne_274 F I) (nb077_alphaDummy_269_ne_277 x) <|
              TAlphaVar.there (nb077_alphaDummy_267_ne_273 F I) (nb077_alphaDummy_269_ne_276 x) <|
              TAlphaVar.there (nb077_alphaDummy_267_ne_271 F I) (nb077_alphaDummy_269_ne_272 x) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb077_alphaDummy_274_ne_281 F I)
                        (nb077_alphaDummy_277_ne_282 x) <| TAlphaVar.there
                        (nb077_alphaDummy_274_ne_279 F I) (nb077_alphaDummy_277_ne_280 x) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb077AlphaDummy267 F I))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb077AlphaDummy269 x))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb077_alphaDummy_275_ne_281 F I)
                    (nb077_alphaDummy_278_ne_282 x) <| TAlphaVar.there
                    (nb077_alphaDummy_275_ne_279 F I) (nb077_alphaDummy_278_ne_280 x) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy267 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy269 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy267 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy269 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_274_ne_285 F I) (nb077_alphaDummy_277_ne_286 x) <|
              TAlphaVar.there (nb077_alphaDummy_274_ne_283 F I) (nb077_alphaDummy_277_ne_284 x) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy267 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy269 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_275_ne_287 F I) (nb077_alphaDummy_278_ne_288 x) <|
          TAlphaVar.there (nb077_alphaDummy_275_ne_283 F I) (nb077_alphaDummy_278_ne_284 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_267_ne_271 F I) (nb077_alphaDummy_269_ne_272 x) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_267_ne_271 F I) (nb077_alphaDummy_269_ne_272 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_267_ne_271 F I) (nb077_alphaDummy_269_ne_272 x) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C077C001Part046`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0032`. -/
@[expose]
noncomputable def nb077SplitAlpha0032 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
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
      (Wff.imp (synWbr (Class.cv (nb077AlphaDummy139 F I)) (synC1st)
          (Class.cv (nb077AlphaDummy141 F I))) (Wff.neg
          (synWbr (Class.cv (nb077AlphaDummy141 F I))
            (synCmpt (nb077AlphaDummy000 F I) (synCvv)
              (synCplc (Class.cv (nb077AlphaDummy000 F I)) (synC1c)))
            (Class.cv (nb077AlphaDummy140 F I)))))
      (Wff.imp (synWbr (Class.cv (nb077AlphaDummy142 x)) (synC1st)
          (Class.cv (nb077AlphaDummy144 x))) (Wff.neg
          (synWbr (Class.cv (nb077AlphaDummy144 x))
            (synCmpt x (synCvv) (synCplc (Class.cv x) (synC1c)))
            (Class.cv (nb077AlphaDummy143 x))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0026 x F I))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_141_ne_184 F I) (nb077_alphaDummy_144_ne_186 x) <|
              TAlphaVar.there (nb077_alphaDummy_141_ne_183 F I) (nb077_alphaDummy_144_ne_185 x) <|
              TAlphaVar.there (nb077_alphaDummy_141_ne_213 F I) (nb077_alphaDummy_144_ne_214 x) <|
              TAlphaVar.there (nb077_alphaDummy_141_ne_187 F I) (nb077_alphaDummy_144_ne_188 x) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy139 F I))).fv ∪ ((Class.cv
                    (nb077AlphaDummy141 F I))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy142 x))).fv ∪ ((Class.cv
                    (nb077AlphaDummy144 x))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0027 x F I))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <|
      TAlphaClass.reflOfReflOn
        ([((nb077AlphaDummy141 F I), (nb077AlphaDummy144 x)), ((nb077AlphaDummy140 F I),
            (nb077AlphaDummy143 x)), ((nb077AlphaDummy139 F I), (nb077AlphaDummy142 x)),
            ((nb077AlphaDummy145 F I), (nb077AlphaDummy146 x)), ((nb077AlphaDummy061 F I),
            (nb077AlphaDummy064 x)), ((nb077AlphaDummy060 F I), (nb077AlphaDummy063 x)),
            ((nb077AlphaDummy059 F I), (nb077AlphaDummy062 x)), ((nb077AlphaDummy065 F I),
            (nb077AlphaDummy066 x)), ((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
            ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)), ((nb077AlphaDummy016 F I),
            (nb077AlphaDummy018 x F I)), ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
            ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)), ((nb077AlphaDummy004 F I),
            (nb077AlphaDummy006 x F I)), ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))])
        (synC1st) (nb077WppRefl0099 x F I)) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0028 x F I))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_140_ne_220 F I) (nb077_alphaDummy_143_ne_222 x) <|
          TAlphaVar.there (nb077_alphaDummy_140_ne_219 F I) (nb077_alphaDummy_143_ne_221 x) <|
          TAlphaVar.there (nb077_alphaDummy_140_ne_249 F I) (nb077_alphaDummy_143_ne_250 x) <|
          TAlphaVar.there (nb077_alphaDummy_140_ne_223 F I) (nb077_alphaDummy_143_ne_224 x) <|
          TAlphaVar.there
            (freshVar_injective (((synCmpt (nb077AlphaDummy000 F I) (synCvv) (synCplc (Class.cv
                (nb077AlphaDummy000 F I)) (synC1c)))).fv ∪ ((synC1st)).fv) (by decide))
            (freshVar_injective (((synCmpt x (synCvv) (synCplc (Class.cv x) (synC1c)))).fv ∪
                ((synC1st)).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb077AlphaDummy141 F I))).fv ∪ ((Class.cv
                (nb077AlphaDummy140 F I))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb077AlphaDummy144 x))).fv ∪ ((Class.cv
                (nb077AlphaDummy143 x))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0029 x F I))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cab <|
  TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb077_alphaDummy_255_ne_257 F I))
            (Ne.symm (nb077_alphaDummy_256_ne_258 x)) <| TAlphaVar.there
            (Ne.symm (nb077_alphaDummy_000_ne_257 F I)) (Ne.symm (nb077_alphaDummy_x_ne_258 x)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0030 x F I))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_255_ne_260 F I) (nb077_alphaDummy_256_ne_262 x) <|
          TAlphaVar.there (nb077_alphaDummy_255_ne_259 F I) (nb077_alphaDummy_256_ne_261 x) <|
          TAlphaVar.there (nb077_alphaDummy_255_ne_289 F I) (nb077_alphaDummy_256_ne_290 x) <|
          TAlphaVar.there (nb077_alphaDummy_255_ne_263 F I) (nb077_alphaDummy_256_ne_264 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb077AlphaDummy000 F I))).fv ∪ ((Class.cv
                (nb077AlphaDummy255 F I))).fv) (by decide))
            (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv (nb077AlphaDummy256 x))).fv) (by
                decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
      TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0031 x F I))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.conj
    (TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_000_ne_255 F I) (nb077_alphaDummy_x_ne_256 x) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <|
  TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_000_ne_296 F I) (nb077_alphaDummy_x_ne_299 x) <|
      TAlphaVar.there (nb077_alphaDummy_000_ne_295 F I) (nb077_alphaDummy_x_ne_298 x) <|
      TAlphaVar.there (nb077_alphaDummy_000_ne_255 F I) (nb077_alphaDummy_x_ne_256 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_296_ne_303 F I) (nb077_alphaDummy_299_ne_304 x) <|
              TAlphaVar.there (nb077_alphaDummy_296_ne_301 F I) (nb077_alphaDummy_299_ne_302 x) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy000 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv x)).fv ∪ ((synC1c)).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_297_ne_303 F I) (nb077_alphaDummy_300_ne_304 x) <|
          TAlphaVar.there (nb077_alphaDummy_297_ne_301 F I) (nb077_alphaDummy_300_ne_302 x) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy000 F I))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((synC1c)).fv) (by decide)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy000 F I))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_296_ne_307 F I) (nb077_alphaDummy_299_ne_308 x) <|
      TAlphaVar.there (nb077_alphaDummy_296_ne_305 F I) (nb077_alphaDummy_299_ne_306 x) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy000 F I))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there (nb077_alphaDummy_297_ne_309 F I) (nb077_alphaDummy_300_ne_310 x) <|
  TAlphaVar.there (nb077_alphaDummy_297_ne_305 F I) (nb077_alphaDummy_300_ne_306 x) <|
  TAlphaVar.here _ _ _


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C077C001Part047`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0033`. -/
@[expose]
noncomputable def nb077SplitAlpha0033 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
      [((nb077AlphaDummy317 F I), (nb077AlphaDummy318 x)),
        ((nb077AlphaDummy315 F I), (nb077AlphaDummy316 x)),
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
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy317 F I))
          (Class.cab (nb077AlphaDummy311 F I)
            (synWrex (nb077AlphaDummy312 F I) (Class.cv (nb077AlphaDummy061 F I))
              (Wff.classEq (Class.cv (nb077AlphaDummy311 F I))
                (synCphi (Class.cv (nb077AlphaDummy312 F I))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy317 F I))
            (Class.cab (nb077AlphaDummy311 F I)
              (synWrex (nb077AlphaDummy312 F I) (Class.cv (nb077AlphaDummy061 F I))
                (Wff.classEq (Class.cv (nb077AlphaDummy311 F I))
                  (synCphi (Class.cv (nb077AlphaDummy312 F I)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy318 x))
          (Class.cab (nb077AlphaDummy313 x)
            (synWrex (nb077AlphaDummy314 x) (Class.cv (nb077AlphaDummy064 x))
              (Wff.classEq (Class.cv (nb077AlphaDummy313 x))
                (synCphi (Class.cv (nb077AlphaDummy314 x))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy318 x))
            (Class.cab (nb077AlphaDummy313 x)
              (synWrex (nb077AlphaDummy314 x) (Class.cv (nb077AlphaDummy064 x))
                (Wff.classEq (Class.cv (nb077AlphaDummy313 x))
                  (synCphi (Class.cv (nb077AlphaDummy314 x))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_061_ne_312 F I) (nb077_alphaDummy_064_ne_314 x) <|
      TAlphaVar.there (nb077_alphaDummy_061_ne_311 F I) (nb077_alphaDummy_064_ne_313 x) <|
      TAlphaVar.there (nb077_alphaDummy_061_ne_317 F I) (nb077_alphaDummy_064_ne_318 x) <|
      TAlphaVar.there (nb077_alphaDummy_061_ne_315 F I) (nb077_alphaDummy_064_ne_316 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy061 F I))).fv ∪ ((Class.cv
            (nb077AlphaDummy060 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy064 x))).fv ∪ ((Class.cv (nb077AlphaDummy063
            x))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_312_ne_319 F I) (nb077_alphaDummy_314_ne_321 x) <|
      TAlphaVar.there (nb077_alphaDummy_312_ne_320 F I) (nb077_alphaDummy_314_ne_322 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy312 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy314 x))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_319_ne_326 F I) (nb077_alphaDummy_321_ne_329 x) <|
              TAlphaVar.there (nb077_alphaDummy_319_ne_325 F I) (nb077_alphaDummy_321_ne_328 x) <|
              TAlphaVar.there (nb077_alphaDummy_319_ne_323 F I) (nb077_alphaDummy_321_ne_324 x) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb077_alphaDummy_326_ne_333 F I)
                        (nb077_alphaDummy_329_ne_334 x) <| TAlphaVar.there
                        (nb077_alphaDummy_326_ne_331 F I) (nb077_alphaDummy_329_ne_332 x) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb077AlphaDummy319 F I))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb077AlphaDummy321 x))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb077_alphaDummy_327_ne_333 F I)
                    (nb077_alphaDummy_330_ne_334 x) <| TAlphaVar.there
                    (nb077_alphaDummy_327_ne_331 F I) (nb077_alphaDummy_330_ne_332 x) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy319 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy321 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy319 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy321 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_326_ne_337 F I) (nb077_alphaDummy_329_ne_338 x) <|
              TAlphaVar.there (nb077_alphaDummy_326_ne_335 F I) (nb077_alphaDummy_329_ne_336 x) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy319 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy321 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_327_ne_339 F I) (nb077_alphaDummy_330_ne_340 x) <|
          TAlphaVar.there (nb077_alphaDummy_327_ne_335 F I) (nb077_alphaDummy_330_ne_336 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_319_ne_323 F I) (nb077_alphaDummy_321_ne_324 x) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_319_ne_323 F I) (nb077_alphaDummy_321_ne_324 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_319_ne_323 F I) (nb077_alphaDummy_321_ne_324 x) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
