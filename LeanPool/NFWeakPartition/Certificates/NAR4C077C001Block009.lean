/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C077C001Block008

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C077C001Part025`. -/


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

theorem nb077_alphaDummy_000_ne_260 (F I : Class) :
    (nb077AlphaDummy000 F I) ≠ (nb077AlphaDummy260 F I) := by
  unfold nb077AlphaDummy260
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0252 F I) 1)

theorem nb077_alphaDummy_x_ne_262 (x : Var) : x ≠ (nb077AlphaDummy262 x) := by
  unfold nb077AlphaDummy262
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0254 x) 1)

theorem nb077_alphaDummy_000_ne_259 (F I : Class) :
    (nb077AlphaDummy000 F I) ≠ (nb077AlphaDummy259 F I) := by
  unfold nb077AlphaDummy259
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0252 F I) 0)

theorem nb077_alphaDummy_x_ne_261 (x : Var) : x ≠ (nb077AlphaDummy261 x) := by
  unfold nb077AlphaDummy261
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0254 x) 0)

theorem nb077_alphaDummy_000_ne_265 (F I : Class) :
    (nb077AlphaDummy000 F I) ≠ (nb077AlphaDummy265 F I) := by
  unfold nb077AlphaDummy265
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0256 F I) 0)

theorem nb077_alphaDummy_x_ne_266 (x : Var) : x ≠ (nb077AlphaDummy266 x) := by
  unfold nb077AlphaDummy266
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0257 x) 0)

theorem nb077_alphaDummy_000_ne_263 (F I : Class) :
    (nb077AlphaDummy000 F I) ≠ (nb077AlphaDummy263 F I) := by
  unfold nb077AlphaDummy263
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0253 F I) 0)

theorem nb077_alphaDummy_x_ne_264 (x : Var) : x ≠ (nb077AlphaDummy264 x) := by
  unfold nb077AlphaDummy264
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0255 x) 0)

theorem nb077_alphaDummy_000_ne_255 (F I : Class) :
    (nb077AlphaDummy000 F I) ≠ (nb077AlphaDummy255 F I) := by
  unfold nb077AlphaDummy255
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0250 F I) 0)

theorem nb077_alphaDummy_x_ne_256 (x : Var) : x ≠ (nb077AlphaDummy256 x) := by
  unfold nb077AlphaDummy256
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0251 x) 0)

theorem nb077_alphaDummy_260_ne_267 (F I : Class) :
    (nb077AlphaDummy260 F I) ≠ (nb077AlphaDummy267 F I) := by
  unfold nb077AlphaDummy267
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0258 F I) 0)

theorem nb077_alphaDummy_262_ne_269 (x : Var) :
    (nb077AlphaDummy262 x) ≠ (nb077AlphaDummy269 x) := by
  unfold nb077AlphaDummy269
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0259 x) 0)

theorem nb077_alphaDummy_260_ne_268 (F I : Class) :
    (nb077AlphaDummy260 F I) ≠ (nb077AlphaDummy268 F I) := by
  unfold nb077AlphaDummy268
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0258 F I) 1)

theorem nb077_alphaDummy_262_ne_270 (x : Var) :
    (nb077AlphaDummy262 x) ≠ (nb077AlphaDummy270 x) := by
  unfold nb077AlphaDummy270
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0259 x) 1)

theorem nb077_alphaDummy_267_ne_274 (F I : Class) :
    (nb077AlphaDummy267 F I) ≠ (nb077AlphaDummy274 F I) := by
  unfold nb077AlphaDummy274
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0262 F I) 1)

theorem nb077_alphaDummy_269_ne_277 (x : Var) :
    (nb077AlphaDummy269 x) ≠ (nb077AlphaDummy277 x) := by
  unfold nb077AlphaDummy277
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0263 x) 1)

theorem nb077_alphaDummy_267_ne_273 (F I : Class) :
    (nb077AlphaDummy267 F I) ≠ (nb077AlphaDummy273 F I) := by
  unfold nb077AlphaDummy273
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0262 F I) 0)

theorem nb077_alphaDummy_269_ne_276 (x : Var) :
    (nb077AlphaDummy269 x) ≠ (nb077AlphaDummy276 x) := by
  unfold nb077AlphaDummy276
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0263 x) 0)

theorem nb077_alphaDummy_267_ne_271 (F I : Class) :
    (nb077AlphaDummy267 F I) ≠ (nb077AlphaDummy271 F I) := by
  unfold nb077AlphaDummy271
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0260 F I) 0)

theorem nb077_alphaDummy_269_ne_272 (x : Var) :
    (nb077AlphaDummy269 x) ≠ (nb077AlphaDummy272 x) := by
  unfold nb077AlphaDummy272
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0261 x) 0)

theorem nb077_alphaDummy_274_ne_281 (F I : Class) :
    (nb077AlphaDummy274 F I) ≠ (nb077AlphaDummy281 F I) := by
  unfold nb077AlphaDummy281
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0266 F I) 0)

theorem nb077_alphaDummy_277_ne_282 (x : Var) :
    (nb077AlphaDummy277 x) ≠ (nb077AlphaDummy282 x) := by
  unfold nb077AlphaDummy282
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0267 x) 0)

theorem nb077_alphaDummy_274_ne_279 (F I : Class) :
    (nb077AlphaDummy274 F I) ≠ (nb077AlphaDummy279 F I) := by
  unfold nb077AlphaDummy279
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0264 F I) 0)

theorem nb077_alphaDummy_277_ne_280 (x : Var) :
    (nb077AlphaDummy277 x) ≠ (nb077AlphaDummy280 x) := by
  unfold nb077AlphaDummy280
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0265 x) 0)

theorem nb077_alphaDummy_275_ne_281 (F I : Class) :
    (nb077AlphaDummy275 F I) ≠ (nb077AlphaDummy281 F I) := by
  unfold nb077AlphaDummy281
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0270 F I) 0)

theorem nb077_alphaDummy_278_ne_282 (x : Var) :
    (nb077AlphaDummy278 x) ≠ (nb077AlphaDummy282 x) := by
  unfold nb077AlphaDummy282
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0271 x) 0)

theorem nb077_alphaDummy_275_ne_279 (F I : Class) :
    (nb077AlphaDummy275 F I) ≠ (nb077AlphaDummy279 F I) := by
  unfold nb077AlphaDummy279
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0268 F I) 0)

theorem nb077_alphaDummy_278_ne_280 (x : Var) :
    (nb077AlphaDummy278 x) ≠ (nb077AlphaDummy280 x) := by
  unfold nb077AlphaDummy280
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0269 x) 0)

theorem nb077_alphaDummy_274_ne_285 (F I : Class) :
    (nb077AlphaDummy274 F I) ≠ (nb077AlphaDummy285 F I) := by
  unfold nb077AlphaDummy285
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0274 F I) 0)

theorem nb077_alphaDummy_277_ne_286 (x : Var) :
    (nb077AlphaDummy277 x) ≠ (nb077AlphaDummy286 x) := by
  unfold nb077AlphaDummy286
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0275 x) 0)

theorem nb077_alphaDummy_274_ne_283 (F I : Class) :
    (nb077AlphaDummy274 F I) ≠ (nb077AlphaDummy283 F I) := by
  unfold nb077AlphaDummy283
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0272 F I) 0)

theorem nb077_alphaDummy_277_ne_284 (x : Var) :
    (nb077AlphaDummy277 x) ≠ (nb077AlphaDummy284 x) := by
  unfold nb077AlphaDummy284
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0273 x) 0)

theorem nb077_alphaDummy_275_ne_287 (F I : Class) :
    (nb077AlphaDummy275 F I) ≠ (nb077AlphaDummy287 F I) := by
  unfold nb077AlphaDummy287
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0278 F I) 0)

theorem nb077_alphaDummy_278_ne_288 (x : Var) :
    (nb077AlphaDummy278 x) ≠ (nb077AlphaDummy288 x) := by
  unfold nb077AlphaDummy288
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0279 x) 0)

theorem nb077_alphaDummy_275_ne_283 (F I : Class) :
    (nb077AlphaDummy275 F I) ≠ (nb077AlphaDummy283 F I) := by
  unfold nb077AlphaDummy283
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0276 F I) 0)

theorem nb077_alphaDummy_278_ne_284 (x : Var) :
    (nb077AlphaDummy278 x) ≠ (nb077AlphaDummy284 x) := by
  unfold nb077AlphaDummy284
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0277 x) 0)

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0012`. -/
@[expose]
noncomputable def nb077SplitAlpha0012 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
      [((nb077AlphaDummy265 F I), (nb077AlphaDummy266 x)),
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
        ((nb077AlphaDummy013 F I), (nb077AlphaDummy014 x F I)),
        ((nb077AlphaDummy011 F I), (nb077AlphaDummy012 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy265 F I))
          (Class.cab (nb077AlphaDummy259 F I)
            (synWrex (nb077AlphaDummy260 F I) (Class.cv (nb077AlphaDummy000 F I))
              (Wff.classEq (Class.cv (nb077AlphaDummy259 F I))
                (synCphi (Class.cv (nb077AlphaDummy260 F I))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy265 F I))
            (Class.cab (nb077AlphaDummy259 F I)
              (synWrex (nb077AlphaDummy260 F I) (Class.cv (nb077AlphaDummy000 F I))
                (Wff.classEq (Class.cv (nb077AlphaDummy259 F I))
                  (synCphi (Class.cv (nb077AlphaDummy260 F I)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy266 x))
          (Class.cab (nb077AlphaDummy261 x) (synWrex (nb077AlphaDummy262 x) (Class.cv x)
              (Wff.classEq (Class.cv (nb077AlphaDummy261 x))
                (synCphi (Class.cv (nb077AlphaDummy262 x))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy266 x))
            (Class.cab (nb077AlphaDummy261 x)
              (synWrex (nb077AlphaDummy262 x) (Class.cv x)
                (Wff.classEq (Class.cv (nb077AlphaDummy261 x))
                  (synCphi (Class.cv (nb077AlphaDummy262 x))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_000_ne_260 F I) (nb077_alphaDummy_x_ne_262 x) <|
      TAlphaVar.there (nb077_alphaDummy_000_ne_259 F I) (nb077_alphaDummy_x_ne_261 x) <|
      TAlphaVar.there (nb077_alphaDummy_000_ne_265 F I) (nb077_alphaDummy_x_ne_266 x) <|
      TAlphaVar.there (nb077_alphaDummy_000_ne_263 F I) (nb077_alphaDummy_x_ne_264 x) <|
      TAlphaVar.there (nb077_alphaDummy_000_ne_255 F I) (nb077_alphaDummy_x_ne_256 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy000 F I))).fv ∪ ((Class.cv
            (nb077AlphaDummy255 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv (nb077AlphaDummy256 x))).fv) (by
            decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_260_ne_267 F I) (nb077_alphaDummy_262_ne_269 x) <|
      TAlphaVar.there (nb077_alphaDummy_260_ne_268 F I) (nb077_alphaDummy_262_ne_270 x) <|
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

/-! Certificates from `NAR4C077C001Part026`. -/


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

theorem nb077_alphaDummy_260_ne_293 (F I : Class) :
    (nb077AlphaDummy260 F I) ≠ (nb077AlphaDummy293 F I) := by
  unfold nb077AlphaDummy293
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0288 F I) 0)

theorem nb077_alphaDummy_262_ne_294 (x : Var) :
    (nb077AlphaDummy262 x) ≠ (nb077AlphaDummy294 x) := by
  unfold nb077AlphaDummy294
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0289 x) 0)

theorem nb077_alphaDummy_260_ne_291 (F I : Class) :
    (nb077AlphaDummy260 F I) ≠ (nb077AlphaDummy291 F I) := by
  unfold nb077AlphaDummy291
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0286 F I) 0)

theorem nb077_alphaDummy_262_ne_292 (x : Var) :
    (nb077AlphaDummy262 x) ≠ (nb077AlphaDummy292 x) := by
  unfold nb077AlphaDummy292
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0287 x) 0)

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0013`. -/
@[expose]
noncomputable def nb077SplitAlpha0013 (x : Var) (F : Class) (I : Class) :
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
        ((nb077AlphaDummy013 F I), (nb077AlphaDummy014 x F I)),
        ((nb077AlphaDummy011 F I), (nb077AlphaDummy012 x F I)),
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

/-! Certificates from `NAR4C077C001Part027`. -/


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

theorem nb077_alphaDummy_141_ne_184 (F I : Class) :
    (nb077AlphaDummy141 F I) ≠ (nb077AlphaDummy184 F I) := by
  unfold nb077AlphaDummy184
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0198 F I) 1)

theorem nb077_alphaDummy_144_ne_186 (x : Var) :
    (nb077AlphaDummy144 x) ≠ (nb077AlphaDummy186 x) := by
  unfold nb077AlphaDummy186
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0200 x) 1)

theorem nb077_alphaDummy_141_ne_183 (F I : Class) :
    (nb077AlphaDummy141 F I) ≠ (nb077AlphaDummy183 F I) := by
  unfold nb077AlphaDummy183
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0198 F I) 0)

theorem nb077_alphaDummy_144_ne_185 (x : Var) :
    (nb077AlphaDummy144 x) ≠ (nb077AlphaDummy185 x) := by
  unfold nb077AlphaDummy185
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0200 x) 0)

theorem nb077_alphaDummy_141_ne_213 (F I : Class) :
    (nb077AlphaDummy141 F I) ≠ (nb077AlphaDummy213 F I) := by
  unfold nb077AlphaDummy213
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0202 F I) 0)

theorem nb077_alphaDummy_144_ne_214 (x : Var) :
    (nb077AlphaDummy144 x) ≠ (nb077AlphaDummy214 x) := by
  unfold nb077AlphaDummy214
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0203 x) 0)

theorem nb077_alphaDummy_141_ne_187 (F I : Class) :
    (nb077AlphaDummy141 F I) ≠ (nb077AlphaDummy187 F I) := by
  unfold nb077AlphaDummy187
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0199 F I) 0)

theorem nb077_alphaDummy_144_ne_188 (x : Var) :
    (nb077AlphaDummy144 x) ≠ (nb077AlphaDummy188 x) := by
  unfold nb077AlphaDummy188
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0201 x) 0)

theorem nb077_alphaDummy_140_ne_220 (F I : Class) :
    (nb077AlphaDummy140 F I) ≠ (nb077AlphaDummy220 F I) := by
  unfold nb077AlphaDummy220
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0236 F I) 1)

theorem nb077_alphaDummy_143_ne_222 (x : Var) :
    (nb077AlphaDummy143 x) ≠ (nb077AlphaDummy222 x) := by
  unfold nb077AlphaDummy222
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0238 x) 1)

theorem nb077_alphaDummy_140_ne_219 (F I : Class) :
    (nb077AlphaDummy140 F I) ≠ (nb077AlphaDummy219 F I) := by
  unfold nb077AlphaDummy219
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0236 F I) 0)

theorem nb077_alphaDummy_143_ne_221 (x : Var) :
    (nb077AlphaDummy143 x) ≠ (nb077AlphaDummy221 x) := by
  unfold nb077AlphaDummy221
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0238 x) 0)

theorem nb077_alphaDummy_140_ne_249 (F I : Class) :
    (nb077AlphaDummy140 F I) ≠ (nb077AlphaDummy249 F I) := by
  unfold nb077AlphaDummy249
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0240 F I) 0)

theorem nb077_alphaDummy_143_ne_250 (x : Var) :
    (nb077AlphaDummy143 x) ≠ (nb077AlphaDummy250 x) := by
  unfold nb077AlphaDummy250
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0241 x) 0)

theorem nb077_alphaDummy_140_ne_223 (F I : Class) :
    (nb077AlphaDummy140 F I) ≠ (nb077AlphaDummy223 F I) := by
  unfold nb077AlphaDummy223
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0237 F I) 0)

theorem nb077_alphaDummy_143_ne_224 (x : Var) :
    (nb077AlphaDummy143 x) ≠ (nb077AlphaDummy224 x) := by
  unfold nb077AlphaDummy224
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0239 x) 0)

theorem nb077_alphaDummy_255_ne_257 (F I : Class) :
    (nb077AlphaDummy255 F I) ≠ (nb077AlphaDummy257 F I) := by
  unfold nb077AlphaDummy257
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0248 F I) 0)

theorem nb077_alphaDummy_256_ne_258 (x : Var) :
    (nb077AlphaDummy256 x) ≠ (nb077AlphaDummy258 x) := by
  unfold nb077AlphaDummy258
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0249 x) 0)

theorem nb077_alphaDummy_000_ne_257 (F I : Class) :
    (nb077AlphaDummy000 F I) ≠ (nb077AlphaDummy257 F I) := by
  unfold nb077AlphaDummy257
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0246 F I) 0)

theorem nb077_alphaDummy_x_ne_258 (x : Var) : x ≠ (nb077AlphaDummy258 x) := by
  unfold nb077AlphaDummy258
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0247 x) 0)

theorem nb077_alphaDummy_255_ne_260 (F I : Class) :
    (nb077AlphaDummy255 F I) ≠ (nb077AlphaDummy260 F I) := by
  unfold nb077AlphaDummy260
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0280 F I) 1)

theorem nb077_alphaDummy_256_ne_262 (x : Var) :
    (nb077AlphaDummy256 x) ≠ (nb077AlphaDummy262 x) := by
  unfold nb077AlphaDummy262
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0282 x) 1)

theorem nb077_alphaDummy_255_ne_259 (F I : Class) :
    (nb077AlphaDummy255 F I) ≠ (nb077AlphaDummy259 F I) := by
  unfold nb077AlphaDummy259
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0280 F I) 0)

theorem nb077_alphaDummy_256_ne_261 (x : Var) :
    (nb077AlphaDummy256 x) ≠ (nb077AlphaDummy261 x) := by
  unfold nb077AlphaDummy261
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0282 x) 0)

theorem nb077_alphaDummy_255_ne_289 (F I : Class) :
    (nb077AlphaDummy255 F I) ≠ (nb077AlphaDummy289 F I) := by
  unfold nb077AlphaDummy289
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0284 F I) 0)

theorem nb077_alphaDummy_256_ne_290 (x : Var) :
    (nb077AlphaDummy256 x) ≠ (nb077AlphaDummy290 x) := by
  unfold nb077AlphaDummy290
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0285 x) 0)

theorem nb077_alphaDummy_255_ne_263 (F I : Class) :
    (nb077AlphaDummy255 F I) ≠ (nb077AlphaDummy263 F I) := by
  unfold nb077AlphaDummy263
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0281 F I) 0)

theorem nb077_alphaDummy_256_ne_264 (x : Var) :
    (nb077AlphaDummy256 x) ≠ (nb077AlphaDummy264 x) := by
  unfold nb077AlphaDummy264
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0283 x) 0)

theorem nb077_alphaDummy_000_ne_296 (F I : Class) :
    (nb077AlphaDummy000 F I) ≠ (nb077AlphaDummy296 F I) := by
  unfold nb077AlphaDummy296
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0290 F I) 1)

theorem nb077_alphaDummy_x_ne_299 (x : Var) : x ≠ (nb077AlphaDummy299 x) := by
  unfold nb077AlphaDummy299
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0291 x) 1)

theorem nb077_alphaDummy_000_ne_295 (F I : Class) :
    (nb077AlphaDummy000 F I) ≠ (nb077AlphaDummy295 F I) := by
  unfold nb077AlphaDummy295
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0290 F I) 0)

theorem nb077_alphaDummy_x_ne_298 (x : Var) : x ≠ (nb077AlphaDummy298 x) := by
  unfold nb077AlphaDummy298
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0291 x) 0)

theorem nb077_alphaDummy_296_ne_303 (F I : Class) :
    (nb077AlphaDummy296 F I) ≠ (nb077AlphaDummy303 F I) := by
  unfold nb077AlphaDummy303
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0294 F I) 0)

theorem nb077_alphaDummy_299_ne_304 (x : Var) :
    (nb077AlphaDummy299 x) ≠ (nb077AlphaDummy304 x) := by
  unfold nb077AlphaDummy304
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0295 x) 0)

theorem nb077_alphaDummy_296_ne_301 (F I : Class) :
    (nb077AlphaDummy296 F I) ≠ (nb077AlphaDummy301 F I) := by
  unfold nb077AlphaDummy301
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0292 F I) 0)

theorem nb077_alphaDummy_299_ne_302 (x : Var) :
    (nb077AlphaDummy299 x) ≠ (nb077AlphaDummy302 x) := by
  unfold nb077AlphaDummy302
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0293 x) 0)

theorem nb077_alphaDummy_297_ne_303 (F I : Class) :
    (nb077AlphaDummy297 F I) ≠ (nb077AlphaDummy303 F I) := by
  unfold nb077AlphaDummy303
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0298 F I) 0)

theorem nb077_alphaDummy_300_ne_304 (x : Var) :
    (nb077AlphaDummy300 x) ≠ (nb077AlphaDummy304 x) := by
  unfold nb077AlphaDummy304
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0299 x) 0)

theorem nb077_alphaDummy_297_ne_301 (F I : Class) :
    (nb077AlphaDummy297 F I) ≠ (nb077AlphaDummy301 F I) := by
  unfold nb077AlphaDummy301
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0296 F I) 0)

theorem nb077_alphaDummy_300_ne_302 (x : Var) :
    (nb077AlphaDummy300 x) ≠ (nb077AlphaDummy302 x) := by
  unfold nb077AlphaDummy302
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0297 x) 0)

theorem nb077_alphaDummy_296_ne_307 (F I : Class) :
    (nb077AlphaDummy296 F I) ≠ (nb077AlphaDummy307 F I) := by
  unfold nb077AlphaDummy307
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0302 F I) 0)

theorem nb077_alphaDummy_299_ne_308 (x : Var) :
    (nb077AlphaDummy299 x) ≠ (nb077AlphaDummy308 x) := by
  unfold nb077AlphaDummy308
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0303 x) 0)

theorem nb077_alphaDummy_296_ne_305 (F I : Class) :
    (nb077AlphaDummy296 F I) ≠ (nb077AlphaDummy305 F I) := by
  unfold nb077AlphaDummy305
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0300 F I) 0)

theorem nb077_alphaDummy_299_ne_306 (x : Var) :
    (nb077AlphaDummy299 x) ≠ (nb077AlphaDummy306 x) := by
  unfold nb077AlphaDummy306
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0301 x) 0)

theorem nb077_alphaDummy_297_ne_309 (F I : Class) :
    (nb077AlphaDummy297 F I) ≠ (nb077AlphaDummy309 F I) := by
  unfold nb077AlphaDummy309
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0306 F I) 0)

theorem nb077_alphaDummy_300_ne_310 (x : Var) :
    (nb077AlphaDummy300 x) ≠ (nb077AlphaDummy310 x) := by
  unfold nb077AlphaDummy310
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0307 x) 0)

theorem nb077_alphaDummy_297_ne_305 (F I : Class) :
    (nb077AlphaDummy297 F I) ≠ (nb077AlphaDummy305 F I) := by
  unfold nb077AlphaDummy305
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0304 F I) 0)

theorem nb077_alphaDummy_300_ne_306 (x : Var) :
    (nb077AlphaDummy300 x) ≠ (nb077AlphaDummy306 x) := by
  unfold nb077AlphaDummy306
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0305 x) 0)

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0014`. -/
@[expose]
noncomputable def nb077SplitAlpha0014 (x : Var) (F : Class) (I : Class) :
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
        ((nb077AlphaDummy013 F I), (nb077AlphaDummy014 x F I)),
        ((nb077AlphaDummy011 F I), (nb077AlphaDummy012 x F I)),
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
              TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0008 x F I))) <|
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
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0009 x F I))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <|
      TAlphaClass.reflOfReflOn _ (synC1st) (nb077WppRefl0037 x F I)) <| TAlphaWff.neg <|
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0010 x F I))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_140_ne_220 F I) (nb077_alphaDummy_143_ne_222 x) <|
          TAlphaVar.there (nb077_alphaDummy_140_ne_219 F I) (nb077_alphaDummy_143_ne_221 x) <|
          TAlphaVar.there (nb077_alphaDummy_140_ne_249 F I) (nb077_alphaDummy_143_ne_250 x) <|
          TAlphaVar.there (nb077_alphaDummy_140_ne_223 F I) (nb077_alphaDummy_143_ne_224 x) <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0011 x F I))) <|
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
          TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0012 x F I))) <|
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
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0013 x F I))) <|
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
              TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_297_ne_303 F I) (nb077_alphaDummy_300_ne_304 x) <|
          TAlphaVar.there (nb077_alphaDummy_297_ne_301 F I) (nb077_alphaDummy_300_ne_302 x) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <|
      TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
      TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_296_ne_307 F I) (nb077_alphaDummy_299_ne_308 x) <|
      TAlphaVar.there (nb077_alphaDummy_296_ne_305 F I) (nb077_alphaDummy_299_ne_306 x) <|
      TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there (nb077_alphaDummy_297_ne_309 F I) (nb077_alphaDummy_300_ne_310 x) <|
  TAlphaVar.there (nb077_alphaDummy_297_ne_305 F I) (nb077_alphaDummy_300_ne_306 x) <|
  TAlphaVar.here _ _ _


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
