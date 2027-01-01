/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C090C001Block034

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C090C001Part100`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0078`. -/
@[expose]
noncomputable def nb090SplitAlpha0078 (v : Var) (u : Var) (A : Class) (h : Var)
    (dv_h_v : h ≠ v) :
    TAlphaWff
      [((nb090AlphaDummy387 A), (nb090AlphaDummy388 v)),
        ((nb090AlphaDummy385 A), (nb090AlphaDummy386 v)),
        ((nb090AlphaDummy373 A), (nb090AlphaDummy374 v)),
        ((nb090AlphaDummy375 A), (nb090AlphaDummy376 v)),
        ((nb090AlphaDummy378 A), (nb090AlphaDummy380 v)),
        ((nb090AlphaDummy377 A), (nb090AlphaDummy379 v)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy387 A))
          (Class.cab (nb090AlphaDummy381 A)
            (synWrex (nb090AlphaDummy382 A) (Class.cv (nb090AlphaDummy002 A))
              (Wff.classEq (Class.cv (nb090AlphaDummy381 A))
                (synCphi (Class.cv (nb090AlphaDummy382 A))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy387 A))
            (Class.cab (nb090AlphaDummy381 A)
              (synWrex (nb090AlphaDummy382 A) (Class.cv (nb090AlphaDummy002 A))
                (Wff.classEq (Class.cv (nb090AlphaDummy381 A))
                  (synCphi (Class.cv (nb090AlphaDummy382 A)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy388 v))
          (Class.cab (nb090AlphaDummy383 v) (synWrex (nb090AlphaDummy384 v) (Class.cv v)
              (Wff.classEq (Class.cv (nb090AlphaDummy383 v))
                (synCphi (Class.cv (nb090AlphaDummy384 v))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy388 v))
            (Class.cab (nb090AlphaDummy383 v)
              (synWrex (nb090AlphaDummy384 v) (Class.cv v)
                (Wff.classEq (Class.cv (nb090AlphaDummy383 v))
                  (synCphi (Class.cv (nb090AlphaDummy384 v))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_002_ne_382 A) (nb090_alphaDummy_v_ne_384 v) <|
      TAlphaVar.there (nb090_alphaDummy_002_ne_381 A) (nb090_alphaDummy_v_ne_383 v) <|
      TAlphaVar.there (nb090_alphaDummy_002_ne_387 A) (nb090_alphaDummy_v_ne_388 v) <|
      TAlphaVar.there (nb090_alphaDummy_002_ne_385 A) (nb090_alphaDummy_v_ne_386 v) <|
      TAlphaVar.there (nb090_alphaDummy_002_ne_373 A) (nb090_alphaDummy_v_ne_374 v) <|
      TAlphaVar.there (nb090_alphaDummy_002_ne_375 A) (nb090_alphaDummy_v_ne_376 v) <|
      TAlphaVar.there (nb090_alphaDummy_002_ne_378 A) (nb090_alphaDummy_v_ne_380 v) <|
      TAlphaVar.there (nb090_alphaDummy_002_ne_377 A) (nb090_alphaDummy_v_ne_379 v) <|
      TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) (Ne.symm dv_h_v) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy002 A))).fv ∪ ((Class.cv (nb090AlphaDummy373
            A))).fv) (by decide))
        (freshVar_injective (((Class.cv v)).fv ∪ ((Class.cv (nb090AlphaDummy374 v))).fv) (by
            decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_382_ne_389 A) (nb090_alphaDummy_384_ne_391 v) <|
      TAlphaVar.there (nb090_alphaDummy_382_ne_390 A) (nb090_alphaDummy_384_ne_392 v) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy382 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy384 v))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_389_ne_396 A) (nb090_alphaDummy_391_ne_399 v) <|
              TAlphaVar.there (nb090_alphaDummy_389_ne_395 A) (nb090_alphaDummy_391_ne_398 v) <|
              TAlphaVar.there (nb090_alphaDummy_389_ne_393 A) (nb090_alphaDummy_391_ne_394 v) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_396_ne_403 A)
                        (nb090_alphaDummy_399_ne_404 v) <| TAlphaVar.there
                        (nb090_alphaDummy_396_ne_401 A) (nb090_alphaDummy_399_ne_402 v) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy389 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy391 v))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_397_ne_403 A) (nb090_alphaDummy_400_ne_404 v) <|
                  TAlphaVar.there (nb090_alphaDummy_397_ne_401 A) (nb090_alphaDummy_400_ne_402 v) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy389 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy391 v))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy389 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy391 v))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_396_ne_407 A) (nb090_alphaDummy_399_ne_408 v) <|
              TAlphaVar.there (nb090_alphaDummy_396_ne_405 A) (nb090_alphaDummy_399_ne_406 v) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy389 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy391 v))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_397_ne_409 A) (nb090_alphaDummy_400_ne_410 v) <|
          TAlphaVar.there (nb090_alphaDummy_397_ne_405 A) (nb090_alphaDummy_400_ne_406 v) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_389_ne_393 A) (nb090_alphaDummy_391_ne_394 v) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_389_ne_393 A) (nb090_alphaDummy_391_ne_394 v) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_389_ne_393 A) (nb090_alphaDummy_391_ne_394 v) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part101`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0079`. -/
@[expose]
noncomputable def nb090SplitAlpha0079 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy413 A), (nb090AlphaDummy414 v)),
        ((nb090AlphaDummy382 A), (nb090AlphaDummy384 v)),
        ((nb090AlphaDummy381 A), (nb090AlphaDummy383 v)),
        ((nb090AlphaDummy411 A), (nb090AlphaDummy412 v)),
        ((nb090AlphaDummy385 A), (nb090AlphaDummy386 v)),
        ((nb090AlphaDummy373 A), (nb090AlphaDummy374 v)),
        ((nb090AlphaDummy375 A), (nb090AlphaDummy376 v)),
        ((nb090AlphaDummy378 A), (nb090AlphaDummy380 v)),
        ((nb090AlphaDummy377 A), (nb090AlphaDummy379 v)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy413 A))
          (synCcompl (synCphi (Class.cv (nb090AlphaDummy382 A))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy413 A)) (synCcompl (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy414 v))
          (synCcompl (synCphi (Class.cv (nb090AlphaDummy384 v))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy414 v))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_382_ne_389 A) (nb090_alphaDummy_384_ne_391 v) <|
          TAlphaVar.there (nb090_alphaDummy_382_ne_390 A) (nb090_alphaDummy_384_ne_392 v) <|
          TAlphaVar.there (nb090_alphaDummy_382_ne_415 A) (nb090_alphaDummy_384_ne_416 v) <|
          TAlphaVar.there (nb090_alphaDummy_382_ne_413 A) (nb090_alphaDummy_384_ne_414 v) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy382 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy384 v))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_389_ne_396 A) (nb090_alphaDummy_391_ne_399 v) <|
                  TAlphaVar.there (nb090_alphaDummy_389_ne_395 A) (nb090_alphaDummy_391_ne_398 v) <|
                  TAlphaVar.there (nb090_alphaDummy_389_ne_393 A) (nb090_alphaDummy_391_ne_394 v) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_396_ne_403 A)
                            (nb090_alphaDummy_399_ne_404 v) <| TAlphaVar.there
                            (nb090_alphaDummy_396_ne_401 A) (nb090_alphaDummy_399_ne_402 v) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb090AlphaDummy389 A))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb090AlphaDummy391 v))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_397_ne_403 A)
                        (nb090_alphaDummy_400_ne_404 v) <| TAlphaVar.there
                        (nb090_alphaDummy_397_ne_401 A) (nb090_alphaDummy_400_ne_402 v) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy389 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb090AlphaDummy391 v))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy389 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb090AlphaDummy391 v))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_396_ne_407 A) (nb090_alphaDummy_399_ne_408 v) <|
                  TAlphaVar.there (nb090_alphaDummy_396_ne_405 A) (nb090_alphaDummy_399_ne_406 v) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy389 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb090AlphaDummy391 v))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_397_ne_409 A) (nb090_alphaDummy_400_ne_410 v) <|
              TAlphaVar.there (nb090_alphaDummy_397_ne_405 A) (nb090_alphaDummy_400_ne_406 v) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_389_ne_393 A) (nb090_alphaDummy_391_ne_394 v) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_389_ne_393 A) (nb090_alphaDummy_391_ne_394 v) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_389_ne_393 A) (nb090_alphaDummy_391_ne_394 v) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb090_compact_envfresh_0267 (v : Var) (u : Var) (A : Class) (h : Var) :
    TEnvFresh
      [((nb090AlphaDummy373 A), (nb090AlphaDummy374 v)),
        ((nb090AlphaDummy375 A), (nb090AlphaDummy376 v)),
        ((nb090AlphaDummy378 A), (nb090AlphaDummy380 v)),
        ((nb090AlphaDummy377 A), (nb090AlphaDummy379 v)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      ((synC2nd)).fv :=
  by
  exact
    (TEnvFresh.consFresh (nb090AlphaDummy373 A) (nb090AlphaDummy374 v)
      (nb090_wpp_notmem_1090 A) (nb090_wpp_notmem_1091 v)
      (TEnvFresh.consFresh (nb090AlphaDummy375 A) (nb090AlphaDummy376 v)
        (nb090_wpp_notmem_1092 A) (nb090_wpp_notmem_1093 v)
        (TEnvFresh.consFresh (nb090AlphaDummy378 A) (nb090AlphaDummy380 v)
          (nb090_wpp_notmem_1094 A) (nb090_wpp_notmem_1095 v)
          (TEnvFresh.consFresh (nb090AlphaDummy377 A) (nb090AlphaDummy379 v)
            (nb090_wpp_notmem_1096 A) (nb090_wpp_notmem_1097 v)
            (TEnvFresh.consFresh (nb090AlphaDummy000 A) h (nb090_wpp_notmem_0846 A)
              (nb090_wpp_notmem_0847 h)
              (TEnvFresh.consFresh (nb090AlphaDummy002 A) v (nb090_wpp_notmem_0848 A)
                (nb090_wpp_notmem_0849 v)
                (TEnvFresh.consFresh (nb090AlphaDummy001 A) u (nb090_wpp_notmem_0850 A)
                  (nb090_wpp_notmem_0851 u) (TEnvFresh.consFresh (nb090AlphaDummy003 A)
                    (nb090AlphaDummy004 v u A h) (nb090_wpp_notmem_0852 A)
                    (nb090_wpp_notmem_0853 v u A h) (TEnvFresh.nil ((synC2nd)).fv)))))))))

/-- Checked nominal proof certificate identified upstream as `nb090_wpp_refl_0267`. -/
@[expose]
noncomputable def nb090WppRefl0267 (v : Var) (u : Var) (A : Class) (h : Var) :
    TReflOn
      [((nb090AlphaDummy373 A), (nb090AlphaDummy374 v)),
        ((nb090AlphaDummy375 A), (nb090AlphaDummy376 v)),
        ((nb090AlphaDummy378 A), (nb090AlphaDummy380 v)),
        ((nb090AlphaDummy377 A), (nb090AlphaDummy379 v)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      ((synC2nd)).fv :=
  TEnvFresh.reflOn (nb090_compact_envfresh_0267 v u A h)

theorem nb090_compact_fv_empty_0462 (A : Class) :
    (nb090AlphaDummy041 A) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem

theorem nb090_compact_fv_empty_0463 (v : Var) (u : Var) (h : Var) :
    (nb090AlphaDummy043 v u h) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
