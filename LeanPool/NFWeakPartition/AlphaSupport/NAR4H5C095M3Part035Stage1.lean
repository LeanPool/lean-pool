/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C095M3Part034

/-! NF weak partition development: NAR4H5C095M3Part035. -/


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

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0076`. -/
@[expose]
noncomputable def nb095SplitAlpha0076 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy351 D R S_cls E), (nb095AlphaDummy352 u S_cls)),
        ((nb095AlphaDummy349 D R S_cls E), (nb095AlphaDummy350 u S_cls)),
        ((nb095AlphaDummy340 D R S_cls E), (nb095AlphaDummy342 u S_cls)),
        ((nb095AlphaDummy339 D R S_cls E), (nb095AlphaDummy341 u S_cls)),
        ((nb095AlphaDummy337 D R S_cls E), (nb095AlphaDummy338 u S_cls E)),
        ((nb095AlphaDummy335 D R S_cls E), (nb095AlphaDummy336 u S_cls E)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy351 D R S_cls E))
          (Class.cab (nb095AlphaDummy345 D R S_cls E)
            (synWrex (nb095AlphaDummy346 D R S_cls E)
              (Class.cv (nb095AlphaDummy340 D R S_cls E))
              (Wff.classEq (Class.cv (nb095AlphaDummy345 D R S_cls E))
                (synCphi (Class.cv (nb095AlphaDummy346 D R S_cls E))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy351 D R S_cls E))
            (Class.cab (nb095AlphaDummy345 D R S_cls E)
              (synWrex (nb095AlphaDummy346 D R S_cls E)
                (Class.cv (nb095AlphaDummy340 D R S_cls E))
                (Wff.classEq (Class.cv (nb095AlphaDummy345 D R S_cls E))
                  (synCphi (Class.cv (nb095AlphaDummy346 D R S_cls E)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy352 u S_cls))
          (Class.cab (nb095AlphaDummy347 u S_cls) (synWrex (nb095AlphaDummy348 u S_cls)
              (Class.cv (nb095AlphaDummy342 u S_cls))
              (Wff.classEq (Class.cv (nb095AlphaDummy347 u S_cls))
                (synCphi (Class.cv (nb095AlphaDummy348 u S_cls))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy352 u S_cls))
            (Class.cab (nb095AlphaDummy347 u S_cls) (synWrex (nb095AlphaDummy348 u S_cls)
                (Class.cv (nb095AlphaDummy342 u S_cls))
                (Wff.classEq (Class.cv (nb095AlphaDummy347 u S_cls))
                  (synCphi (Class.cv (nb095AlphaDummy348 u S_cls))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (nb095_alphaDummy_340_ne_346 D R S_cls E) (nb095_alphaDummy_342_ne_348 u S_cls) <|
      TAlphaVar.there (nb095_alphaDummy_340_ne_345 D R S_cls E)
        (nb095_alphaDummy_342_ne_347 u S_cls) <| TAlphaVar.there
        (nb095_alphaDummy_340_ne_351 D R S_cls E) (nb095_alphaDummy_342_ne_352 u S_cls) <|
      TAlphaVar.there (nb095_alphaDummy_340_ne_349 D R S_cls E)
        (nb095_alphaDummy_342_ne_350 u S_cls) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy340 D R S_cls E))).fv ∪ ((Class.cv
            (nb095AlphaDummy339 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy342 u S_cls))).fv ∪ ((Class.cv
            (nb095AlphaDummy341 u S_cls))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (nb095_alphaDummy_346_ne_353 D R S_cls E) (nb095_alphaDummy_348_ne_355 u S_cls) <|
      TAlphaVar.there (nb095_alphaDummy_346_ne_354 D R S_cls E)
        (nb095_alphaDummy_348_ne_356 u S_cls) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy346 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy348 u S_cls))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_353_ne_360 D R S_cls E)
                (nb095_alphaDummy_355_ne_363 u S_cls) <| TAlphaVar.there
                (nb095_alphaDummy_353_ne_359 D R S_cls E) (nb095_alphaDummy_355_ne_362 u S_cls) <|
              TAlphaVar.there (nb095_alphaDummy_353_ne_357 D R S_cls E)
                (nb095_alphaDummy_355_ne_358 u S_cls) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb095_alphaDummy_360_ne_367 D R S_cls E)
                        (nb095_alphaDummy_363_ne_368 u S_cls) <| TAlphaVar.there
                        (nb095_alphaDummy_360_ne_365 D R S_cls E)
                        (nb095_alphaDummy_363_ne_366 u S_cls) <| TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb095AlphaDummy353 D R S_cls E))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb095AlphaDummy355 u S_cls))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_361_ne_367 D R S_cls E)
                    (nb095_alphaDummy_364_ne_368 u S_cls) <| TAlphaVar.there
                    (nb095_alphaDummy_361_ne_365 D R S_cls E)
                    (nb095_alphaDummy_364_ne_366 u S_cls) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy353 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy355 u S_cls))).fv ∪ ((synC1c)).fv)
                    (by decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy353 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy355 u S_cls))).fv ∪ ((synC1c)).fv)
                    (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_360_ne_371 D R S_cls E)
                (nb095_alphaDummy_363_ne_372 u S_cls) <| TAlphaVar.there
                (nb095_alphaDummy_360_ne_369 D R S_cls E) (nb095_alphaDummy_363_ne_370 u S_cls) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy353 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy355 u S_cls))).fv ∪ ((synC1c)).fv)
                    (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_361_ne_373 D R S_cls E)
            (nb095_alphaDummy_364_ne_374 u S_cls) <| TAlphaVar.there
            (nb095_alphaDummy_361_ne_369 D R S_cls E) (nb095_alphaDummy_364_ne_370 u S_cls) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_353_ne_357 D R S_cls E)
            (nb095_alphaDummy_355_ne_358 u S_cls) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (nb095_alphaDummy_353_ne_357 D R S_cls E) (nb095_alphaDummy_355_ne_358 u S_cls) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_353_ne_357 D R S_cls E)
        (nb095_alphaDummy_355_ne_358 u S_cls) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0077`. -/
@[expose]
noncomputable def nb095SplitAlpha0077 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy377 D R S_cls E), (nb095AlphaDummy378 u S_cls)),
        ((nb095AlphaDummy346 D R S_cls E), (nb095AlphaDummy348 u S_cls)),
        ((nb095AlphaDummy345 D R S_cls E), (nb095AlphaDummy347 u S_cls)),
        ((nb095AlphaDummy375 D R S_cls E), (nb095AlphaDummy376 u S_cls)),
        ((nb095AlphaDummy349 D R S_cls E), (nb095AlphaDummy350 u S_cls)),
        ((nb095AlphaDummy340 D R S_cls E), (nb095AlphaDummy342 u S_cls)),
        ((nb095AlphaDummy339 D R S_cls E), (nb095AlphaDummy341 u S_cls)),
        ((nb095AlphaDummy337 D R S_cls E), (nb095AlphaDummy338 u S_cls E)),
        ((nb095AlphaDummy335 D R S_cls E), (nb095AlphaDummy336 u S_cls E)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb095AlphaDummy377 D R S_cls E))
            (synCcompl (synCphi (Class.cv (nb095AlphaDummy346 D R S_cls E)))))
          (Wff.classMem (Class.cv (nb095AlphaDummy377 D R S_cls E))
            (synCcompl (synCsn (synC0c))))))
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb095AlphaDummy378 u S_cls))
            (synCcompl (synCphi (Class.cv (nb095AlphaDummy348 u S_cls)))))
          (Wff.classMem (Class.cv (nb095AlphaDummy378 u S_cls))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_346_ne_353 D R S_cls E)
            (nb095_alphaDummy_348_ne_355 u S_cls) <| TAlphaVar.there
            (nb095_alphaDummy_346_ne_354 D R S_cls E) (nb095_alphaDummy_348_ne_356 u S_cls) <|
          TAlphaVar.there (nb095_alphaDummy_346_ne_379 D R S_cls E)
            (nb095_alphaDummy_348_ne_380 u S_cls) <| TAlphaVar.there
            (nb095_alphaDummy_346_ne_377 D R S_cls E) (nb095_alphaDummy_348_ne_378 u S_cls) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb095AlphaDummy346 D R S_cls E))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb095AlphaDummy348 u S_cls))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_353_ne_360 D R S_cls E)
                    (nb095_alphaDummy_355_ne_363 u S_cls) <| TAlphaVar.there
                    (nb095_alphaDummy_353_ne_359 D R S_cls E)
                    (nb095_alphaDummy_355_ne_362 u S_cls) <| TAlphaVar.there
                    (nb095_alphaDummy_353_ne_357 D R S_cls E)
                    (nb095_alphaDummy_355_ne_358 u S_cls) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there
                            (nb095_alphaDummy_360_ne_367 D R S_cls E)
                            (nb095_alphaDummy_363_ne_368 u S_cls) <| TAlphaVar.there
                            (nb095_alphaDummy_360_ne_365 D R S_cls E)
                            (nb095_alphaDummy_363_ne_366 u S_cls) <| TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb095AlphaDummy353 D R S_cls E))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb095AlphaDummy355 u S_cls))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_361_ne_367 D R S_cls E)
                        (nb095_alphaDummy_364_ne_368 u S_cls) <| TAlphaVar.there
                        (nb095_alphaDummy_361_ne_365 D R S_cls E)
                        (nb095_alphaDummy_364_ne_366 u S_cls) <| TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb095AlphaDummy353 D R S_cls E))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb095AlphaDummy355 u S_cls))).fv ∪
                        ((synC1c)).fv) (by decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb095AlphaDummy353 D R S_cls E))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb095AlphaDummy355 u S_cls))).fv ∪
                        ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_360_ne_371 D R S_cls E)
                    (nb095_alphaDummy_363_ne_372 u S_cls) <| TAlphaVar.there
                    (nb095_alphaDummy_360_ne_369 D R S_cls E)
                    (nb095_alphaDummy_363_ne_370 u S_cls) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb095AlphaDummy353 D R S_cls E))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb095AlphaDummy355 u S_cls))).fv ∪
                        ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_361_ne_373 D R S_cls E)
                (nb095_alphaDummy_364_ne_374 u S_cls) <| TAlphaVar.there
                (nb095_alphaDummy_361_ne_369 D R S_cls E) (nb095_alphaDummy_364_ne_370 u S_cls) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_353_ne_357 D R S_cls E)
                (nb095_alphaDummy_355_ne_358 u S_cls) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_353_ne_357 D R S_cls E)
            (nb095_alphaDummy_355_ne_358 u S_cls) <| TAlphaVar.here _ _ _) <| TAlphaWff.neg <|
      TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_353_ne_357 D R S_cls E)
            (nb095_alphaDummy_355_ne_358 u S_cls) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb095_compact_envfresh_0264 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) (dv_S_f : f ∉ S_cls.fv) (dv_S_u : u ∉ S_cls.fv)
    (dv_S_x : x ∉ S_cls.fv) :
    TEnvFresh
      [((nb095AlphaDummy340 D R S_cls E), (nb095AlphaDummy342 u S_cls)),
        ((nb095AlphaDummy339 D R S_cls E), (nb095AlphaDummy341 u S_cls)),
        ((nb095AlphaDummy337 D R S_cls E), (nb095AlphaDummy338 u S_cls E)),
        ((nb095AlphaDummy335 D R S_cls E), (nb095AlphaDummy336 u S_cls E)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      ((synCcnv (synCdif S_cls (synCid)))).fv :=
  by
  exact
    (TEnvFresh.consFresh (nb095AlphaDummy340 D R S_cls E)
      (nb095AlphaDummy342 u S_cls) (nb095_wpp_notmem_0988 D R S_cls E)
      (nb095_wpp_notmem_0989 u S_cls) (TEnvFresh.consFresh (nb095AlphaDummy339 D R S_cls E)
        (nb095AlphaDummy341 u S_cls) (nb095_wpp_notmem_0990 D R S_cls E)
        (nb095_wpp_notmem_0991 u S_cls) (TEnvFresh.consFresh (nb095AlphaDummy337 D R S_cls E)
          (nb095AlphaDummy338 u S_cls E) (nb095_wpp_notmem_0992 D R S_cls E)
          (nb095_wpp_notmem_0993 u S_cls E)
          (TEnvFresh.consFresh (nb095AlphaDummy335 D R S_cls E)
            (nb095AlphaDummy336 u S_cls E) (nb095_wpp_notmem_0994 D R S_cls E)
            (nb095_wpp_notmem_0995 u S_cls E)
            (TEnvFresh.consFresh (nb095AlphaDummy001 D R S_cls E) u
              (nb095_wpp_notmem_1000 D R S_cls E) (nb095_wpp_notmem_1001 u S_cls dv_S_u)
              (TEnvFresh.consFresh (nb095AlphaDummy002 D R S_cls E) x
                (nb095_wpp_notmem_1002 D R S_cls E) (nb095_wpp_notmem_1003 x S_cls dv_S_x)
                (TEnvFresh.consFresh (nb095AlphaDummy000 D R S_cls E) f
                  (nb095_wpp_notmem_1004 D R S_cls E) (nb095_wpp_notmem_1005 S_cls f dv_S_f)
                  (TEnvFresh.nil ((synCcnv (synCdif S_cls (synCid)))).fv))))))))


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
