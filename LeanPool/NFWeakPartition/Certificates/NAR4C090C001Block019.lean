/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C090C001Block018

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C090C001Part056`. -/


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

theorem nb090_alphaDummy_002_ne_382 (A : Class) :
    (nb090AlphaDummy002 A) ≠ (nb090AlphaDummy382 A) := by
  unfold nb090AlphaDummy382
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0392 A) 1)

theorem nb090_alphaDummy_v_ne_384 (v : Var) : v ≠ (nb090AlphaDummy384 v) := by
  unfold nb090AlphaDummy384
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0394 v) 1)

theorem nb090_alphaDummy_002_ne_381 (A : Class) :
    (nb090AlphaDummy002 A) ≠ (nb090AlphaDummy381 A) := by
  unfold nb090AlphaDummy381
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0392 A) 0)

theorem nb090_alphaDummy_v_ne_383 (v : Var) : v ≠ (nb090AlphaDummy383 v) := by
  unfold nb090AlphaDummy383
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0394 v) 0)

theorem nb090_alphaDummy_002_ne_387 (A : Class) :
    (nb090AlphaDummy002 A) ≠ (nb090AlphaDummy387 A) := by
  unfold nb090AlphaDummy387
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0396 A) 0)

theorem nb090_alphaDummy_v_ne_388 (v : Var) : v ≠ (nb090AlphaDummy388 v) := by
  unfold nb090AlphaDummy388
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0397 v) 0)

theorem nb090_alphaDummy_002_ne_385 (A : Class) :
    (nb090AlphaDummy002 A) ≠ (nb090AlphaDummy385 A) := by
  unfold nb090AlphaDummy385
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0393 A) 0)

theorem nb090_alphaDummy_v_ne_386 (v : Var) : v ≠ (nb090AlphaDummy386 v) := by
  unfold nb090AlphaDummy386
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0395 v) 0)

theorem nb090_alphaDummy_002_ne_373 (A : Class) :
    (nb090AlphaDummy002 A) ≠ (nb090AlphaDummy373 A) := by
  unfold nb090AlphaDummy373
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0386 A) 0)

theorem nb090_alphaDummy_v_ne_374 (v : Var) : v ≠ (nb090AlphaDummy374 v) := by
  unfold nb090AlphaDummy374
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0389 v) 0)

theorem nb090_alphaDummy_002_ne_375 (A : Class) :
    (nb090AlphaDummy002 A) ≠ (nb090AlphaDummy375 A) := by
  unfold nb090AlphaDummy375
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0387 A) 0)

theorem nb090_alphaDummy_v_ne_376 (v : Var) : v ≠ (nb090AlphaDummy376 v) := by
  unfold nb090AlphaDummy376
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0390 v) 0)

theorem nb090_alphaDummy_002_ne_378 (A : Class) :
    (nb090AlphaDummy002 A) ≠ (nb090AlphaDummy378 A) := by
  unfold nb090AlphaDummy378
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0388 A) 1)

theorem nb090_alphaDummy_v_ne_380 (v : Var) : v ≠ (nb090AlphaDummy380 v) := by
  unfold nb090AlphaDummy380
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0391 v) 1)

theorem nb090_alphaDummy_002_ne_377 (A : Class) :
    (nb090AlphaDummy002 A) ≠ (nb090AlphaDummy377 A) := by
  unfold nb090AlphaDummy377
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0388 A) 0)

theorem nb090_alphaDummy_v_ne_379 (v : Var) : v ≠ (nb090AlphaDummy379 v) := by
  unfold nb090AlphaDummy379
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0391 v) 0)

theorem nb090_alphaDummy_002_ne_331 (A : Class) :
    (nb090AlphaDummy002 A) ≠ (nb090AlphaDummy331 A) := by
  unfold nb090AlphaDummy331
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0384 A) 0)

theorem nb090_alphaDummy_v_ne_332 (v h : Var) : v ≠ (nb090AlphaDummy332 v h) := by
  unfold nb090AlphaDummy332
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0385 v h) 0)

theorem nb090_alphaDummy_002_ne_329 (A : Class) :
    (nb090AlphaDummy002 A) ≠ (nb090AlphaDummy329 A) := by
  unfold nb090AlphaDummy329
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0382 A) 0)

theorem nb090_alphaDummy_v_ne_330 (v h : Var) : v ≠ (nb090AlphaDummy330 v h) := by
  unfold nb090AlphaDummy330
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0383 v h) 0)

theorem nb090_alphaDummy_382_ne_389 (A : Class) :
    (nb090AlphaDummy382 A) ≠ (nb090AlphaDummy389 A) := by
  unfold nb090AlphaDummy389
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0398 A) 0)

theorem nb090_alphaDummy_384_ne_391 (v : Var) :
    (nb090AlphaDummy384 v) ≠ (nb090AlphaDummy391 v) := by
  unfold nb090AlphaDummy391
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0399 v) 0)

theorem nb090_alphaDummy_382_ne_390 (A : Class) :
    (nb090AlphaDummy382 A) ≠ (nb090AlphaDummy390 A) := by
  unfold nb090AlphaDummy390
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0398 A) 1)

theorem nb090_alphaDummy_384_ne_392 (v : Var) :
    (nb090AlphaDummy384 v) ≠ (nb090AlphaDummy392 v) := by
  unfold nb090AlphaDummy392
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0399 v) 1)

theorem nb090_alphaDummy_389_ne_396 (A : Class) :
    (nb090AlphaDummy389 A) ≠ (nb090AlphaDummy396 A) := by
  unfold nb090AlphaDummy396
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0402 A) 1)

theorem nb090_alphaDummy_391_ne_399 (v : Var) :
    (nb090AlphaDummy391 v) ≠ (nb090AlphaDummy399 v) := by
  unfold nb090AlphaDummy399
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0403 v) 1)

theorem nb090_alphaDummy_389_ne_395 (A : Class) :
    (nb090AlphaDummy389 A) ≠ (nb090AlphaDummy395 A) := by
  unfold nb090AlphaDummy395
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0402 A) 0)

theorem nb090_alphaDummy_391_ne_398 (v : Var) :
    (nb090AlphaDummy391 v) ≠ (nb090AlphaDummy398 v) := by
  unfold nb090AlphaDummy398
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0403 v) 0)

theorem nb090_alphaDummy_389_ne_393 (A : Class) :
    (nb090AlphaDummy389 A) ≠ (nb090AlphaDummy393 A) := by
  unfold nb090AlphaDummy393
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0400 A) 0)

theorem nb090_alphaDummy_391_ne_394 (v : Var) :
    (nb090AlphaDummy391 v) ≠ (nb090AlphaDummy394 v) := by
  unfold nb090AlphaDummy394
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0401 v) 0)

theorem nb090_alphaDummy_396_ne_403 (A : Class) :
    (nb090AlphaDummy396 A) ≠ (nb090AlphaDummy403 A) := by
  unfold nb090AlphaDummy403
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0406 A) 0)

theorem nb090_alphaDummy_399_ne_404 (v : Var) :
    (nb090AlphaDummy399 v) ≠ (nb090AlphaDummy404 v) := by
  unfold nb090AlphaDummy404
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0407 v) 0)

theorem nb090_alphaDummy_396_ne_401 (A : Class) :
    (nb090AlphaDummy396 A) ≠ (nb090AlphaDummy401 A) := by
  unfold nb090AlphaDummy401
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0404 A) 0)

theorem nb090_alphaDummy_399_ne_402 (v : Var) :
    (nb090AlphaDummy399 v) ≠ (nb090AlphaDummy402 v) := by
  unfold nb090AlphaDummy402
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0405 v) 0)

theorem nb090_alphaDummy_397_ne_403 (A : Class) :
    (nb090AlphaDummy397 A) ≠ (nb090AlphaDummy403 A) := by
  unfold nb090AlphaDummy403
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0410 A) 0)

theorem nb090_alphaDummy_400_ne_404 (v : Var) :
    (nb090AlphaDummy400 v) ≠ (nb090AlphaDummy404 v) := by
  unfold nb090AlphaDummy404
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0411 v) 0)

theorem nb090_alphaDummy_397_ne_401 (A : Class) :
    (nb090AlphaDummy397 A) ≠ (nb090AlphaDummy401 A) := by
  unfold nb090AlphaDummy401
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0408 A) 0)

theorem nb090_alphaDummy_400_ne_402 (v : Var) :
    (nb090AlphaDummy400 v) ≠ (nb090AlphaDummy402 v) := by
  unfold nb090AlphaDummy402
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0409 v) 0)

theorem nb090_alphaDummy_396_ne_407 (A : Class) :
    (nb090AlphaDummy396 A) ≠ (nb090AlphaDummy407 A) := by
  unfold nb090AlphaDummy407
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0414 A) 0)

theorem nb090_alphaDummy_399_ne_408 (v : Var) :
    (nb090AlphaDummy399 v) ≠ (nb090AlphaDummy408 v) := by
  unfold nb090AlphaDummy408
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0415 v) 0)

theorem nb090_alphaDummy_396_ne_405 (A : Class) :
    (nb090AlphaDummy396 A) ≠ (nb090AlphaDummy405 A) := by
  unfold nb090AlphaDummy405
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0412 A) 0)

theorem nb090_alphaDummy_399_ne_406 (v : Var) :
    (nb090AlphaDummy399 v) ≠ (nb090AlphaDummy406 v) := by
  unfold nb090AlphaDummy406
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0413 v) 0)

theorem nb090_alphaDummy_397_ne_409 (A : Class) :
    (nb090AlphaDummy397 A) ≠ (nb090AlphaDummy409 A) := by
  unfold nb090AlphaDummy409
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0418 A) 0)

theorem nb090_alphaDummy_400_ne_410 (v : Var) :
    (nb090AlphaDummy400 v) ≠ (nb090AlphaDummy410 v) := by
  unfold nb090AlphaDummy410
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0419 v) 0)

theorem nb090_alphaDummy_397_ne_405 (A : Class) :
    (nb090AlphaDummy397 A) ≠ (nb090AlphaDummy405 A) := by
  unfold nb090AlphaDummy405
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0416 A) 0)

theorem nb090_alphaDummy_400_ne_406 (v : Var) :
    (nb090AlphaDummy400 v) ≠ (nb090AlphaDummy406 v) := by
  unfold nb090AlphaDummy406
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0417 v) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0033`. -/
@[expose]
noncomputable def nb090SplitAlpha0033 (v : Var) (u : Var) (A : Class) (h : Var)
    (dv_h_v : h ≠ v) :
    TAlphaWff
      [((nb090AlphaDummy387 A), (nb090AlphaDummy388 v)),
        ((nb090AlphaDummy385 A), (nb090AlphaDummy386 v)),
        ((nb090AlphaDummy373 A), (nb090AlphaDummy374 v)),
        ((nb090AlphaDummy375 A), (nb090AlphaDummy376 v)),
        ((nb090AlphaDummy378 A), (nb090AlphaDummy380 v)),
        ((nb090AlphaDummy377 A), (nb090AlphaDummy379 v)),
        ((nb090AlphaDummy331 A), (nb090AlphaDummy332 v h)),
        ((nb090AlphaDummy329 A), (nb090AlphaDummy330 v h)),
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
      TAlphaVar.there (nb090_alphaDummy_002_ne_331 A) (nb090_alphaDummy_v_ne_332 v h) <|
      TAlphaVar.there (nb090_alphaDummy_002_ne_329 A) (nb090_alphaDummy_v_ne_330 v h) <|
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

/-! Certificates from `NAR4C090C001Part057`. -/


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

theorem nb090_alphaDummy_382_ne_415 (A : Class) :
    (nb090AlphaDummy382 A) ≠ (nb090AlphaDummy415 A) := by
  unfold nb090AlphaDummy415
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0428 A) 0)

theorem nb090_alphaDummy_384_ne_416 (v : Var) :
    (nb090AlphaDummy384 v) ≠ (nb090AlphaDummy416 v) := by
  unfold nb090AlphaDummy416
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0429 v) 0)

theorem nb090_alphaDummy_382_ne_413 (A : Class) :
    (nb090AlphaDummy382 A) ≠ (nb090AlphaDummy413 A) := by
  unfold nb090AlphaDummy413
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0426 A) 0)

theorem nb090_alphaDummy_384_ne_414 (v : Var) :
    (nb090AlphaDummy384 v) ≠ (nb090AlphaDummy414 v) := by
  unfold nb090AlphaDummy414
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0427 v) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0034`. -/
@[expose]
noncomputable def nb090SplitAlpha0034 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy415 A), (nb090AlphaDummy416 v)),
        ((nb090AlphaDummy413 A), (nb090AlphaDummy414 v)),
        ((nb090AlphaDummy382 A), (nb090AlphaDummy384 v)),
        ((nb090AlphaDummy381 A), (nb090AlphaDummy383 v)),
        ((nb090AlphaDummy411 A), (nb090AlphaDummy412 v)),
        ((nb090AlphaDummy385 A), (nb090AlphaDummy386 v)),
        ((nb090AlphaDummy373 A), (nb090AlphaDummy374 v)),
        ((nb090AlphaDummy375 A), (nb090AlphaDummy376 v)),
        ((nb090AlphaDummy378 A), (nb090AlphaDummy380 v)),
        ((nb090AlphaDummy377 A), (nb090AlphaDummy379 v)),
        ((nb090AlphaDummy331 A), (nb090AlphaDummy332 v h)),
        ((nb090AlphaDummy329 A), (nb090AlphaDummy330 v h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy415 A))
          (synCphi (Class.cv (nb090AlphaDummy382 A)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy415 A))
            (synCphi (Class.cv (nb090AlphaDummy382 A))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy416 v))
          (synCphi (Class.cv (nb090AlphaDummy384 v)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy416 v))
            (synCphi (Class.cv (nb090AlphaDummy384 v)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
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

theorem nb090_wpp_notmem_1090 (A : Class) : (nb090AlphaDummy373 A) ∉ ((synC2nd)).fv :=
  by simpa only [nb090AlphaDummy373, fv_syn_c2nd] using (nb090_compact_fv_empty_0300 A)

theorem nb090_wpp_notmem_1091 (v : Var) : (nb090AlphaDummy374 v) ∉ ((synC2nd)).fv :=
  by simpa only [nb090AlphaDummy374, fv_syn_c2nd] using (nb090_compact_fv_empty_0301 v)

theorem nb090_wpp_notmem_1092 (A : Class) : (nb090AlphaDummy375 A) ∉ ((synC2nd)).fv :=
  by simpa only [nb090AlphaDummy375, fv_syn_c2nd] using (nb090_compact_fv_empty_0302 A)

theorem nb090_wpp_notmem_1093 (v : Var) : (nb090AlphaDummy376 v) ∉ ((synC2nd)).fv :=
  by simpa only [nb090AlphaDummy376, fv_syn_c2nd] using (nb090_compact_fv_empty_0303 v)

theorem nb090_wpp_notmem_1094 (A : Class) : (nb090AlphaDummy378 A) ∉ ((synC2nd)).fv :=
  by simpa only [nb090AlphaDummy378, fv_syn_c2nd] using (nb090_compact_fv_empty_0304 A)

theorem nb090_wpp_notmem_1095 (v : Var) : (nb090AlphaDummy380 v) ∉ ((synC2nd)).fv :=
  by simpa only [nb090AlphaDummy380, fv_syn_c2nd] using (nb090_compact_fv_empty_0305 v)

theorem nb090_wpp_notmem_1096 (A : Class) : (nb090AlphaDummy377 A) ∉ ((synC2nd)).fv :=
  by simpa only [nb090AlphaDummy377, fv_syn_c2nd] using (nb090_compact_fv_empty_0306 A)

theorem nb090_wpp_notmem_1097 (v : Var) : (nb090AlphaDummy379 v) ∉ ((synC2nd)).fv :=
  by simpa only [nb090AlphaDummy379, fv_syn_c2nd] using (nb090_compact_fv_empty_0307 v)

theorem nb090_wpp_notmem_1098 (A : Class) : (nb090AlphaDummy331 A) ∉ ((synC2nd)).fv :=
  by simpa only [nb090AlphaDummy331, fv_syn_c2nd] using (nb090_compact_fv_empty_0250 A)

theorem nb090_wpp_notmem_1099 (v : Var) (h : Var) :
    (nb090AlphaDummy332 v h) ∉ ((synC2nd)).fv := by
  simpa only [nb090AlphaDummy332, fv_syn_c2nd] using (nb090_compact_fv_empty_0251 v h)

theorem nb090_wpp_notmem_1100 (A : Class) : (nb090AlphaDummy329 A) ∉ ((synC2nd)).fv :=
  by simpa only [nb090AlphaDummy329, fv_syn_c2nd] using (nb090_compact_fv_empty_0252 A)

theorem nb090_wpp_notmem_1101 (v : Var) (h : Var) :
    (nb090AlphaDummy330 v h) ∉ ((synC2nd)).fv := by
  simpa only [nb090AlphaDummy330, fv_syn_c2nd] using (nb090_compact_fv_empty_0253 v h)

theorem nb090_compact_envfresh_0124 (v : Var) (u : Var) (A : Class) (h : Var) :
    TEnvFresh
      [((nb090AlphaDummy373 A), (nb090AlphaDummy374 v)),
        ((nb090AlphaDummy375 A), (nb090AlphaDummy376 v)),
        ((nb090AlphaDummy378 A), (nb090AlphaDummy380 v)),
        ((nb090AlphaDummy377 A), (nb090AlphaDummy379 v)),
        ((nb090AlphaDummy331 A), (nb090AlphaDummy332 v h)),
        ((nb090AlphaDummy329 A), (nb090AlphaDummy330 v h)),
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
            (TEnvFresh.consFresh (nb090AlphaDummy331 A) (nb090AlphaDummy332 v h)
              (nb090_wpp_notmem_1098 A) (nb090_wpp_notmem_1099 v h)
              (TEnvFresh.consFresh (nb090AlphaDummy329 A) (nb090AlphaDummy330 v h)
                (nb090_wpp_notmem_1100 A) (nb090_wpp_notmem_1101 v h)
                (TEnvFresh.consFresh (nb090AlphaDummy000 A) h (nb090_wpp_notmem_0846 A)
                  (nb090_wpp_notmem_0847 h) (TEnvFresh.consFresh (nb090AlphaDummy002 A) v
                    (nb090_wpp_notmem_0848 A) (nb090_wpp_notmem_0849 v)
                    (TEnvFresh.consFresh (nb090AlphaDummy001 A) u
                      (nb090_wpp_notmem_0850 A) (nb090_wpp_notmem_0851 u)
                      (TEnvFresh.consFresh (nb090AlphaDummy003 A)
                        (nb090AlphaDummy004 v u A h) (nb090_wpp_notmem_0852 A)
                        (nb090_wpp_notmem_0853 v u A h)
                        (TEnvFresh.nil ((synC2nd)).fv)))))))))))

/-- Checked nominal proof certificate identified upstream as `nb090_wpp_refl_0124`. -/
@[expose]
noncomputable def nb090WppRefl0124 (v : Var) (u : Var) (A : Class) (h : Var) :
    TReflOn
      [((nb090AlphaDummy373 A), (nb090AlphaDummy374 v)),
        ((nb090AlphaDummy375 A), (nb090AlphaDummy376 v)),
        ((nb090AlphaDummy378 A), (nb090AlphaDummy380 v)),
        ((nb090AlphaDummy377 A), (nb090AlphaDummy379 v)),
        ((nb090AlphaDummy331 A), (nb090AlphaDummy332 v h)),
        ((nb090AlphaDummy329 A), (nb090AlphaDummy330 v h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      ((synC2nd)).fv :=
  TEnvFresh.reflOn (nb090_compact_envfresh_0124 v u A h)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
