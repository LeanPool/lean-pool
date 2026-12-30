/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C095M3Part021

/-! NF weak partition development: NAR4H5C095M3Part022. -/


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

theorem nb095_alphaDummy_385_ne_394 (D R S_cls E : Class) :
    (nb095AlphaDummy385 D R S_cls E) ≠ (nb095AlphaDummy394 D R S_cls E) := by
  unfold nb095AlphaDummy394
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0394 D R S_cls E) 1)

theorem nb095_alphaDummy_388_ne_396 (f : Var) :
    (nb095AlphaDummy388 f) ≠ (nb095AlphaDummy396 f) := by
  unfold nb095AlphaDummy396
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0396 f) 1)

theorem nb095_alphaDummy_385_ne_393 (D R S_cls E : Class) :
    (nb095AlphaDummy385 D R S_cls E) ≠ (nb095AlphaDummy393 D R S_cls E) := by
  unfold nb095AlphaDummy393
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0394 D R S_cls E) 0)

theorem nb095_alphaDummy_388_ne_395 (f : Var) :
    (nb095AlphaDummy388 f) ≠ (nb095AlphaDummy395 f) := by
  unfold nb095AlphaDummy395
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0396 f) 0)

theorem nb095_alphaDummy_385_ne_399 (D R S_cls E : Class) :
    (nb095AlphaDummy385 D R S_cls E) ≠ (nb095AlphaDummy399 D R S_cls E) := by
  unfold nb095AlphaDummy399
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0398 D R S_cls E) 0)

theorem nb095_alphaDummy_388_ne_400 (f : Var) :
    (nb095AlphaDummy388 f) ≠ (nb095AlphaDummy400 f) := by
  unfold nb095AlphaDummy400
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0399 f) 0)

theorem nb095_alphaDummy_385_ne_397 (D R S_cls E : Class) :
    (nb095AlphaDummy385 D R S_cls E) ≠ (nb095AlphaDummy397 D R S_cls E) := by
  unfold nb095AlphaDummy397
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0395 D R S_cls E) 0)

theorem nb095_alphaDummy_388_ne_398 (f : Var) :
    (nb095AlphaDummy388 f) ≠ (nb095AlphaDummy398 f) := by
  unfold nb095AlphaDummy398
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0397 f) 0)

theorem nb095_alphaDummy_394_ne_401 (D R S_cls E : Class) :
    (nb095AlphaDummy394 D R S_cls E) ≠ (nb095AlphaDummy401 D R S_cls E) := by
  unfold nb095AlphaDummy401
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0400 D R S_cls E) 0)

theorem nb095_alphaDummy_396_ne_403 (f : Var) :
    (nb095AlphaDummy396 f) ≠ (nb095AlphaDummy403 f) := by
  unfold nb095AlphaDummy403
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0401 f) 0)

theorem nb095_alphaDummy_394_ne_402 (D R S_cls E : Class) :
    (nb095AlphaDummy394 D R S_cls E) ≠ (nb095AlphaDummy402 D R S_cls E) := by
  unfold nb095AlphaDummy402
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0400 D R S_cls E) 1)

theorem nb095_alphaDummy_396_ne_404 (f : Var) :
    (nb095AlphaDummy396 f) ≠ (nb095AlphaDummy404 f) := by
  unfold nb095AlphaDummy404
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0401 f) 1)

theorem nb095_alphaDummy_401_ne_408 (D R S_cls E : Class) :
    (nb095AlphaDummy401 D R S_cls E) ≠ (nb095AlphaDummy408 D R S_cls E) := by
  unfold nb095AlphaDummy408
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0404 D R S_cls E) 1)

theorem nb095_alphaDummy_403_ne_411 (f : Var) :
    (nb095AlphaDummy403 f) ≠ (nb095AlphaDummy411 f) := by
  unfold nb095AlphaDummy411
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0405 f) 1)

theorem nb095_alphaDummy_401_ne_407 (D R S_cls E : Class) :
    (nb095AlphaDummy401 D R S_cls E) ≠ (nb095AlphaDummy407 D R S_cls E) := by
  unfold nb095AlphaDummy407
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0404 D R S_cls E) 0)

theorem nb095_alphaDummy_403_ne_410 (f : Var) :
    (nb095AlphaDummy403 f) ≠ (nb095AlphaDummy410 f) := by
  unfold nb095AlphaDummy410
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0405 f) 0)

theorem nb095_alphaDummy_401_ne_405 (D R S_cls E : Class) :
    (nb095AlphaDummy401 D R S_cls E) ≠ (nb095AlphaDummy405 D R S_cls E) := by
  unfold nb095AlphaDummy405
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0402 D R S_cls E) 0)

theorem nb095_alphaDummy_403_ne_406 (f : Var) :
    (nb095AlphaDummy403 f) ≠ (nb095AlphaDummy406 f) := by
  unfold nb095AlphaDummy406
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0403 f) 0)

theorem nb095_alphaDummy_408_ne_415 (D R S_cls E : Class) :
    (nb095AlphaDummy408 D R S_cls E) ≠ (nb095AlphaDummy415 D R S_cls E) := by
  unfold nb095AlphaDummy415
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0408 D R S_cls E) 0)

theorem nb095_alphaDummy_411_ne_416 (f : Var) :
    (nb095AlphaDummy411 f) ≠ (nb095AlphaDummy416 f) := by
  unfold nb095AlphaDummy416
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0409 f) 0)

theorem nb095_alphaDummy_408_ne_413 (D R S_cls E : Class) :
    (nb095AlphaDummy408 D R S_cls E) ≠ (nb095AlphaDummy413 D R S_cls E) := by
  unfold nb095AlphaDummy413
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0406 D R S_cls E) 0)

theorem nb095_alphaDummy_411_ne_414 (f : Var) :
    (nb095AlphaDummy411 f) ≠ (nb095AlphaDummy414 f) := by
  unfold nb095AlphaDummy414
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0407 f) 0)

theorem nb095_alphaDummy_409_ne_415 (D R S_cls E : Class) :
    (nb095AlphaDummy409 D R S_cls E) ≠ (nb095AlphaDummy415 D R S_cls E) := by
  unfold nb095AlphaDummy415
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0412 D R S_cls E) 0)

theorem nb095_alphaDummy_412_ne_416 (f : Var) :
    (nb095AlphaDummy412 f) ≠ (nb095AlphaDummy416 f) := by
  unfold nb095AlphaDummy416
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0413 f) 0)

theorem nb095_alphaDummy_409_ne_413 (D R S_cls E : Class) :
    (nb095AlphaDummy409 D R S_cls E) ≠ (nb095AlphaDummy413 D R S_cls E) := by
  unfold nb095AlphaDummy413
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0410 D R S_cls E) 0)

theorem nb095_alphaDummy_412_ne_414 (f : Var) :
    (nb095AlphaDummy412 f) ≠ (nb095AlphaDummy414 f) := by
  unfold nb095AlphaDummy414
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0411 f) 0)

theorem nb095_alphaDummy_408_ne_419 (D R S_cls E : Class) :
    (nb095AlphaDummy408 D R S_cls E) ≠ (nb095AlphaDummy419 D R S_cls E) := by
  unfold nb095AlphaDummy419
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0416 D R S_cls E) 0)

theorem nb095_alphaDummy_411_ne_420 (f : Var) :
    (nb095AlphaDummy411 f) ≠ (nb095AlphaDummy420 f) := by
  unfold nb095AlphaDummy420
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0417 f) 0)

theorem nb095_alphaDummy_408_ne_417 (D R S_cls E : Class) :
    (nb095AlphaDummy408 D R S_cls E) ≠ (nb095AlphaDummy417 D R S_cls E) := by
  unfold nb095AlphaDummy417
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0414 D R S_cls E) 0)

theorem nb095_alphaDummy_411_ne_418 (f : Var) :
    (nb095AlphaDummy411 f) ≠ (nb095AlphaDummy418 f) := by
  unfold nb095AlphaDummy418
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0415 f) 0)

theorem nb095_alphaDummy_409_ne_421 (D R S_cls E : Class) :
    (nb095AlphaDummy409 D R S_cls E) ≠ (nb095AlphaDummy421 D R S_cls E) := by
  unfold nb095AlphaDummy421
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0420 D R S_cls E) 0)

theorem nb095_alphaDummy_412_ne_422 (f : Var) :
    (nb095AlphaDummy412 f) ≠ (nb095AlphaDummy422 f) := by
  unfold nb095AlphaDummy422
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0421 f) 0)

theorem nb095_alphaDummy_409_ne_417 (D R S_cls E : Class) :
    (nb095AlphaDummy409 D R S_cls E) ≠ (nb095AlphaDummy417 D R S_cls E) := by
  unfold nb095AlphaDummy417
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0418 D R S_cls E) 0)

theorem nb095_alphaDummy_412_ne_418 (f : Var) :
    (nb095AlphaDummy412 f) ≠ (nb095AlphaDummy418 f) := by
  unfold nb095AlphaDummy418
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0419 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0037`. -/
@[expose]
noncomputable def nb095SplitAlpha0037 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy399 D R S_cls E), (nb095AlphaDummy400 f)),
        ((nb095AlphaDummy397 D R S_cls E), (nb095AlphaDummy398 f)),
        ((nb095AlphaDummy386 D R S_cls E), (nb095AlphaDummy389 f)),
        ((nb095AlphaDummy385 D R S_cls E), (nb095AlphaDummy388 f)),
        ((nb095AlphaDummy391 D R S_cls E), (nb095AlphaDummy392 f)),
        ((nb095AlphaDummy383 D R S_cls E), (nb095AlphaDummy384 f)),
        ((nb095AlphaDummy381 D R S_cls E), (nb095AlphaDummy382 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy399 D R S_cls E))
          (Class.cab (nb095AlphaDummy393 D R S_cls E)
            (synWrex (nb095AlphaDummy394 D R S_cls E)
              (Class.cv (nb095AlphaDummy385 D R S_cls E))
              (Wff.classEq (Class.cv (nb095AlphaDummy393 D R S_cls E))
                (synCphi (Class.cv (nb095AlphaDummy394 D R S_cls E))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy399 D R S_cls E))
            (Class.cab (nb095AlphaDummy393 D R S_cls E)
              (synWrex (nb095AlphaDummy394 D R S_cls E)
                (Class.cv (nb095AlphaDummy385 D R S_cls E))
                (Wff.classEq (Class.cv (nb095AlphaDummy393 D R S_cls E))
                  (synCphi (Class.cv (nb095AlphaDummy394 D R S_cls E)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy400 f))
          (Class.cab (nb095AlphaDummy395 f)
            (synWrex (nb095AlphaDummy396 f) (Class.cv (nb095AlphaDummy388 f))
              (Wff.classEq (Class.cv (nb095AlphaDummy395 f))
                (synCphi (Class.cv (nb095AlphaDummy396 f))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy400 f))
            (Class.cab (nb095AlphaDummy395 f)
              (synWrex (nb095AlphaDummy396 f) (Class.cv (nb095AlphaDummy388 f))
                (Wff.classEq (Class.cv (nb095AlphaDummy395 f))
                  (synCphi (Class.cv (nb095AlphaDummy396 f))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_385_ne_394 D R S_cls E) (nb095_alphaDummy_388_ne_396 f) <|
      TAlphaVar.there (nb095_alphaDummy_385_ne_393 D R S_cls E) (nb095_alphaDummy_388_ne_395 f) <|
      TAlphaVar.there (nb095_alphaDummy_385_ne_399 D R S_cls E) (nb095_alphaDummy_388_ne_400 f) <|
      TAlphaVar.there (nb095_alphaDummy_385_ne_397 D R S_cls E) (nb095_alphaDummy_388_ne_398 f) <|
      TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb095AlphaDummy000 D R S_cls E)))).fv ∪ ((synCcnv
            (synCcnv (Class.cv (nb095AlphaDummy000 D R S_cls E))))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv f))).fv ∪ ((synCcnv (synCcnv (Class.cv f)))).fv)
            (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy385 D R S_cls E))).fv ∪ ((Class.cv
            (nb095AlphaDummy386 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy388 f))).fv ∪ ((Class.cv (nb095AlphaDummy389
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_394_ne_401 D R S_cls E) (nb095_alphaDummy_396_ne_403 f) <|
      TAlphaVar.there (nb095_alphaDummy_394_ne_402 D R S_cls E) (nb095_alphaDummy_396_ne_404 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy394 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy396 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_401_ne_408 D R S_cls E)
                (nb095_alphaDummy_403_ne_411 f) <| TAlphaVar.there
                (nb095_alphaDummy_401_ne_407 D R S_cls E) (nb095_alphaDummy_403_ne_410 f) <|
              TAlphaVar.there (nb095_alphaDummy_401_ne_405 D R S_cls E)
                (nb095_alphaDummy_403_ne_406 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb095_alphaDummy_408_ne_415 D R S_cls E)
                        (nb095_alphaDummy_411_ne_416 f) <| TAlphaVar.there
                        (nb095_alphaDummy_408_ne_413 D R S_cls E) (nb095_alphaDummy_411_ne_414 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb095AlphaDummy401 D R S_cls E))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb095AlphaDummy403 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_409_ne_415 D R S_cls E)
                    (nb095_alphaDummy_412_ne_416 f) <| TAlphaVar.there
                    (nb095_alphaDummy_409_ne_413 D R S_cls E) (nb095_alphaDummy_412_ne_414 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy401 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy403 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy401 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy403 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_408_ne_419 D R S_cls E)
                (nb095_alphaDummy_411_ne_420 f) <| TAlphaVar.there
                (nb095_alphaDummy_408_ne_417 D R S_cls E) (nb095_alphaDummy_411_ne_418 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy401 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy403 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_409_ne_421 D R S_cls E)
            (nb095_alphaDummy_412_ne_422 f) <| TAlphaVar.there
            (nb095_alphaDummy_409_ne_417 D R S_cls E) (nb095_alphaDummy_412_ne_418 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_401_ne_405 D R S_cls E)
            (nb095_alphaDummy_403_ne_406 f) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_401_ne_405 D R S_cls E) (nb095_alphaDummy_403_ne_406 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_401_ne_405 D R S_cls E) (nb095_alphaDummy_403_ne_406 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb095_alphaDummy_394_ne_427 (D R S_cls E : Class) :
    (nb095AlphaDummy394 D R S_cls E) ≠ (nb095AlphaDummy427 D R S_cls E) := by
  unfold nb095AlphaDummy427
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0430 D R S_cls E) 0)

theorem nb095_alphaDummy_396_ne_428 (f : Var) :
    (nb095AlphaDummy396 f) ≠ (nb095AlphaDummy428 f) := by
  unfold nb095AlphaDummy428
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0431 f) 0)

theorem nb095_alphaDummy_394_ne_425 (D R S_cls E : Class) :
    (nb095AlphaDummy394 D R S_cls E) ≠ (nb095AlphaDummy425 D R S_cls E) := by
  unfold nb095AlphaDummy425
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0428 D R S_cls E) 0)

theorem nb095_alphaDummy_396_ne_426 (f : Var) :
    (nb095AlphaDummy396 f) ≠ (nb095AlphaDummy426 f) := by
  unfold nb095AlphaDummy426
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0429 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0038`. -/
@[expose]
noncomputable def nb095SplitAlpha0038 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy425 D R S_cls E), (nb095AlphaDummy426 f)),
        ((nb095AlphaDummy394 D R S_cls E), (nb095AlphaDummy396 f)),
        ((nb095AlphaDummy393 D R S_cls E), (nb095AlphaDummy395 f)),
        ((nb095AlphaDummy423 D R S_cls E), (nb095AlphaDummy424 f)),
        ((nb095AlphaDummy397 D R S_cls E), (nb095AlphaDummy398 f)),
        ((nb095AlphaDummy386 D R S_cls E), (nb095AlphaDummy389 f)),
        ((nb095AlphaDummy385 D R S_cls E), (nb095AlphaDummy388 f)),
        ((nb095AlphaDummy391 D R S_cls E), (nb095AlphaDummy392 f)),
        ((nb095AlphaDummy383 D R S_cls E), (nb095AlphaDummy384 f)),
        ((nb095AlphaDummy381 D R S_cls E), (nb095AlphaDummy382 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy425 D R S_cls E))
          (synCcompl (synCphi (Class.cv (nb095AlphaDummy394 D R S_cls E))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy425 D R S_cls E))
            (synCcompl (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy426 f))
          (synCcompl (synCphi (Class.cv (nb095AlphaDummy396 f))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy426 f))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_394_ne_401 D R S_cls E)
            (nb095_alphaDummy_396_ne_403 f) <| TAlphaVar.there
            (nb095_alphaDummy_394_ne_402 D R S_cls E) (nb095_alphaDummy_396_ne_404 f) <|
          TAlphaVar.there (nb095_alphaDummy_394_ne_427 D R S_cls E)
            (nb095_alphaDummy_396_ne_428 f) <| TAlphaVar.there
            (nb095_alphaDummy_394_ne_425 D R S_cls E) (nb095_alphaDummy_396_ne_426 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb095AlphaDummy394 D R S_cls E))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb095AlphaDummy396 f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_401_ne_408 D R S_cls E)
                    (nb095_alphaDummy_403_ne_411 f) <| TAlphaVar.there
                    (nb095_alphaDummy_401_ne_407 D R S_cls E) (nb095_alphaDummy_403_ne_410 f) <|
                  TAlphaVar.there (nb095_alphaDummy_401_ne_405 D R S_cls E)
                    (nb095_alphaDummy_403_ne_406 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there
                            (nb095_alphaDummy_408_ne_415 D R S_cls E)
                            (nb095_alphaDummy_411_ne_416 f) <| TAlphaVar.there
                            (nb095_alphaDummy_408_ne_413 D R S_cls E)
                            (nb095_alphaDummy_411_ne_414 f) <| TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb095AlphaDummy401 D R S_cls E))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb095AlphaDummy403 f))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_409_ne_415 D R S_cls E)
                        (nb095_alphaDummy_412_ne_416 f) <| TAlphaVar.there
                        (nb095_alphaDummy_409_ne_413 D R S_cls E) (nb095_alphaDummy_412_ne_414 f) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb095AlphaDummy401 D R S_cls E))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb095AlphaDummy403 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb095AlphaDummy401 D R S_cls E))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb095AlphaDummy403 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_408_ne_419 D R S_cls E)
                    (nb095_alphaDummy_411_ne_420 f) <| TAlphaVar.there
                    (nb095_alphaDummy_408_ne_417 D R S_cls E) (nb095_alphaDummy_411_ne_418 f) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb095AlphaDummy401 D R S_cls E))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb095AlphaDummy403 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_409_ne_421 D R S_cls E)
                (nb095_alphaDummy_412_ne_422 f) <| TAlphaVar.there
                (nb095_alphaDummy_409_ne_417 D R S_cls E) (nb095_alphaDummy_412_ne_418 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_401_ne_405 D R S_cls E)
                (nb095_alphaDummy_403_ne_406 f) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_401_ne_405 D R S_cls E)
            (nb095_alphaDummy_403_ne_406 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.neg <|
      TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_401_ne_405 D R S_cls E)
            (nb095_alphaDummy_403_ne_406 f) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb095_alphaDummy_385_ne_430 (D R S_cls E : Class) :
    (nb095AlphaDummy385 D R S_cls E) ≠ (nb095AlphaDummy430 D R S_cls E) := by
  unfold nb095AlphaDummy430
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0432 D R S_cls E) 1)

theorem nb095_alphaDummy_388_ne_432 (f : Var) :
    (nb095AlphaDummy388 f) ≠ (nb095AlphaDummy432 f) := by
  unfold nb095AlphaDummy432
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0434 f) 1)

theorem nb095_alphaDummy_385_ne_429 (D R S_cls E : Class) :
    (nb095AlphaDummy385 D R S_cls E) ≠ (nb095AlphaDummy429 D R S_cls E) := by
  unfold nb095AlphaDummy429
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0432 D R S_cls E) 0)

theorem nb095_alphaDummy_388_ne_431 (f : Var) :
    (nb095AlphaDummy388 f) ≠ (nb095AlphaDummy431 f) := by
  unfold nb095AlphaDummy431
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0434 f) 0)

theorem nb095_alphaDummy_385_ne_435 (D R S_cls E : Class) :
    (nb095AlphaDummy385 D R S_cls E) ≠ (nb095AlphaDummy435 D R S_cls E) := by
  unfold nb095AlphaDummy435
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0436 D R S_cls E) 0)

theorem nb095_alphaDummy_388_ne_436 (f : Var) :
    (nb095AlphaDummy388 f) ≠ (nb095AlphaDummy436 f) := by
  unfold nb095AlphaDummy436
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0437 f) 0)

theorem nb095_alphaDummy_385_ne_433 (D R S_cls E : Class) :
    (nb095AlphaDummy385 D R S_cls E) ≠ (nb095AlphaDummy433 D R S_cls E) := by
  unfold nb095AlphaDummy433
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0433 D R S_cls E) 0)

theorem nb095_alphaDummy_388_ne_434 (f : Var) :
    (nb095AlphaDummy388 f) ≠ (nb095AlphaDummy434 f) := by
  unfold nb095AlphaDummy434
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0435 f) 0)

theorem nb095_alphaDummy_430_ne_437 (D R S_cls E : Class) :
    (nb095AlphaDummy430 D R S_cls E) ≠ (nb095AlphaDummy437 D R S_cls E) := by
  unfold nb095AlphaDummy437
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0438 D R S_cls E) 0)

theorem nb095_alphaDummy_432_ne_439 (f : Var) :
    (nb095AlphaDummy432 f) ≠ (nb095AlphaDummy439 f) := by
  unfold nb095AlphaDummy439
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0439 f) 0)

theorem nb095_alphaDummy_430_ne_438 (D R S_cls E : Class) :
    (nb095AlphaDummy430 D R S_cls E) ≠ (nb095AlphaDummy438 D R S_cls E) := by
  unfold nb095AlphaDummy438
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0438 D R S_cls E) 1)

theorem nb095_alphaDummy_432_ne_440 (f : Var) :
    (nb095AlphaDummy432 f) ≠ (nb095AlphaDummy440 f) := by
  unfold nb095AlphaDummy440
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0439 f) 1)

theorem nb095_alphaDummy_437_ne_444 (D R S_cls E : Class) :
    (nb095AlphaDummy437 D R S_cls E) ≠ (nb095AlphaDummy444 D R S_cls E) := by
  unfold nb095AlphaDummy444
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0442 D R S_cls E) 1)

theorem nb095_alphaDummy_439_ne_447 (f : Var) :
    (nb095AlphaDummy439 f) ≠ (nb095AlphaDummy447 f) := by
  unfold nb095AlphaDummy447
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0443 f) 1)

theorem nb095_alphaDummy_437_ne_443 (D R S_cls E : Class) :
    (nb095AlphaDummy437 D R S_cls E) ≠ (nb095AlphaDummy443 D R S_cls E) := by
  unfold nb095AlphaDummy443
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0442 D R S_cls E) 0)

theorem nb095_alphaDummy_439_ne_446 (f : Var) :
    (nb095AlphaDummy439 f) ≠ (nb095AlphaDummy446 f) := by
  unfold nb095AlphaDummy446
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0443 f) 0)

theorem nb095_alphaDummy_437_ne_441 (D R S_cls E : Class) :
    (nb095AlphaDummy437 D R S_cls E) ≠ (nb095AlphaDummy441 D R S_cls E) := by
  unfold nb095AlphaDummy441
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0440 D R S_cls E) 0)

theorem nb095_alphaDummy_439_ne_442 (f : Var) :
    (nb095AlphaDummy439 f) ≠ (nb095AlphaDummy442 f) := by
  unfold nb095AlphaDummy442
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0441 f) 0)

theorem nb095_alphaDummy_444_ne_451 (D R S_cls E : Class) :
    (nb095AlphaDummy444 D R S_cls E) ≠ (nb095AlphaDummy451 D R S_cls E) := by
  unfold nb095AlphaDummy451
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0446 D R S_cls E) 0)

theorem nb095_alphaDummy_447_ne_452 (f : Var) :
    (nb095AlphaDummy447 f) ≠ (nb095AlphaDummy452 f) := by
  unfold nb095AlphaDummy452
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0447 f) 0)

theorem nb095_alphaDummy_444_ne_449 (D R S_cls E : Class) :
    (nb095AlphaDummy444 D R S_cls E) ≠ (nb095AlphaDummy449 D R S_cls E) := by
  unfold nb095AlphaDummy449
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0444 D R S_cls E) 0)

theorem nb095_alphaDummy_447_ne_450 (f : Var) :
    (nb095AlphaDummy447 f) ≠ (nb095AlphaDummy450 f) := by
  unfold nb095AlphaDummy450
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0445 f) 0)

theorem nb095_alphaDummy_445_ne_451 (D R S_cls E : Class) :
    (nb095AlphaDummy445 D R S_cls E) ≠ (nb095AlphaDummy451 D R S_cls E) := by
  unfold nb095AlphaDummy451
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0450 D R S_cls E) 0)

theorem nb095_alphaDummy_448_ne_452 (f : Var) :
    (nb095AlphaDummy448 f) ≠ (nb095AlphaDummy452 f) := by
  unfold nb095AlphaDummy452
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0451 f) 0)

theorem nb095_alphaDummy_445_ne_449 (D R S_cls E : Class) :
    (nb095AlphaDummy445 D R S_cls E) ≠ (nb095AlphaDummy449 D R S_cls E) := by
  unfold nb095AlphaDummy449
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0448 D R S_cls E) 0)

theorem nb095_alphaDummy_448_ne_450 (f : Var) :
    (nb095AlphaDummy448 f) ≠ (nb095AlphaDummy450 f) := by
  unfold nb095AlphaDummy450
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0449 f) 0)

theorem nb095_alphaDummy_444_ne_455 (D R S_cls E : Class) :
    (nb095AlphaDummy444 D R S_cls E) ≠ (nb095AlphaDummy455 D R S_cls E) := by
  unfold nb095AlphaDummy455
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0454 D R S_cls E) 0)

theorem nb095_alphaDummy_447_ne_456 (f : Var) :
    (nb095AlphaDummy447 f) ≠ (nb095AlphaDummy456 f) := by
  unfold nb095AlphaDummy456
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0455 f) 0)

theorem nb095_alphaDummy_444_ne_453 (D R S_cls E : Class) :
    (nb095AlphaDummy444 D R S_cls E) ≠ (nb095AlphaDummy453 D R S_cls E) := by
  unfold nb095AlphaDummy453
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0452 D R S_cls E) 0)

theorem nb095_alphaDummy_447_ne_454 (f : Var) :
    (nb095AlphaDummy447 f) ≠ (nb095AlphaDummy454 f) := by
  unfold nb095AlphaDummy454
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0453 f) 0)

theorem nb095_alphaDummy_445_ne_457 (D R S_cls E : Class) :
    (nb095AlphaDummy445 D R S_cls E) ≠ (nb095AlphaDummy457 D R S_cls E) := by
  unfold nb095AlphaDummy457
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0458 D R S_cls E) 0)

theorem nb095_alphaDummy_448_ne_458 (f : Var) :
    (nb095AlphaDummy448 f) ≠ (nb095AlphaDummy458 f) := by
  unfold nb095AlphaDummy458
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0459 f) 0)

theorem nb095_alphaDummy_445_ne_453 (D R S_cls E : Class) :
    (nb095AlphaDummy445 D R S_cls E) ≠ (nb095AlphaDummy453 D R S_cls E) := by
  unfold nb095AlphaDummy453
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0456 D R S_cls E) 0)

theorem nb095_alphaDummy_448_ne_454 (f : Var) :
    (nb095AlphaDummy448 f) ≠ (nb095AlphaDummy454 f) := by
  unfold nb095AlphaDummy454
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0457 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0039`. -/
@[expose]
noncomputable def nb095SplitAlpha0039 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy435 D R S_cls E), (nb095AlphaDummy436 f)),
        ((nb095AlphaDummy433 D R S_cls E), (nb095AlphaDummy434 f)),
        ((nb095AlphaDummy387 D R S_cls E), (nb095AlphaDummy390 f)),
        ((nb095AlphaDummy386 D R S_cls E), (nb095AlphaDummy389 f)),
        ((nb095AlphaDummy385 D R S_cls E), (nb095AlphaDummy388 f)),
        ((nb095AlphaDummy391 D R S_cls E), (nb095AlphaDummy392 f)),
        ((nb095AlphaDummy383 D R S_cls E), (nb095AlphaDummy384 f)),
        ((nb095AlphaDummy381 D R S_cls E), (nb095AlphaDummy382 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy435 D R S_cls E))
          (Class.cab (nb095AlphaDummy429 D R S_cls E)
            (synWrex (nb095AlphaDummy430 D R S_cls E)
              (Class.cv (nb095AlphaDummy385 D R S_cls E))
              (Wff.classEq (Class.cv (nb095AlphaDummy429 D R S_cls E))
                (synCphi (Class.cv (nb095AlphaDummy430 D R S_cls E))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy435 D R S_cls E))
            (Class.cab (nb095AlphaDummy429 D R S_cls E)
              (synWrex (nb095AlphaDummy430 D R S_cls E)
                (Class.cv (nb095AlphaDummy385 D R S_cls E))
                (Wff.classEq (Class.cv (nb095AlphaDummy429 D R S_cls E))
                  (synCphi (Class.cv (nb095AlphaDummy430 D R S_cls E)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy436 f))
          (Class.cab (nb095AlphaDummy431 f)
            (synWrex (nb095AlphaDummy432 f) (Class.cv (nb095AlphaDummy388 f))
              (Wff.classEq (Class.cv (nb095AlphaDummy431 f))
                (synCphi (Class.cv (nb095AlphaDummy432 f))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy436 f))
            (Class.cab (nb095AlphaDummy431 f)
              (synWrex (nb095AlphaDummy432 f) (Class.cv (nb095AlphaDummy388 f))
                (Wff.classEq (Class.cv (nb095AlphaDummy431 f))
                  (synCphi (Class.cv (nb095AlphaDummy432 f))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_385_ne_430 D R S_cls E) (nb095_alphaDummy_388_ne_432 f) <|
      TAlphaVar.there (nb095_alphaDummy_385_ne_429 D R S_cls E) (nb095_alphaDummy_388_ne_431 f) <|
      TAlphaVar.there (nb095_alphaDummy_385_ne_435 D R S_cls E) (nb095_alphaDummy_388_ne_436 f) <|
      TAlphaVar.there (nb095_alphaDummy_385_ne_433 D R S_cls E) (nb095_alphaDummy_388_ne_434 f) <|
      TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb095AlphaDummy000 D R S_cls E)))).fv ∪ ((synCcnv
            (synCcnv (Class.cv (nb095AlphaDummy000 D R S_cls E))))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv f))).fv ∪ ((synCcnv (synCcnv (Class.cv f)))).fv)
            (by decide)) <| TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb095AlphaDummy000 D R S_cls E)))).fv ∪ ((synCcnv
            (synCcnv (Class.cv (nb095AlphaDummy000 D R S_cls E))))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv f))).fv ∪ ((synCcnv (synCcnv (Class.cv f)))).fv)
            (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy385 D R S_cls E))).fv ∪ ((Class.cv
            (nb095AlphaDummy387 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy388 f))).fv ∪ ((Class.cv (nb095AlphaDummy390
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_430_ne_437 D R S_cls E) (nb095_alphaDummy_432_ne_439 f) <|
      TAlphaVar.there (nb095_alphaDummy_430_ne_438 D R S_cls E) (nb095_alphaDummy_432_ne_440 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy430 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy432 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_437_ne_444 D R S_cls E)
                (nb095_alphaDummy_439_ne_447 f) <| TAlphaVar.there
                (nb095_alphaDummy_437_ne_443 D R S_cls E) (nb095_alphaDummy_439_ne_446 f) <|
              TAlphaVar.there (nb095_alphaDummy_437_ne_441 D R S_cls E)
                (nb095_alphaDummy_439_ne_442 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb095_alphaDummy_444_ne_451 D R S_cls E)
                        (nb095_alphaDummy_447_ne_452 f) <| TAlphaVar.there
                        (nb095_alphaDummy_444_ne_449 D R S_cls E) (nb095_alphaDummy_447_ne_450 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb095AlphaDummy437 D R S_cls E))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb095AlphaDummy439 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_445_ne_451 D R S_cls E)
                    (nb095_alphaDummy_448_ne_452 f) <| TAlphaVar.there
                    (nb095_alphaDummy_445_ne_449 D R S_cls E) (nb095_alphaDummy_448_ne_450 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy437 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy439 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy437 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy439 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_444_ne_455 D R S_cls E)
                (nb095_alphaDummy_447_ne_456 f) <| TAlphaVar.there
                (nb095_alphaDummy_444_ne_453 D R S_cls E) (nb095_alphaDummy_447_ne_454 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy437 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy439 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_445_ne_457 D R S_cls E)
            (nb095_alphaDummy_448_ne_458 f) <| TAlphaVar.there
            (nb095_alphaDummy_445_ne_453 D R S_cls E) (nb095_alphaDummy_448_ne_454 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_437_ne_441 D R S_cls E)
            (nb095_alphaDummy_439_ne_442 f) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_437_ne_441 D R S_cls E) (nb095_alphaDummy_439_ne_442 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_437_ne_441 D R S_cls E) (nb095_alphaDummy_439_ne_442 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
