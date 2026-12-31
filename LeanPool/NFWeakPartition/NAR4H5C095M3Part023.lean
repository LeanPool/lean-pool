/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C095M3Part022

/-! NF weak partition development: NAR4H5C095M3Part023. -/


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

theorem nb095_alphaDummy_430_ne_463 (D R S_cls E : Class) :
    (nb095AlphaDummy430 D R S_cls E) ≠ (nb095AlphaDummy463 D R S_cls E) := by
  unfold nb095AlphaDummy463
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0468 D R S_cls E) 0)

theorem nb095_alphaDummy_432_ne_464 (f : Var) :
    (nb095AlphaDummy432 f) ≠ (nb095AlphaDummy464 f) := by
  unfold nb095AlphaDummy464
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0469 f) 0)

theorem nb095_alphaDummy_430_ne_461 (D R S_cls E : Class) :
    (nb095AlphaDummy430 D R S_cls E) ≠ (nb095AlphaDummy461 D R S_cls E) := by
  unfold nb095AlphaDummy461
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0466 D R S_cls E) 0)

theorem nb095_alphaDummy_432_ne_462 (f : Var) :
    (nb095AlphaDummy432 f) ≠ (nb095AlphaDummy462 f) := by
  unfold nb095AlphaDummy462
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0467 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0040`. -/
@[expose]
noncomputable def nb095SplitAlpha0040 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy461 D R S_cls E), (nb095AlphaDummy462 f)),
        ((nb095AlphaDummy430 D R S_cls E), (nb095AlphaDummy432 f)),
        ((nb095AlphaDummy429 D R S_cls E), (nb095AlphaDummy431 f)),
        ((nb095AlphaDummy459 D R S_cls E), (nb095AlphaDummy460 f)),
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
      (Wff.classMem (Class.cv (nb095AlphaDummy461 D R S_cls E))
        (synCcompl (synCphi (Class.cv (nb095AlphaDummy430 D R S_cls E)))))
      (Wff.classMem (Class.cv (nb095AlphaDummy462 f))
        (synCcompl (synCphi (Class.cv (nb095AlphaDummy432 f))))) :=
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_430_ne_437 D R S_cls E) (nb095_alphaDummy_432_ne_439 f) <|
      TAlphaVar.there (nb095_alphaDummy_430_ne_438 D R S_cls E) (nb095_alphaDummy_432_ne_440 f) <|
      TAlphaVar.there (nb095_alphaDummy_430_ne_463 D R S_cls E) (nb095_alphaDummy_432_ne_464 f) <|
      TAlphaVar.there (nb095_alphaDummy_430_ne_461 D R S_cls E) (nb095_alphaDummy_432_ne_462 f) <|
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

theorem nb095_alphaDummy_465_ne_472 (D R S_cls E : Class) :
    (nb095AlphaDummy465 D R S_cls E) ≠ (nb095AlphaDummy472 D R S_cls E) := by
  unfold nb095AlphaDummy472
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0474 D R S_cls E) 1)

theorem nb095_alphaDummy_467_ne_474 (f : Var) :
    (nb095AlphaDummy467 f) ≠ (nb095AlphaDummy474 f) := by
  unfold nb095AlphaDummy474
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0476 f) 1)

theorem nb095_alphaDummy_465_ne_471 (D R S_cls E : Class) :
    (nb095AlphaDummy465 D R S_cls E) ≠ (nb095AlphaDummy471 D R S_cls E) := by
  unfold nb095AlphaDummy471
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0474 D R S_cls E) 0)

theorem nb095_alphaDummy_467_ne_473 (f : Var) :
    (nb095AlphaDummy467 f) ≠ (nb095AlphaDummy473 f) := by
  unfold nb095AlphaDummy473
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0476 f) 0)

theorem nb095_alphaDummy_465_ne_477 (D R S_cls E : Class) :
    (nb095AlphaDummy465 D R S_cls E) ≠ (nb095AlphaDummy477 D R S_cls E) := by
  unfold nb095AlphaDummy477
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0478 D R S_cls E) 0)

theorem nb095_alphaDummy_467_ne_478 (f : Var) :
    (nb095AlphaDummy467 f) ≠ (nb095AlphaDummy478 f) := by
  unfold nb095AlphaDummy478
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0479 f) 0)

theorem nb095_alphaDummy_465_ne_475 (D R S_cls E : Class) :
    (nb095AlphaDummy465 D R S_cls E) ≠ (nb095AlphaDummy475 D R S_cls E) := by
  unfold nb095AlphaDummy475
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0475 D R S_cls E) 0)

theorem nb095_alphaDummy_467_ne_476 (f : Var) :
    (nb095AlphaDummy467 f) ≠ (nb095AlphaDummy476 f) := by
  unfold nb095AlphaDummy476
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0477 f) 0)

theorem nb095_alphaDummy_472_ne_479 (D R S_cls E : Class) :
    (nb095AlphaDummy472 D R S_cls E) ≠ (nb095AlphaDummy479 D R S_cls E) := by
  unfold nb095AlphaDummy479
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0480 D R S_cls E) 0)

theorem nb095_alphaDummy_474_ne_481 (f : Var) :
    (nb095AlphaDummy474 f) ≠ (nb095AlphaDummy481 f) := by
  unfold nb095AlphaDummy481
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0481 f) 0)

theorem nb095_alphaDummy_472_ne_480 (D R S_cls E : Class) :
    (nb095AlphaDummy472 D R S_cls E) ≠ (nb095AlphaDummy480 D R S_cls E) := by
  unfold nb095AlphaDummy480
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0480 D R S_cls E) 1)

theorem nb095_alphaDummy_474_ne_482 (f : Var) :
    (nb095AlphaDummy474 f) ≠ (nb095AlphaDummy482 f) := by
  unfold nb095AlphaDummy482
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0481 f) 1)

theorem nb095_alphaDummy_479_ne_486 (D R S_cls E : Class) :
    (nb095AlphaDummy479 D R S_cls E) ≠ (nb095AlphaDummy486 D R S_cls E) := by
  unfold nb095AlphaDummy486
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0484 D R S_cls E) 1)

theorem nb095_alphaDummy_481_ne_489 (f : Var) :
    (nb095AlphaDummy481 f) ≠ (nb095AlphaDummy489 f) := by
  unfold nb095AlphaDummy489
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0485 f) 1)

theorem nb095_alphaDummy_479_ne_485 (D R S_cls E : Class) :
    (nb095AlphaDummy479 D R S_cls E) ≠ (nb095AlphaDummy485 D R S_cls E) := by
  unfold nb095AlphaDummy485
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0484 D R S_cls E) 0)

theorem nb095_alphaDummy_481_ne_488 (f : Var) :
    (nb095AlphaDummy481 f) ≠ (nb095AlphaDummy488 f) := by
  unfold nb095AlphaDummy488
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0485 f) 0)

theorem nb095_alphaDummy_479_ne_483 (D R S_cls E : Class) :
    (nb095AlphaDummy479 D R S_cls E) ≠ (nb095AlphaDummy483 D R S_cls E) := by
  unfold nb095AlphaDummy483
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0482 D R S_cls E) 0)

theorem nb095_alphaDummy_481_ne_484 (f : Var) :
    (nb095AlphaDummy481 f) ≠ (nb095AlphaDummy484 f) := by
  unfold nb095AlphaDummy484
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0483 f) 0)

theorem nb095_alphaDummy_486_ne_493 (D R S_cls E : Class) :
    (nb095AlphaDummy486 D R S_cls E) ≠ (nb095AlphaDummy493 D R S_cls E) := by
  unfold nb095AlphaDummy493
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0488 D R S_cls E) 0)

theorem nb095_alphaDummy_489_ne_494 (f : Var) :
    (nb095AlphaDummy489 f) ≠ (nb095AlphaDummy494 f) := by
  unfold nb095AlphaDummy494
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0489 f) 0)

theorem nb095_alphaDummy_486_ne_491 (D R S_cls E : Class) :
    (nb095AlphaDummy486 D R S_cls E) ≠ (nb095AlphaDummy491 D R S_cls E) := by
  unfold nb095AlphaDummy491
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0486 D R S_cls E) 0)

theorem nb095_alphaDummy_489_ne_492 (f : Var) :
    (nb095AlphaDummy489 f) ≠ (nb095AlphaDummy492 f) := by
  unfold nb095AlphaDummy492
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0487 f) 0)

theorem nb095_alphaDummy_487_ne_493 (D R S_cls E : Class) :
    (nb095AlphaDummy487 D R S_cls E) ≠ (nb095AlphaDummy493 D R S_cls E) := by
  unfold nb095AlphaDummy493
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0492 D R S_cls E) 0)

theorem nb095_alphaDummy_490_ne_494 (f : Var) :
    (nb095AlphaDummy490 f) ≠ (nb095AlphaDummy494 f) := by
  unfold nb095AlphaDummy494
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0493 f) 0)

theorem nb095_alphaDummy_487_ne_491 (D R S_cls E : Class) :
    (nb095AlphaDummy487 D R S_cls E) ≠ (nb095AlphaDummy491 D R S_cls E) := by
  unfold nb095AlphaDummy491
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0490 D R S_cls E) 0)

theorem nb095_alphaDummy_490_ne_492 (f : Var) :
    (nb095AlphaDummy490 f) ≠ (nb095AlphaDummy492 f) := by
  unfold nb095AlphaDummy492
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0491 f) 0)

theorem nb095_alphaDummy_486_ne_497 (D R S_cls E : Class) :
    (nb095AlphaDummy486 D R S_cls E) ≠ (nb095AlphaDummy497 D R S_cls E) := by
  unfold nb095AlphaDummy497
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0496 D R S_cls E) 0)

theorem nb095_alphaDummy_489_ne_498 (f : Var) :
    (nb095AlphaDummy489 f) ≠ (nb095AlphaDummy498 f) := by
  unfold nb095AlphaDummy498
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0497 f) 0)

theorem nb095_alphaDummy_486_ne_495 (D R S_cls E : Class) :
    (nb095AlphaDummy486 D R S_cls E) ≠ (nb095AlphaDummy495 D R S_cls E) := by
  unfold nb095AlphaDummy495
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0494 D R S_cls E) 0)

theorem nb095_alphaDummy_489_ne_496 (f : Var) :
    (nb095AlphaDummy489 f) ≠ (nb095AlphaDummy496 f) := by
  unfold nb095AlphaDummy496
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0495 f) 0)

theorem nb095_alphaDummy_487_ne_499 (D R S_cls E : Class) :
    (nb095AlphaDummy487 D R S_cls E) ≠ (nb095AlphaDummy499 D R S_cls E) := by
  unfold nb095AlphaDummy499
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0500 D R S_cls E) 0)

theorem nb095_alphaDummy_490_ne_500 (f : Var) :
    (nb095AlphaDummy490 f) ≠ (nb095AlphaDummy500 f) := by
  unfold nb095AlphaDummy500
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0501 f) 0)

theorem nb095_alphaDummy_487_ne_495 (D R S_cls E : Class) :
    (nb095AlphaDummy487 D R S_cls E) ≠ (nb095AlphaDummy495 D R S_cls E) := by
  unfold nb095AlphaDummy495
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0498 D R S_cls E) 0)

theorem nb095_alphaDummy_490_ne_496 (f : Var) :
    (nb095AlphaDummy490 f) ≠ (nb095AlphaDummy496 f) := by
  unfold nb095AlphaDummy496
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0499 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0041`. -/
@[expose]
noncomputable def nb095SplitAlpha0041 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy477 D R S_cls E), (nb095AlphaDummy478 f)),
        ((nb095AlphaDummy475 D R S_cls E), (nb095AlphaDummy476 f)),
        ((nb095AlphaDummy466 D R S_cls E), (nb095AlphaDummy468 f)),
        ((nb095AlphaDummy465 D R S_cls E), (nb095AlphaDummy467 f)),
        ((nb095AlphaDummy469 D R S_cls E), (nb095AlphaDummy470 f)),
        ((nb095AlphaDummy387 D R S_cls E), (nb095AlphaDummy390 f)),
        ((nb095AlphaDummy386 D R S_cls E), (nb095AlphaDummy389 f)),
        ((nb095AlphaDummy385 D R S_cls E), (nb095AlphaDummy388 f)),
        ((nb095AlphaDummy391 D R S_cls E), (nb095AlphaDummy392 f)),
        ((nb095AlphaDummy383 D R S_cls E), (nb095AlphaDummy384 f)),
        ((nb095AlphaDummy381 D R S_cls E), (nb095AlphaDummy382 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy477 D R S_cls E))
          (Class.cab (nb095AlphaDummy471 D R S_cls E)
            (synWrex (nb095AlphaDummy472 D R S_cls E)
              (Class.cv (nb095AlphaDummy465 D R S_cls E))
              (Wff.classEq (Class.cv (nb095AlphaDummy471 D R S_cls E))
                (synCphi (Class.cv (nb095AlphaDummy472 D R S_cls E))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy477 D R S_cls E))
            (Class.cab (nb095AlphaDummy471 D R S_cls E)
              (synWrex (nb095AlphaDummy472 D R S_cls E)
                (Class.cv (nb095AlphaDummy465 D R S_cls E))
                (Wff.classEq (Class.cv (nb095AlphaDummy471 D R S_cls E))
                  (synCphi (Class.cv (nb095AlphaDummy472 D R S_cls E)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy478 f))
          (Class.cab (nb095AlphaDummy473 f)
            (synWrex (nb095AlphaDummy474 f) (Class.cv (nb095AlphaDummy467 f))
              (Wff.classEq (Class.cv (nb095AlphaDummy473 f))
                (synCphi (Class.cv (nb095AlphaDummy474 f))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy478 f))
            (Class.cab (nb095AlphaDummy473 f)
              (synWrex (nb095AlphaDummy474 f) (Class.cv (nb095AlphaDummy467 f))
                (Wff.classEq (Class.cv (nb095AlphaDummy473 f))
                  (synCphi (Class.cv (nb095AlphaDummy474 f))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_465_ne_472 D R S_cls E) (nb095_alphaDummy_467_ne_474 f) <|
      TAlphaVar.there (nb095_alphaDummy_465_ne_471 D R S_cls E) (nb095_alphaDummy_467_ne_473 f) <|
      TAlphaVar.there (nb095_alphaDummy_465_ne_477 D R S_cls E) (nb095_alphaDummy_467_ne_478 f) <|
      TAlphaVar.there (nb095_alphaDummy_465_ne_475 D R S_cls E) (nb095_alphaDummy_467_ne_476 f) <|
      TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb095AlphaDummy000 D R S_cls E)))).fv) (by
            decide))
        (freshVar_injective (((synCcnv (Class.cv f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy465 D R S_cls E))).fv ∪ ((Class.cv
            (nb095AlphaDummy466 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy467 f))).fv ∪ ((Class.cv (nb095AlphaDummy468
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_472_ne_479 D R S_cls E) (nb095_alphaDummy_474_ne_481 f) <|
      TAlphaVar.there (nb095_alphaDummy_472_ne_480 D R S_cls E) (nb095_alphaDummy_474_ne_482 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy472 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy474 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_479_ne_486 D R S_cls E)
                (nb095_alphaDummy_481_ne_489 f) <| TAlphaVar.there
                (nb095_alphaDummy_479_ne_485 D R S_cls E) (nb095_alphaDummy_481_ne_488 f) <|
              TAlphaVar.there (nb095_alphaDummy_479_ne_483 D R S_cls E)
                (nb095_alphaDummy_481_ne_484 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb095_alphaDummy_486_ne_493 D R S_cls E)
                        (nb095_alphaDummy_489_ne_494 f) <| TAlphaVar.there
                        (nb095_alphaDummy_486_ne_491 D R S_cls E) (nb095_alphaDummy_489_ne_492 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb095AlphaDummy479 D R S_cls E))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb095AlphaDummy481 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_487_ne_493 D R S_cls E)
                    (nb095_alphaDummy_490_ne_494 f) <| TAlphaVar.there
                    (nb095_alphaDummy_487_ne_491 D R S_cls E) (nb095_alphaDummy_490_ne_492 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy479 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy481 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy479 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy481 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_486_ne_497 D R S_cls E)
                (nb095_alphaDummy_489_ne_498 f) <| TAlphaVar.there
                (nb095_alphaDummy_486_ne_495 D R S_cls E) (nb095_alphaDummy_489_ne_496 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy479 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy481 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_487_ne_499 D R S_cls E)
            (nb095_alphaDummy_490_ne_500 f) <| TAlphaVar.there
            (nb095_alphaDummy_487_ne_495 D R S_cls E) (nb095_alphaDummy_490_ne_496 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_479_ne_483 D R S_cls E)
            (nb095_alphaDummy_481_ne_484 f) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_479_ne_483 D R S_cls E) (nb095_alphaDummy_481_ne_484 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_479_ne_483 D R S_cls E) (nb095_alphaDummy_481_ne_484 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb095_alphaDummy_472_ne_505 (D R S_cls E : Class) :
    (nb095AlphaDummy472 D R S_cls E) ≠ (nb095AlphaDummy505 D R S_cls E) := by
  unfold nb095AlphaDummy505
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0510 D R S_cls E) 0)

theorem nb095_alphaDummy_474_ne_506 (f : Var) :
    (nb095AlphaDummy474 f) ≠ (nb095AlphaDummy506 f) := by
  unfold nb095AlphaDummy506
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0511 f) 0)

theorem nb095_alphaDummy_472_ne_503 (D R S_cls E : Class) :
    (nb095AlphaDummy472 D R S_cls E) ≠ (nb095AlphaDummy503 D R S_cls E) := by
  unfold nb095AlphaDummy503
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0508 D R S_cls E) 0)

theorem nb095_alphaDummy_474_ne_504 (f : Var) :
    (nb095AlphaDummy474 f) ≠ (nb095AlphaDummy504 f) := by
  unfold nb095AlphaDummy504
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0509 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0042`. -/
@[expose]
noncomputable def nb095SplitAlpha0042 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy505 D R S_cls E), (nb095AlphaDummy506 f)),
        ((nb095AlphaDummy503 D R S_cls E), (nb095AlphaDummy504 f)),
        ((nb095AlphaDummy472 D R S_cls E), (nb095AlphaDummy474 f)),
        ((nb095AlphaDummy471 D R S_cls E), (nb095AlphaDummy473 f)),
        ((nb095AlphaDummy501 D R S_cls E), (nb095AlphaDummy502 f)),
        ((nb095AlphaDummy475 D R S_cls E), (nb095AlphaDummy476 f)),
        ((nb095AlphaDummy466 D R S_cls E), (nb095AlphaDummy468 f)),
        ((nb095AlphaDummy465 D R S_cls E), (nb095AlphaDummy467 f)),
        ((nb095AlphaDummy469 D R S_cls E), (nb095AlphaDummy470 f)),
        ((nb095AlphaDummy387 D R S_cls E), (nb095AlphaDummy390 f)),
        ((nb095AlphaDummy386 D R S_cls E), (nb095AlphaDummy389 f)),
        ((nb095AlphaDummy385 D R S_cls E), (nb095AlphaDummy388 f)),
        ((nb095AlphaDummy391 D R S_cls E), (nb095AlphaDummy392 f)),
        ((nb095AlphaDummy383 D R S_cls E), (nb095AlphaDummy384 f)),
        ((nb095AlphaDummy381 D R S_cls E), (nb095AlphaDummy382 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy505 D R S_cls E))
          (synCphi (Class.cv (nb095AlphaDummy472 D R S_cls E)))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy505 D R S_cls E))
            (synCphi (Class.cv (nb095AlphaDummy472 D R S_cls E))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy506 f))
          (synCphi (Class.cv (nb095AlphaDummy474 f)))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy506 f))
            (synCphi (Class.cv (nb095AlphaDummy474 f)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_472_ne_479 D R S_cls E) (nb095_alphaDummy_474_ne_481 f) <|
      TAlphaVar.there (nb095_alphaDummy_472_ne_480 D R S_cls E) (nb095_alphaDummy_474_ne_482 f) <|
      TAlphaVar.there (nb095_alphaDummy_472_ne_505 D R S_cls E) (nb095_alphaDummy_474_ne_506 f) <|
      TAlphaVar.there (nb095_alphaDummy_472_ne_503 D R S_cls E) (nb095_alphaDummy_474_ne_504 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy472 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy474 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_479_ne_486 D R S_cls E)
                (nb095_alphaDummy_481_ne_489 f) <| TAlphaVar.there
                (nb095_alphaDummy_479_ne_485 D R S_cls E) (nb095_alphaDummy_481_ne_488 f) <|
              TAlphaVar.there (nb095_alphaDummy_479_ne_483 D R S_cls E)
                (nb095_alphaDummy_481_ne_484 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb095_alphaDummy_486_ne_493 D R S_cls E)
                        (nb095_alphaDummy_489_ne_494 f) <| TAlphaVar.there
                        (nb095_alphaDummy_486_ne_491 D R S_cls E) (nb095_alphaDummy_489_ne_492 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb095AlphaDummy479 D R S_cls E))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb095AlphaDummy481 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_487_ne_493 D R S_cls E)
                    (nb095_alphaDummy_490_ne_494 f) <| TAlphaVar.there
                    (nb095_alphaDummy_487_ne_491 D R S_cls E) (nb095_alphaDummy_490_ne_492 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy479 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy481 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy479 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy481 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_486_ne_497 D R S_cls E)
                (nb095_alphaDummy_489_ne_498 f) <| TAlphaVar.there
                (nb095_alphaDummy_486_ne_495 D R S_cls E) (nb095_alphaDummy_489_ne_496 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy479 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy481 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_487_ne_499 D R S_cls E)
            (nb095_alphaDummy_490_ne_500 f) <| TAlphaVar.there
            (nb095_alphaDummy_487_ne_495 D R S_cls E) (nb095_alphaDummy_490_ne_496 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_479_ne_483 D R S_cls E)
            (nb095_alphaDummy_481_ne_484 f) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_479_ne_483 D R S_cls E) (nb095_alphaDummy_481_ne_484 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_479_ne_483 D R S_cls E) (nb095_alphaDummy_481_ne_484 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
