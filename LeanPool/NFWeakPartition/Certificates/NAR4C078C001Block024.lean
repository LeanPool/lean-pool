/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block023

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part079`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0050`. -/
@[expose]
noncomputable def nb078SplitAlpha0050 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy477), (nb078AlphaDummy478 g)),
        ((nb078AlphaDummy446), (nb078AlphaDummy448 g)),
        ((nb078AlphaDummy445), (nb078AlphaDummy447 g)),
        ((nb078AlphaDummy475), (nb078AlphaDummy476 g)),
        ((nb078AlphaDummy449), (nb078AlphaDummy450 g)),
        ((nb078AlphaDummy289), (nb078AlphaDummy292 g)),
        ((nb078AlphaDummy288), (nb078AlphaDummy291 g)),
        ((nb078AlphaDummy287), (nb078AlphaDummy290 g)),
        ((nb078AlphaDummy293), (nb078AlphaDummy294 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb078AlphaDummy477))
            (synCcompl (synCphi (Class.cv (nb078AlphaDummy446)))))
          (Wff.classMem (Class.cv (nb078AlphaDummy477)) (synCcompl (synCsn (synC0c))))))
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb078AlphaDummy478 g))
            (synCcompl (synCphi (Class.cv (nb078AlphaDummy448 g)))))
          (Wff.classMem (Class.cv (nb078AlphaDummy478 g))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_446_ne_453 (nb078_alphaDummy_448_ne_455 g) <|
          TAlphaVar.there nb078_alphaDummy_446_ne_454 (nb078_alphaDummy_448_ne_456 g) <|
          TAlphaVar.there nb078_alphaDummy_446_ne_479 (nb078_alphaDummy_448_ne_480 g) <|
          TAlphaVar.there nb078_alphaDummy_446_ne_477 (nb078_alphaDummy_448_ne_478 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy446))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy448 g))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_453_ne_460 (nb078_alphaDummy_455_ne_463 g) <|
                  TAlphaVar.there nb078_alphaDummy_453_ne_459 (nb078_alphaDummy_455_ne_462 g) <|
                  TAlphaVar.there nb078_alphaDummy_453_ne_457 (nb078_alphaDummy_455_ne_458 g) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_460_ne_467
                            (nb078_alphaDummy_463_ne_468 g) <| TAlphaVar.there
                            nb078_alphaDummy_460_ne_465 (nb078_alphaDummy_463_ne_466 g) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy453))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy455 g))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_461_ne_467 (nb078_alphaDummy_464_ne_468 g) <|
                      TAlphaVar.there nb078_alphaDummy_461_ne_465 (nb078_alphaDummy_464_ne_466 g) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy453))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy455 g))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy453))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy455 g))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_460_ne_471 (nb078_alphaDummy_463_ne_472 g) <|
                  TAlphaVar.there nb078_alphaDummy_460_ne_469 (nb078_alphaDummy_463_ne_470 g) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy453))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy455 g))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_461_ne_473 (nb078_alphaDummy_464_ne_474 g) <|
              TAlphaVar.there nb078_alphaDummy_461_ne_469 (nb078_alphaDummy_464_ne_470 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_453_ne_457 (nb078_alphaDummy_455_ne_458 g) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_453_ne_457 (nb078_alphaDummy_455_ne_458 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_453_ne_457 (nb078_alphaDummy_455_ne_458 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part080`. -/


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

theorem nb078_alphaDummy_481_ne_486 : nb078AlphaDummy481 ≠ nb078AlphaDummy486 := by
  unfold nb078AlphaDummy486
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0528 1)

theorem nb078_alphaDummy_483_ne_488 (g : Var) :
    (nb078AlphaDummy483 g) ≠ (nb078AlphaDummy488 g) := by
  unfold nb078AlphaDummy488
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0530 g) 1)

theorem nb078_alphaDummy_481_ne_485 : nb078AlphaDummy481 ≠ nb078AlphaDummy485 := by
  unfold nb078AlphaDummy485
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0528 0)

theorem nb078_alphaDummy_483_ne_487 (g : Var) :
    (nb078AlphaDummy483 g) ≠ (nb078AlphaDummy487 g) := by
  unfold nb078AlphaDummy487
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0530 g) 0)

theorem nb078_alphaDummy_481_ne_515 : nb078AlphaDummy481 ≠ nb078AlphaDummy515 := by
  unfold nb078AlphaDummy515
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0532 0)

theorem nb078_alphaDummy_483_ne_516 (g : Var) :
    (nb078AlphaDummy483 g) ≠ (nb078AlphaDummy516 g) := by
  unfold nb078AlphaDummy516
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0533 g) 0)

theorem nb078_alphaDummy_481_ne_489 : nb078AlphaDummy481 ≠ nb078AlphaDummy489 := by
  unfold nb078AlphaDummy489
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0529 0)

theorem nb078_alphaDummy_483_ne_490 (g : Var) :
    (nb078AlphaDummy483 g) ≠ (nb078AlphaDummy490 g) := by
  unfold nb078AlphaDummy490
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0531 g) 0)

theorem nb078_alphaDummy_486_ne_493 : nb078AlphaDummy486 ≠ nb078AlphaDummy493 := by
  unfold nb078AlphaDummy493
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0506 0)

theorem nb078_alphaDummy_488_ne_495 (g : Var) :
    (nb078AlphaDummy488 g) ≠ (nb078AlphaDummy495 g) := by
  unfold nb078AlphaDummy495
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0507 g) 0)

theorem nb078_alphaDummy_486_ne_494 : nb078AlphaDummy486 ≠ nb078AlphaDummy494 := by
  unfold nb078AlphaDummy494
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0506 1)

theorem nb078_alphaDummy_488_ne_496 (g : Var) :
    (nb078AlphaDummy488 g) ≠ (nb078AlphaDummy496 g) := by
  unfold nb078AlphaDummy496
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0507 g) 1)

theorem nb078_alphaDummy_486_ne_519 : nb078AlphaDummy486 ≠ nb078AlphaDummy519 := by
  unfold nb078AlphaDummy519
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0536 0)

theorem nb078_alphaDummy_488_ne_520 (g : Var) :
    (nb078AlphaDummy488 g) ≠ (nb078AlphaDummy520 g) := by
  unfold nb078AlphaDummy520
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0537 g) 0)

theorem nb078_alphaDummy_486_ne_517 : nb078AlphaDummy486 ≠ nb078AlphaDummy517 := by
  unfold nb078AlphaDummy517
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0534 0)

theorem nb078_alphaDummy_488_ne_518 (g : Var) :
    (nb078AlphaDummy488 g) ≠ (nb078AlphaDummy518 g) := by
  unfold nb078AlphaDummy518
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0535 g) 0)

theorem nb078_alphaDummy_493_ne_500 : nb078AlphaDummy493 ≠ nb078AlphaDummy500 := by
  unfold nb078AlphaDummy500
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0510 1)

theorem nb078_alphaDummy_495_ne_503 (g : Var) :
    (nb078AlphaDummy495 g) ≠ (nb078AlphaDummy503 g) := by
  unfold nb078AlphaDummy503
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0511 g) 1)

theorem nb078_alphaDummy_493_ne_499 : nb078AlphaDummy493 ≠ nb078AlphaDummy499 := by
  unfold nb078AlphaDummy499
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0510 0)

theorem nb078_alphaDummy_495_ne_502 (g : Var) :
    (nb078AlphaDummy495 g) ≠ (nb078AlphaDummy502 g) := by
  unfold nb078AlphaDummy502
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0511 g) 0)

theorem nb078_alphaDummy_493_ne_497 : nb078AlphaDummy493 ≠ nb078AlphaDummy497 := by
  unfold nb078AlphaDummy497
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0508 0)

theorem nb078_alphaDummy_495_ne_498 (g : Var) :
    (nb078AlphaDummy495 g) ≠ (nb078AlphaDummy498 g) := by
  unfold nb078AlphaDummy498
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0509 g) 0)

theorem nb078_alphaDummy_500_ne_507 : nb078AlphaDummy500 ≠ nb078AlphaDummy507 := by
  unfold nb078AlphaDummy507
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0514 0)

theorem nb078_alphaDummy_503_ne_508 (g : Var) :
    (nb078AlphaDummy503 g) ≠ (nb078AlphaDummy508 g) := by
  unfold nb078AlphaDummy508
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0515 g) 0)

theorem nb078_alphaDummy_500_ne_505 : nb078AlphaDummy500 ≠ nb078AlphaDummy505 := by
  unfold nb078AlphaDummy505
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0512 0)

theorem nb078_alphaDummy_503_ne_506 (g : Var) :
    (nb078AlphaDummy503 g) ≠ (nb078AlphaDummy506 g) := by
  unfold nb078AlphaDummy506
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0513 g) 0)

theorem nb078_alphaDummy_501_ne_507 : nb078AlphaDummy501 ≠ nb078AlphaDummy507 := by
  unfold nb078AlphaDummy507
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0518 0)

theorem nb078_alphaDummy_504_ne_508 (g : Var) :
    (nb078AlphaDummy504 g) ≠ (nb078AlphaDummy508 g) := by
  unfold nb078AlphaDummy508
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0519 g) 0)

theorem nb078_alphaDummy_501_ne_505 : nb078AlphaDummy501 ≠ nb078AlphaDummy505 := by
  unfold nb078AlphaDummy505
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0516 0)

theorem nb078_alphaDummy_504_ne_506 (g : Var) :
    (nb078AlphaDummy504 g) ≠ (nb078AlphaDummy506 g) := by
  unfold nb078AlphaDummy506
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0517 g) 0)

theorem nb078_alphaDummy_500_ne_511 : nb078AlphaDummy500 ≠ nb078AlphaDummy511 := by
  unfold nb078AlphaDummy511
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0522 0)

theorem nb078_alphaDummy_503_ne_512 (g : Var) :
    (nb078AlphaDummy503 g) ≠ (nb078AlphaDummy512 g) := by
  unfold nb078AlphaDummy512
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0523 g) 0)

theorem nb078_alphaDummy_500_ne_509 : nb078AlphaDummy500 ≠ nb078AlphaDummy509 := by
  unfold nb078AlphaDummy509
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0520 0)

theorem nb078_alphaDummy_503_ne_510 (g : Var) :
    (nb078AlphaDummy503 g) ≠ (nb078AlphaDummy510 g) := by
  unfold nb078AlphaDummy510
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0521 g) 0)

theorem nb078_alphaDummy_501_ne_513 : nb078AlphaDummy501 ≠ nb078AlphaDummy513 := by
  unfold nb078AlphaDummy513
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0526 0)

theorem nb078_alphaDummy_504_ne_514 (g : Var) :
    (nb078AlphaDummy504 g) ≠ (nb078AlphaDummy514 g) := by
  unfold nb078AlphaDummy514
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0527 g) 0)

theorem nb078_alphaDummy_501_ne_509 : nb078AlphaDummy501 ≠ nb078AlphaDummy509 := by
  unfold nb078AlphaDummy509
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0524 0)

theorem nb078_alphaDummy_504_ne_510 (g : Var) :
    (nb078AlphaDummy504 g) ≠ (nb078AlphaDummy510 g) := by
  unfold nb078AlphaDummy510
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0525 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0051`. -/
@[expose]
noncomputable def nb078SplitAlpha0051 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy486), (nb078AlphaDummy488 g)),
        ((nb078AlphaDummy485), (nb078AlphaDummy487 g)),
        ((nb078AlphaDummy515), (nb078AlphaDummy516 g)),
        ((nb078AlphaDummy489), (nb078AlphaDummy490 g)),
        ((nb078AlphaDummy482), (nb078AlphaDummy484 g)),
        ((nb078AlphaDummy481), (nb078AlphaDummy483 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy486))
          (Class.cv (nb078AlphaDummy481))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy485))
            (synCun (synCphi (Class.cv (nb078AlphaDummy486))) (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy488 g))
          (Class.cv (nb078AlphaDummy483 g))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy487 g))
            (synCun (synCphi (Class.cv (nb078AlphaDummy488 g))) (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_481_ne_486 (nb078_alphaDummy_483_ne_488 g) <|
      TAlphaVar.there nb078_alphaDummy_481_ne_485 (nb078_alphaDummy_483_ne_487 g) <|
      TAlphaVar.there nb078_alphaDummy_481_ne_515 (nb078_alphaDummy_483_ne_516 g) <|
      TAlphaVar.there nb078_alphaDummy_481_ne_489 (nb078_alphaDummy_483_ne_490 g) <| TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb078AlphaDummy001)))).fv ∪ ((synCvv)).fv) (by
            decide))
        (freshVar_injective (((synCcnv (Class.cv g))).fv ∪ ((synCvv)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy482))).fv ∪ ((Class.cv
            (nb078AlphaDummy481))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy484 g))).fv ∪ ((Class.cv (nb078AlphaDummy483
            g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_486_ne_493 (nb078_alphaDummy_488_ne_495 g) <|
          TAlphaVar.there nb078_alphaDummy_486_ne_494 (nb078_alphaDummy_488_ne_496 g) <|
          TAlphaVar.there nb078_alphaDummy_486_ne_519 (nb078_alphaDummy_488_ne_520 g) <|
          TAlphaVar.there nb078_alphaDummy_486_ne_517 (nb078_alphaDummy_488_ne_518 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy486))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy488 g))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_493_ne_500 (nb078_alphaDummy_495_ne_503 g) <|
                  TAlphaVar.there nb078_alphaDummy_493_ne_499 (nb078_alphaDummy_495_ne_502 g) <|
                  TAlphaVar.there nb078_alphaDummy_493_ne_497 (nb078_alphaDummy_495_ne_498 g) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_500_ne_507
                            (nb078_alphaDummy_503_ne_508 g) <| TAlphaVar.there
                            nb078_alphaDummy_500_ne_505 (nb078_alphaDummy_503_ne_506 g) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy493))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy495 g))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_501_ne_507 (nb078_alphaDummy_504_ne_508 g) <|
                      TAlphaVar.there nb078_alphaDummy_501_ne_505 (nb078_alphaDummy_504_ne_506 g) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy493))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy495 g))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy493))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy495 g))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_500_ne_511 (nb078_alphaDummy_503_ne_512 g) <|
                  TAlphaVar.there nb078_alphaDummy_500_ne_509 (nb078_alphaDummy_503_ne_510 g) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy493))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy495 g))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_501_ne_513 (nb078_alphaDummy_504_ne_514 g) <|
              TAlphaVar.there nb078_alphaDummy_501_ne_509 (nb078_alphaDummy_504_ne_510 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_493_ne_497 (nb078_alphaDummy_495_ne_498 g) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_493_ne_497 (nb078_alphaDummy_495_ne_498 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_493_ne_497 (nb078_alphaDummy_495_ne_498 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part081`. -/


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

theorem nb078_alphaDummy_482_ne_486 : nb078AlphaDummy482 ≠ nb078AlphaDummy486 := by
  unfold nb078AlphaDummy486
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0500 1)

theorem nb078_alphaDummy_484_ne_488 (g : Var) :
    (nb078AlphaDummy484 g) ≠ (nb078AlphaDummy488 g) := by
  unfold nb078AlphaDummy488
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0502 g) 1)

theorem nb078_alphaDummy_482_ne_485 : nb078AlphaDummy482 ≠ nb078AlphaDummy485 := by
  unfold nb078AlphaDummy485
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0500 0)

theorem nb078_alphaDummy_484_ne_487 (g : Var) :
    (nb078AlphaDummy484 g) ≠ (nb078AlphaDummy487 g) := by
  unfold nb078AlphaDummy487
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0502 g) 0)

theorem nb078_alphaDummy_482_ne_491 : nb078AlphaDummy482 ≠ nb078AlphaDummy491 := by
  unfold nb078AlphaDummy491
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0504 0)

theorem nb078_alphaDummy_484_ne_492 (g : Var) :
    (nb078AlphaDummy484 g) ≠ (nb078AlphaDummy492 g) := by
  unfold nb078AlphaDummy492
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0505 g) 0)

theorem nb078_alphaDummy_482_ne_489 : nb078AlphaDummy482 ≠ nb078AlphaDummy489 := by
  unfold nb078AlphaDummy489
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0501 0)

theorem nb078_alphaDummy_484_ne_490 (g : Var) :
    (nb078AlphaDummy484 g) ≠ (nb078AlphaDummy490 g) := by
  unfold nb078AlphaDummy490
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0503 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0052`. -/
@[expose]
noncomputable def nb078SplitAlpha0052 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy489), (nb078AlphaDummy490 g)),
        ((nb078AlphaDummy482), (nb078AlphaDummy484 g)),
        ((nb078AlphaDummy481), (nb078AlphaDummy483 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy489)) (synCcompl
            (Class.cab (nb078AlphaDummy485)
              (synWrex (nb078AlphaDummy486) (Class.cv (nb078AlphaDummy482))
                (Wff.classEq (Class.cv (nb078AlphaDummy485))
                  (synCphi (Class.cv (nb078AlphaDummy486)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy489)) (synCcompl
              (Class.cab (nb078AlphaDummy485)
                (synWrex (nb078AlphaDummy486) (Class.cv (nb078AlphaDummy481))
                  (Wff.classEq (Class.cv (nb078AlphaDummy485))
                    (synCun (synCphi (Class.cv (nb078AlphaDummy486)))
                      (synCsn (synC0c))))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy490 g)) (synCcompl
            (Class.cab (nb078AlphaDummy487 g)
              (synWrex (nb078AlphaDummy488 g) (Class.cv (nb078AlphaDummy484 g))
                (Wff.classEq (Class.cv (nb078AlphaDummy487 g))
                  (synCphi (Class.cv (nb078AlphaDummy488 g)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy490 g)) (synCcompl
              (Class.cab (nb078AlphaDummy487 g)
                (synWrex (nb078AlphaDummy488 g) (Class.cv (nb078AlphaDummy483 g))
                  (Wff.classEq (Class.cv (nb078AlphaDummy487 g))
                    (synCun (synCphi (Class.cv (nb078AlphaDummy488 g)))
                      (synCsn (synC0c)))))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_482_ne_486 (nb078_alphaDummy_484_ne_488 g) <|
          TAlphaVar.there nb078_alphaDummy_482_ne_485 (nb078_alphaDummy_484_ne_487 g) <|
          TAlphaVar.there nb078_alphaDummy_482_ne_491 (nb078_alphaDummy_484_ne_492 g) <|
          TAlphaVar.there nb078_alphaDummy_482_ne_489 (nb078_alphaDummy_484_ne_490 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy482))).fv ∪ ((Class.cv
                (nb078AlphaDummy481))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy484 g))).fv ∪ ((Class.cv
                (nb078AlphaDummy483 g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_486_ne_493 (nb078_alphaDummy_488_ne_495 g) <|
          TAlphaVar.there nb078_alphaDummy_486_ne_494 (nb078_alphaDummy_488_ne_496 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy486))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy488 g))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_493_ne_500 (nb078_alphaDummy_495_ne_503 g) <|
                  TAlphaVar.there nb078_alphaDummy_493_ne_499 (nb078_alphaDummy_495_ne_502 g) <|
                  TAlphaVar.there nb078_alphaDummy_493_ne_497 (nb078_alphaDummy_495_ne_498 g) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_500_ne_507
                            (nb078_alphaDummy_503_ne_508 g) <| TAlphaVar.there
                            nb078_alphaDummy_500_ne_505 (nb078_alphaDummy_503_ne_506 g) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy493))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy495 g))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_501_ne_507 (nb078_alphaDummy_504_ne_508 g) <|
                      TAlphaVar.there nb078_alphaDummy_501_ne_505 (nb078_alphaDummy_504_ne_506 g) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy493))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy495 g))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy493))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy495 g))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_500_ne_511 (nb078_alphaDummy_503_ne_512 g) <|
                  TAlphaVar.there nb078_alphaDummy_500_ne_509 (nb078_alphaDummy_503_ne_510 g) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy493))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy495 g))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_501_ne_513 (nb078_alphaDummy_504_ne_514 g) <|
              TAlphaVar.there nb078_alphaDummy_501_ne_509 (nb078_alphaDummy_504_ne_510 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_493_ne_497 (nb078_alphaDummy_495_ne_498 g) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_493_ne_497 (nb078_alphaDummy_495_ne_498 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_493_ne_497 (nb078_alphaDummy_495_ne_498 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.neg (nb078SplitAlpha0051 x y g)))


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
