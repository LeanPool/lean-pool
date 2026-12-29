/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.AlphaSupport.NAR4C090C001Part060Stage1

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C090C001Part060`. -/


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

theorem nb090_alphaDummy_423_ne_432 (A : Class) :
    (nb090AlphaDummy423 A) ≠ (nb090AlphaDummy432 A) := by
  unfold nb090AlphaDummy432
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0436 A) 1)

theorem nb090_alphaDummy_426_ne_434 (h : Var) :
    (nb090AlphaDummy426 h) ≠ (nb090AlphaDummy434 h) := by
  unfold nb090AlphaDummy434
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0438 h) 1)

theorem nb090_alphaDummy_423_ne_431 (A : Class) :
    (nb090AlphaDummy423 A) ≠ (nb090AlphaDummy431 A) := by
  unfold nb090AlphaDummy431
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0436 A) 0)

theorem nb090_alphaDummy_426_ne_433 (h : Var) :
    (nb090AlphaDummy426 h) ≠ (nb090AlphaDummy433 h) := by
  unfold nb090AlphaDummy433
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0438 h) 0)

theorem nb090_alphaDummy_423_ne_437 (A : Class) :
    (nb090AlphaDummy423 A) ≠ (nb090AlphaDummy437 A) := by
  unfold nb090AlphaDummy437
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0440 A) 0)

theorem nb090_alphaDummy_426_ne_438 (h : Var) :
    (nb090AlphaDummy426 h) ≠ (nb090AlphaDummy438 h) := by
  unfold nb090AlphaDummy438
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0441 h) 0)

theorem nb090_alphaDummy_423_ne_435 (A : Class) :
    (nb090AlphaDummy423 A) ≠ (nb090AlphaDummy435 A) := by
  unfold nb090AlphaDummy435
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0437 A) 0)

theorem nb090_alphaDummy_426_ne_436 (h : Var) :
    (nb090AlphaDummy426 h) ≠ (nb090AlphaDummy436 h) := by
  unfold nb090AlphaDummy436
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0439 h) 0)

theorem nb090_alphaDummy_432_ne_439 (A : Class) :
    (nb090AlphaDummy432 A) ≠ (nb090AlphaDummy439 A) := by
  unfold nb090AlphaDummy439
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0442 A) 0)

theorem nb090_alphaDummy_434_ne_441 (h : Var) :
    (nb090AlphaDummy434 h) ≠ (nb090AlphaDummy441 h) := by
  unfold nb090AlphaDummy441
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0443 h) 0)

theorem nb090_alphaDummy_432_ne_440 (A : Class) :
    (nb090AlphaDummy432 A) ≠ (nb090AlphaDummy440 A) := by
  unfold nb090AlphaDummy440
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0442 A) 1)

theorem nb090_alphaDummy_434_ne_442 (h : Var) :
    (nb090AlphaDummy434 h) ≠ (nb090AlphaDummy442 h) := by
  unfold nb090AlphaDummy442
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0443 h) 1)

theorem nb090_alphaDummy_439_ne_446 (A : Class) :
    (nb090AlphaDummy439 A) ≠ (nb090AlphaDummy446 A) := by
  unfold nb090AlphaDummy446
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0446 A) 1)

theorem nb090_alphaDummy_441_ne_449 (h : Var) :
    (nb090AlphaDummy441 h) ≠ (nb090AlphaDummy449 h) := by
  unfold nb090AlphaDummy449
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0447 h) 1)

theorem nb090_alphaDummy_439_ne_445 (A : Class) :
    (nb090AlphaDummy439 A) ≠ (nb090AlphaDummy445 A) := by
  unfold nb090AlphaDummy445
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0446 A) 0)

theorem nb090_alphaDummy_441_ne_448 (h : Var) :
    (nb090AlphaDummy441 h) ≠ (nb090AlphaDummy448 h) := by
  unfold nb090AlphaDummy448
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0447 h) 0)

theorem nb090_alphaDummy_439_ne_443 (A : Class) :
    (nb090AlphaDummy439 A) ≠ (nb090AlphaDummy443 A) := by
  unfold nb090AlphaDummy443
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0444 A) 0)

theorem nb090_alphaDummy_441_ne_444 (h : Var) :
    (nb090AlphaDummy441 h) ≠ (nb090AlphaDummy444 h) := by
  unfold nb090AlphaDummy444
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0445 h) 0)

theorem nb090_alphaDummy_446_ne_453 (A : Class) :
    (nb090AlphaDummy446 A) ≠ (nb090AlphaDummy453 A) := by
  unfold nb090AlphaDummy453
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0450 A) 0)

theorem nb090_alphaDummy_449_ne_454 (h : Var) :
    (nb090AlphaDummy449 h) ≠ (nb090AlphaDummy454 h) := by
  unfold nb090AlphaDummy454
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0451 h) 0)

theorem nb090_alphaDummy_446_ne_451 (A : Class) :
    (nb090AlphaDummy446 A) ≠ (nb090AlphaDummy451 A) := by
  unfold nb090AlphaDummy451
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0448 A) 0)

theorem nb090_alphaDummy_449_ne_452 (h : Var) :
    (nb090AlphaDummy449 h) ≠ (nb090AlphaDummy452 h) := by
  unfold nb090AlphaDummy452
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0449 h) 0)

theorem nb090_alphaDummy_447_ne_453 (A : Class) :
    (nb090AlphaDummy447 A) ≠ (nb090AlphaDummy453 A) := by
  unfold nb090AlphaDummy453
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0454 A) 0)

theorem nb090_alphaDummy_450_ne_454 (h : Var) :
    (nb090AlphaDummy450 h) ≠ (nb090AlphaDummy454 h) := by
  unfold nb090AlphaDummy454
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0455 h) 0)

theorem nb090_alphaDummy_447_ne_451 (A : Class) :
    (nb090AlphaDummy447 A) ≠ (nb090AlphaDummy451 A) := by
  unfold nb090AlphaDummy451
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0452 A) 0)

theorem nb090_alphaDummy_450_ne_452 (h : Var) :
    (nb090AlphaDummy450 h) ≠ (nb090AlphaDummy452 h) := by
  unfold nb090AlphaDummy452
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0453 h) 0)

theorem nb090_alphaDummy_446_ne_457 (A : Class) :
    (nb090AlphaDummy446 A) ≠ (nb090AlphaDummy457 A) := by
  unfold nb090AlphaDummy457
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0458 A) 0)

theorem nb090_alphaDummy_449_ne_458 (h : Var) :
    (nb090AlphaDummy449 h) ≠ (nb090AlphaDummy458 h) := by
  unfold nb090AlphaDummy458
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0459 h) 0)

theorem nb090_alphaDummy_446_ne_455 (A : Class) :
    (nb090AlphaDummy446 A) ≠ (nb090AlphaDummy455 A) := by
  unfold nb090AlphaDummy455
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0456 A) 0)

theorem nb090_alphaDummy_449_ne_456 (h : Var) :
    (nb090AlphaDummy449 h) ≠ (nb090AlphaDummy456 h) := by
  unfold nb090AlphaDummy456
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0457 h) 0)

theorem nb090_alphaDummy_447_ne_459 (A : Class) :
    (nb090AlphaDummy447 A) ≠ (nb090AlphaDummy459 A) := by
  unfold nb090AlphaDummy459
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0462 A) 0)

theorem nb090_alphaDummy_450_ne_460 (h : Var) :
    (nb090AlphaDummy450 h) ≠ (nb090AlphaDummy460 h) := by
  unfold nb090AlphaDummy460
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0463 h) 0)

theorem nb090_alphaDummy_447_ne_455 (A : Class) :
    (nb090AlphaDummy447 A) ≠ (nb090AlphaDummy455 A) := by
  unfold nb090AlphaDummy455
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0460 A) 0)

theorem nb090_alphaDummy_450_ne_456 (h : Var) :
    (nb090AlphaDummy450 h) ≠ (nb090AlphaDummy456 h) := by
  unfold nb090AlphaDummy456
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0461 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0038`. -/
@[expose]
noncomputable def nb090SplitAlpha0038 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy437 A), (nb090AlphaDummy438 h)),
        ((nb090AlphaDummy435 A), (nb090AlphaDummy436 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy421 A), (nb090AlphaDummy422 h)),
        ((nb090AlphaDummy419 A), (nb090AlphaDummy420 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy437 A))
          (Class.cab (nb090AlphaDummy431 A)
            (synWrex (nb090AlphaDummy432 A) (Class.cv (nb090AlphaDummy423 A))
              (Wff.classEq (Class.cv (nb090AlphaDummy431 A))
                (synCphi (Class.cv (nb090AlphaDummy432 A))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy437 A))
            (Class.cab (nb090AlphaDummy431 A)
              (synWrex (nb090AlphaDummy432 A) (Class.cv (nb090AlphaDummy423 A))
                (Wff.classEq (Class.cv (nb090AlphaDummy431 A))
                  (synCphi (Class.cv (nb090AlphaDummy432 A)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy438 h))
          (Class.cab (nb090AlphaDummy433 h)
            (synWrex (nb090AlphaDummy434 h) (Class.cv (nb090AlphaDummy426 h))
              (Wff.classEq (Class.cv (nb090AlphaDummy433 h))
                (synCphi (Class.cv (nb090AlphaDummy434 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy438 h))
            (Class.cab (nb090AlphaDummy433 h)
              (synWrex (nb090AlphaDummy434 h) (Class.cv (nb090AlphaDummy426 h))
                (Wff.classEq (Class.cv (nb090AlphaDummy433 h))
                  (synCphi (Class.cv (nb090AlphaDummy434 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_423_ne_432 A) (nb090_alphaDummy_426_ne_434 h) <|
      TAlphaVar.there (nb090_alphaDummy_423_ne_431 A) (nb090_alphaDummy_426_ne_433 h) <|
      TAlphaVar.there (nb090_alphaDummy_423_ne_437 A) (nb090_alphaDummy_426_ne_438 h) <|
      TAlphaVar.there (nb090_alphaDummy_423_ne_435 A) (nb090_alphaDummy_426_ne_436 h) <|
      TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb090AlphaDummy000 A)))).fv ∪ ((synCcnv (synCcnv
            (Class.cv (nb090AlphaDummy000 A))))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv h))).fv ∪ ((synCcnv (synCcnv (Class.cv h)))).fv)
            (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy423 A))).fv ∪ ((Class.cv (nb090AlphaDummy424
            A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy426 h))).fv ∪ ((Class.cv (nb090AlphaDummy427
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_432_ne_439 A) (nb090_alphaDummy_434_ne_441 h) <|
      TAlphaVar.there (nb090_alphaDummy_432_ne_440 A) (nb090_alphaDummy_434_ne_442 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy432 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy434 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_439_ne_446 A) (nb090_alphaDummy_441_ne_449 h) <|
              TAlphaVar.there (nb090_alphaDummy_439_ne_445 A) (nb090_alphaDummy_441_ne_448 h) <|
              TAlphaVar.there (nb090_alphaDummy_439_ne_443 A) (nb090_alphaDummy_441_ne_444 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_446_ne_453 A)
                        (nb090_alphaDummy_449_ne_454 h) <| TAlphaVar.there
                        (nb090_alphaDummy_446_ne_451 A) (nb090_alphaDummy_449_ne_452 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy439 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy441 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_447_ne_453 A) (nb090_alphaDummy_450_ne_454 h) <|
                  TAlphaVar.there (nb090_alphaDummy_447_ne_451 A) (nb090_alphaDummy_450_ne_452 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy439 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy441 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy439 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy441 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_446_ne_457 A) (nb090_alphaDummy_449_ne_458 h) <|
              TAlphaVar.there (nb090_alphaDummy_446_ne_455 A) (nb090_alphaDummy_449_ne_456 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy439 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy441 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_447_ne_459 A) (nb090_alphaDummy_450_ne_460 h) <|
          TAlphaVar.there (nb090_alphaDummy_447_ne_455 A) (nb090_alphaDummy_450_ne_456 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_439_ne_443 A) (nb090_alphaDummy_441_ne_444 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_439_ne_443 A) (nb090_alphaDummy_441_ne_444 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_439_ne_443 A) (nb090_alphaDummy_441_ne_444 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part061`. -/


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

theorem nb090_alphaDummy_432_ne_465 (A : Class) :
    (nb090AlphaDummy432 A) ≠ (nb090AlphaDummy465 A) := by
  unfold nb090AlphaDummy465
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0472 A) 0)

theorem nb090_alphaDummy_434_ne_466 (h : Var) :
    (nb090AlphaDummy434 h) ≠ (nb090AlphaDummy466 h) := by
  unfold nb090AlphaDummy466
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0473 h) 0)

theorem nb090_alphaDummy_432_ne_463 (A : Class) :
    (nb090AlphaDummy432 A) ≠ (nb090AlphaDummy463 A) := by
  unfold nb090AlphaDummy463
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0470 A) 0)

theorem nb090_alphaDummy_434_ne_464 (h : Var) :
    (nb090AlphaDummy434 h) ≠ (nb090AlphaDummy464 h) := by
  unfold nb090AlphaDummy464
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0471 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0039`. -/
@[expose]
noncomputable def nb090SplitAlpha0039 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy463 A), (nb090AlphaDummy464 h)),
        ((nb090AlphaDummy432 A), (nb090AlphaDummy434 h)),
        ((nb090AlphaDummy431 A), (nb090AlphaDummy433 h)),
        ((nb090AlphaDummy461 A), (nb090AlphaDummy462 h)),
        ((nb090AlphaDummy435 A), (nb090AlphaDummy436 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy421 A), (nb090AlphaDummy422 h)),
        ((nb090AlphaDummy419 A), (nb090AlphaDummy420 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.classMem (Class.cv (nb090AlphaDummy463 A))
        (synCcompl (synCphi (Class.cv (nb090AlphaDummy432 A)))))
      (Wff.classMem (Class.cv (nb090AlphaDummy464 h))
        (synCcompl (synCphi (Class.cv (nb090AlphaDummy434 h))))) :=
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_432_ne_439 A) (nb090_alphaDummy_434_ne_441 h) <|
      TAlphaVar.there (nb090_alphaDummy_432_ne_440 A) (nb090_alphaDummy_434_ne_442 h) <|
      TAlphaVar.there (nb090_alphaDummy_432_ne_465 A) (nb090_alphaDummy_434_ne_466 h) <|
      TAlphaVar.there (nb090_alphaDummy_432_ne_463 A) (nb090_alphaDummy_434_ne_464 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy432 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy434 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_439_ne_446 A) (nb090_alphaDummy_441_ne_449 h) <|
              TAlphaVar.there (nb090_alphaDummy_439_ne_445 A) (nb090_alphaDummy_441_ne_448 h) <|
              TAlphaVar.there (nb090_alphaDummy_439_ne_443 A) (nb090_alphaDummy_441_ne_444 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_446_ne_453 A)
                        (nb090_alphaDummy_449_ne_454 h) <| TAlphaVar.there
                        (nb090_alphaDummy_446_ne_451 A) (nb090_alphaDummy_449_ne_452 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy439 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy441 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_447_ne_453 A) (nb090_alphaDummy_450_ne_454 h) <|
                  TAlphaVar.there (nb090_alphaDummy_447_ne_451 A) (nb090_alphaDummy_450_ne_452 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy439 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy441 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy439 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy441 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_446_ne_457 A) (nb090_alphaDummy_449_ne_458 h) <|
              TAlphaVar.there (nb090_alphaDummy_446_ne_455 A) (nb090_alphaDummy_449_ne_456 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy439 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy441 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_447_ne_459 A) (nb090_alphaDummy_450_ne_460 h) <|
          TAlphaVar.there (nb090_alphaDummy_447_ne_455 A) (nb090_alphaDummy_450_ne_456 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_439_ne_443 A) (nb090_alphaDummy_441_ne_444 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_439_ne_443 A) (nb090_alphaDummy_441_ne_444 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_439_ne_443 A) (nb090_alphaDummy_441_ne_444 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part062`. -/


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

theorem nb090_alphaDummy_423_ne_468 (A : Class) :
    (nb090AlphaDummy423 A) ≠ (nb090AlphaDummy468 A) := by
  unfold nb090AlphaDummy468
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0474 A) 1)

theorem nb090_alphaDummy_426_ne_470 (h : Var) :
    (nb090AlphaDummy426 h) ≠ (nb090AlphaDummy470 h) := by
  unfold nb090AlphaDummy470
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0476 h) 1)

theorem nb090_alphaDummy_423_ne_467 (A : Class) :
    (nb090AlphaDummy423 A) ≠ (nb090AlphaDummy467 A) := by
  unfold nb090AlphaDummy467
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0474 A) 0)

theorem nb090_alphaDummy_426_ne_469 (h : Var) :
    (nb090AlphaDummy426 h) ≠ (nb090AlphaDummy469 h) := by
  unfold nb090AlphaDummy469
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0476 h) 0)

theorem nb090_alphaDummy_423_ne_473 (A : Class) :
    (nb090AlphaDummy423 A) ≠ (nb090AlphaDummy473 A) := by
  unfold nb090AlphaDummy473
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0478 A) 0)

theorem nb090_alphaDummy_426_ne_474 (h : Var) :
    (nb090AlphaDummy426 h) ≠ (nb090AlphaDummy474 h) := by
  unfold nb090AlphaDummy474
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0479 h) 0)

theorem nb090_alphaDummy_423_ne_471 (A : Class) :
    (nb090AlphaDummy423 A) ≠ (nb090AlphaDummy471 A) := by
  unfold nb090AlphaDummy471
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0475 A) 0)

theorem nb090_alphaDummy_426_ne_472 (h : Var) :
    (nb090AlphaDummy426 h) ≠ (nb090AlphaDummy472 h) := by
  unfold nb090AlphaDummy472
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0477 h) 0)

theorem nb090_alphaDummy_468_ne_475 (A : Class) :
    (nb090AlphaDummy468 A) ≠ (nb090AlphaDummy475 A) := by
  unfold nb090AlphaDummy475
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0480 A) 0)

theorem nb090_alphaDummy_470_ne_477 (h : Var) :
    (nb090AlphaDummy470 h) ≠ (nb090AlphaDummy477 h) := by
  unfold nb090AlphaDummy477
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0481 h) 0)

theorem nb090_alphaDummy_468_ne_476 (A : Class) :
    (nb090AlphaDummy468 A) ≠ (nb090AlphaDummy476 A) := by
  unfold nb090AlphaDummy476
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0480 A) 1)

theorem nb090_alphaDummy_470_ne_478 (h : Var) :
    (nb090AlphaDummy470 h) ≠ (nb090AlphaDummy478 h) := by
  unfold nb090AlphaDummy478
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0481 h) 1)

theorem nb090_alphaDummy_475_ne_482 (A : Class) :
    (nb090AlphaDummy475 A) ≠ (nb090AlphaDummy482 A) := by
  unfold nb090AlphaDummy482
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0484 A) 1)

theorem nb090_alphaDummy_477_ne_485 (h : Var) :
    (nb090AlphaDummy477 h) ≠ (nb090AlphaDummy485 h) := by
  unfold nb090AlphaDummy485
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0485 h) 1)

theorem nb090_alphaDummy_475_ne_481 (A : Class) :
    (nb090AlphaDummy475 A) ≠ (nb090AlphaDummy481 A) := by
  unfold nb090AlphaDummy481
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0484 A) 0)

theorem nb090_alphaDummy_477_ne_484 (h : Var) :
    (nb090AlphaDummy477 h) ≠ (nb090AlphaDummy484 h) := by
  unfold nb090AlphaDummy484
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0485 h) 0)

theorem nb090_alphaDummy_475_ne_479 (A : Class) :
    (nb090AlphaDummy475 A) ≠ (nb090AlphaDummy479 A) := by
  unfold nb090AlphaDummy479
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0482 A) 0)

theorem nb090_alphaDummy_477_ne_480 (h : Var) :
    (nb090AlphaDummy477 h) ≠ (nb090AlphaDummy480 h) := by
  unfold nb090AlphaDummy480
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0483 h) 0)

theorem nb090_alphaDummy_482_ne_489 (A : Class) :
    (nb090AlphaDummy482 A) ≠ (nb090AlphaDummy489 A) := by
  unfold nb090AlphaDummy489
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0488 A) 0)

theorem nb090_alphaDummy_485_ne_490 (h : Var) :
    (nb090AlphaDummy485 h) ≠ (nb090AlphaDummy490 h) := by
  unfold nb090AlphaDummy490
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0489 h) 0)

theorem nb090_alphaDummy_482_ne_487 (A : Class) :
    (nb090AlphaDummy482 A) ≠ (nb090AlphaDummy487 A) := by
  unfold nb090AlphaDummy487
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0486 A) 0)

theorem nb090_alphaDummy_485_ne_488 (h : Var) :
    (nb090AlphaDummy485 h) ≠ (nb090AlphaDummy488 h) := by
  unfold nb090AlphaDummy488
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0487 h) 0)

theorem nb090_alphaDummy_483_ne_489 (A : Class) :
    (nb090AlphaDummy483 A) ≠ (nb090AlphaDummy489 A) := by
  unfold nb090AlphaDummy489
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0492 A) 0)

theorem nb090_alphaDummy_486_ne_490 (h : Var) :
    (nb090AlphaDummy486 h) ≠ (nb090AlphaDummy490 h) := by
  unfold nb090AlphaDummy490
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0493 h) 0)

theorem nb090_alphaDummy_483_ne_487 (A : Class) :
    (nb090AlphaDummy483 A) ≠ (nb090AlphaDummy487 A) := by
  unfold nb090AlphaDummy487
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0490 A) 0)

theorem nb090_alphaDummy_486_ne_488 (h : Var) :
    (nb090AlphaDummy486 h) ≠ (nb090AlphaDummy488 h) := by
  unfold nb090AlphaDummy488
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0491 h) 0)

theorem nb090_alphaDummy_482_ne_493 (A : Class) :
    (nb090AlphaDummy482 A) ≠ (nb090AlphaDummy493 A) := by
  unfold nb090AlphaDummy493
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0496 A) 0)

theorem nb090_alphaDummy_485_ne_494 (h : Var) :
    (nb090AlphaDummy485 h) ≠ (nb090AlphaDummy494 h) := by
  unfold nb090AlphaDummy494
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0497 h) 0)

theorem nb090_alphaDummy_482_ne_491 (A : Class) :
    (nb090AlphaDummy482 A) ≠ (nb090AlphaDummy491 A) := by
  unfold nb090AlphaDummy491
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0494 A) 0)

theorem nb090_alphaDummy_485_ne_492 (h : Var) :
    (nb090AlphaDummy485 h) ≠ (nb090AlphaDummy492 h) := by
  unfold nb090AlphaDummy492
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0495 h) 0)

theorem nb090_alphaDummy_483_ne_495 (A : Class) :
    (nb090AlphaDummy483 A) ≠ (nb090AlphaDummy495 A) := by
  unfold nb090AlphaDummy495
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0500 A) 0)

theorem nb090_alphaDummy_486_ne_496 (h : Var) :
    (nb090AlphaDummy486 h) ≠ (nb090AlphaDummy496 h) := by
  unfold nb090AlphaDummy496
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0501 h) 0)

theorem nb090_alphaDummy_483_ne_491 (A : Class) :
    (nb090AlphaDummy483 A) ≠ (nb090AlphaDummy491 A) := by
  unfold nb090AlphaDummy491
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0498 A) 0)

theorem nb090_alphaDummy_486_ne_492 (h : Var) :
    (nb090AlphaDummy486 h) ≠ (nb090AlphaDummy492 h) := by
  unfold nb090AlphaDummy492
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0499 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0040`. -/
@[expose]
noncomputable def nb090SplitAlpha0040 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy473 A), (nb090AlphaDummy474 h)),
        ((nb090AlphaDummy471 A), (nb090AlphaDummy472 h)),
        ((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy421 A), (nb090AlphaDummy422 h)),
        ((nb090AlphaDummy419 A), (nb090AlphaDummy420 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy473 A))
          (Class.cab (nb090AlphaDummy467 A)
            (synWrex (nb090AlphaDummy468 A) (Class.cv (nb090AlphaDummy423 A))
              (Wff.classEq (Class.cv (nb090AlphaDummy467 A))
                (synCphi (Class.cv (nb090AlphaDummy468 A))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy473 A))
            (Class.cab (nb090AlphaDummy467 A)
              (synWrex (nb090AlphaDummy468 A) (Class.cv (nb090AlphaDummy423 A))
                (Wff.classEq (Class.cv (nb090AlphaDummy467 A))
                  (synCphi (Class.cv (nb090AlphaDummy468 A)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy474 h))
          (Class.cab (nb090AlphaDummy469 h)
            (synWrex (nb090AlphaDummy470 h) (Class.cv (nb090AlphaDummy426 h))
              (Wff.classEq (Class.cv (nb090AlphaDummy469 h))
                (synCphi (Class.cv (nb090AlphaDummy470 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy474 h))
            (Class.cab (nb090AlphaDummy469 h)
              (synWrex (nb090AlphaDummy470 h) (Class.cv (nb090AlphaDummy426 h))
                (Wff.classEq (Class.cv (nb090AlphaDummy469 h))
                  (synCphi (Class.cv (nb090AlphaDummy470 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_423_ne_468 A) (nb090_alphaDummy_426_ne_470 h) <|
      TAlphaVar.there (nb090_alphaDummy_423_ne_467 A) (nb090_alphaDummy_426_ne_469 h) <|
      TAlphaVar.there (nb090_alphaDummy_423_ne_473 A) (nb090_alphaDummy_426_ne_474 h) <|
      TAlphaVar.there (nb090_alphaDummy_423_ne_471 A) (nb090_alphaDummy_426_ne_472 h) <|
      TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb090AlphaDummy000 A)))).fv ∪ ((synCcnv (synCcnv
            (Class.cv (nb090AlphaDummy000 A))))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv h))).fv ∪ ((synCcnv (synCcnv (Class.cv h)))).fv)
            (by decide)) <| TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb090AlphaDummy000 A)))).fv ∪ ((synCcnv (synCcnv
            (Class.cv (nb090AlphaDummy000 A))))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv h))).fv ∪ ((synCcnv (synCcnv (Class.cv h)))).fv)
            (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy423 A))).fv ∪ ((Class.cv (nb090AlphaDummy425
            A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy426 h))).fv ∪ ((Class.cv (nb090AlphaDummy428
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_468_ne_475 A) (nb090_alphaDummy_470_ne_477 h) <|
      TAlphaVar.there (nb090_alphaDummy_468_ne_476 A) (nb090_alphaDummy_470_ne_478 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy468 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy470 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_475_ne_482 A) (nb090_alphaDummy_477_ne_485 h) <|
              TAlphaVar.there (nb090_alphaDummy_475_ne_481 A) (nb090_alphaDummy_477_ne_484 h) <|
              TAlphaVar.there (nb090_alphaDummy_475_ne_479 A) (nb090_alphaDummy_477_ne_480 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_482_ne_489 A)
                        (nb090_alphaDummy_485_ne_490 h) <| TAlphaVar.there
                        (nb090_alphaDummy_482_ne_487 A) (nb090_alphaDummy_485_ne_488 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy475 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy477 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_483_ne_489 A) (nb090_alphaDummy_486_ne_490 h) <|
                  TAlphaVar.there (nb090_alphaDummy_483_ne_487 A) (nb090_alphaDummy_486_ne_488 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy475 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy477 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy475 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy477 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_482_ne_493 A) (nb090_alphaDummy_485_ne_494 h) <|
              TAlphaVar.there (nb090_alphaDummy_482_ne_491 A) (nb090_alphaDummy_485_ne_492 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy475 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy477 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_483_ne_495 A) (nb090_alphaDummy_486_ne_496 h) <|
          TAlphaVar.there (nb090_alphaDummy_483_ne_491 A) (nb090_alphaDummy_486_ne_492 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_475_ne_479 A) (nb090_alphaDummy_477_ne_480 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_475_ne_479 A) (nb090_alphaDummy_477_ne_480 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_475_ne_479 A) (nb090_alphaDummy_477_ne_480 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
