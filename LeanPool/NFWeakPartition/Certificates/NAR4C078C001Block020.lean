/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block019

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part066`. -/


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

theorem nb078_alphaDummy_368_ne_410 : nb078AlphaDummy368 ≠ nb078AlphaDummy410 := by
  unfold nb078AlphaDummy410
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0412 1)

theorem nb078_alphaDummy_370_ne_412 (g : Var) :
    (nb078AlphaDummy370 g) ≠ (nb078AlphaDummy412 g) := by
  unfold nb078AlphaDummy412
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0414 g) 1)

theorem nb078_alphaDummy_368_ne_409 : nb078AlphaDummy368 ≠ nb078AlphaDummy409 := by
  unfold nb078AlphaDummy409
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0412 0)

theorem nb078_alphaDummy_370_ne_411 (g : Var) :
    (nb078AlphaDummy370 g) ≠ (nb078AlphaDummy411 g) := by
  unfold nb078AlphaDummy411
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0414 g) 0)

theorem nb078_alphaDummy_368_ne_415 : nb078AlphaDummy368 ≠ nb078AlphaDummy415 := by
  unfold nb078AlphaDummy415
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0416 0)

theorem nb078_alphaDummy_370_ne_416 (g : Var) :
    (nb078AlphaDummy370 g) ≠ (nb078AlphaDummy416 g) := by
  unfold nb078AlphaDummy416
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0417 g) 0)

theorem nb078_alphaDummy_368_ne_413 : nb078AlphaDummy368 ≠ nb078AlphaDummy413 := by
  unfold nb078AlphaDummy413
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0413 0)

theorem nb078_alphaDummy_370_ne_414 (g : Var) :
    (nb078AlphaDummy370 g) ≠ (nb078AlphaDummy414 g) := by
  unfold nb078AlphaDummy414
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0415 g) 0)

theorem nb078_alphaDummy_410_ne_417 : nb078AlphaDummy410 ≠ nb078AlphaDummy417 := by
  unfold nb078AlphaDummy417
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0418 0)

theorem nb078_alphaDummy_412_ne_419 (g : Var) :
    (nb078AlphaDummy412 g) ≠ (nb078AlphaDummy419 g) := by
  unfold nb078AlphaDummy419
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0419 g) 0)

theorem nb078_alphaDummy_410_ne_418 : nb078AlphaDummy410 ≠ nb078AlphaDummy418 := by
  unfold nb078AlphaDummy418
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0418 1)

theorem nb078_alphaDummy_412_ne_420 (g : Var) :
    (nb078AlphaDummy412 g) ≠ (nb078AlphaDummy420 g) := by
  unfold nb078AlphaDummy420
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0419 g) 1)

theorem nb078_alphaDummy_417_ne_424 : nb078AlphaDummy417 ≠ nb078AlphaDummy424 := by
  unfold nb078AlphaDummy424
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0422 1)

theorem nb078_alphaDummy_419_ne_427 (g : Var) :
    (nb078AlphaDummy419 g) ≠ (nb078AlphaDummy427 g) := by
  unfold nb078AlphaDummy427
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0423 g) 1)

theorem nb078_alphaDummy_417_ne_423 : nb078AlphaDummy417 ≠ nb078AlphaDummy423 := by
  unfold nb078AlphaDummy423
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0422 0)

theorem nb078_alphaDummy_419_ne_426 (g : Var) :
    (nb078AlphaDummy419 g) ≠ (nb078AlphaDummy426 g) := by
  unfold nb078AlphaDummy426
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0423 g) 0)

theorem nb078_alphaDummy_417_ne_421 : nb078AlphaDummy417 ≠ nb078AlphaDummy421 := by
  unfold nb078AlphaDummy421
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0420 0)

theorem nb078_alphaDummy_419_ne_422 (g : Var) :
    (nb078AlphaDummy419 g) ≠ (nb078AlphaDummy422 g) := by
  unfold nb078AlphaDummy422
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0421 g) 0)

theorem nb078_alphaDummy_424_ne_431 : nb078AlphaDummy424 ≠ nb078AlphaDummy431 := by
  unfold nb078AlphaDummy431
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0426 0)

theorem nb078_alphaDummy_427_ne_432 (g : Var) :
    (nb078AlphaDummy427 g) ≠ (nb078AlphaDummy432 g) := by
  unfold nb078AlphaDummy432
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0427 g) 0)

theorem nb078_alphaDummy_424_ne_429 : nb078AlphaDummy424 ≠ nb078AlphaDummy429 := by
  unfold nb078AlphaDummy429
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0424 0)

theorem nb078_alphaDummy_427_ne_430 (g : Var) :
    (nb078AlphaDummy427 g) ≠ (nb078AlphaDummy430 g) := by
  unfold nb078AlphaDummy430
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0425 g) 0)

theorem nb078_alphaDummy_425_ne_431 : nb078AlphaDummy425 ≠ nb078AlphaDummy431 := by
  unfold nb078AlphaDummy431
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0430 0)

theorem nb078_alphaDummy_428_ne_432 (g : Var) :
    (nb078AlphaDummy428 g) ≠ (nb078AlphaDummy432 g) := by
  unfold nb078AlphaDummy432
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0431 g) 0)

theorem nb078_alphaDummy_425_ne_429 : nb078AlphaDummy425 ≠ nb078AlphaDummy429 := by
  unfold nb078AlphaDummy429
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0428 0)

theorem nb078_alphaDummy_428_ne_430 (g : Var) :
    (nb078AlphaDummy428 g) ≠ (nb078AlphaDummy430 g) := by
  unfold nb078AlphaDummy430
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0429 g) 0)

theorem nb078_alphaDummy_424_ne_435 : nb078AlphaDummy424 ≠ nb078AlphaDummy435 := by
  unfold nb078AlphaDummy435
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0434 0)

theorem nb078_alphaDummy_427_ne_436 (g : Var) :
    (nb078AlphaDummy427 g) ≠ (nb078AlphaDummy436 g) := by
  unfold nb078AlphaDummy436
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0435 g) 0)

theorem nb078_alphaDummy_424_ne_433 : nb078AlphaDummy424 ≠ nb078AlphaDummy433 := by
  unfold nb078AlphaDummy433
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0432 0)

theorem nb078_alphaDummy_427_ne_434 (g : Var) :
    (nb078AlphaDummy427 g) ≠ (nb078AlphaDummy434 g) := by
  unfold nb078AlphaDummy434
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0433 g) 0)

theorem nb078_alphaDummy_425_ne_437 : nb078AlphaDummy425 ≠ nb078AlphaDummy437 := by
  unfold nb078AlphaDummy437
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0438 0)

theorem nb078_alphaDummy_428_ne_438 (g : Var) :
    (nb078AlphaDummy428 g) ≠ (nb078AlphaDummy438 g) := by
  unfold nb078AlphaDummy438
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0439 g) 0)

theorem nb078_alphaDummy_425_ne_433 : nb078AlphaDummy425 ≠ nb078AlphaDummy433 := by
  unfold nb078AlphaDummy433
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0436 0)

theorem nb078_alphaDummy_428_ne_434 (g : Var) :
    (nb078AlphaDummy428 g) ≠ (nb078AlphaDummy434 g) := by
  unfold nb078AlphaDummy434
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0437 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0036`. -/
@[expose]
noncomputable def nb078SplitAlpha0036 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy415), (nb078AlphaDummy416 g)),
        ((nb078AlphaDummy413), (nb078AlphaDummy414 g)),
        ((nb078AlphaDummy368), (nb078AlphaDummy370 g)),
        ((nb078AlphaDummy367), (nb078AlphaDummy369 g)),
        ((nb078AlphaDummy371), (nb078AlphaDummy372 g)),
        ((nb078AlphaDummy289), (nb078AlphaDummy292 g)),
        ((nb078AlphaDummy288), (nb078AlphaDummy291 g)),
        ((nb078AlphaDummy287), (nb078AlphaDummy290 g)),
        ((nb078AlphaDummy293), (nb078AlphaDummy294 g)),
        ((nb078AlphaDummy285), (nb078AlphaDummy286 g)),
        ((nb078AlphaDummy283), (nb078AlphaDummy284 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy415))
          (Class.cab (nb078AlphaDummy409)
            (synWrex (nb078AlphaDummy410) (Class.cv (nb078AlphaDummy368))
              (Wff.classEq (Class.cv (nb078AlphaDummy409))
                (synCphi (Class.cv (nb078AlphaDummy410))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy415)) (Class.cab (nb078AlphaDummy409)
              (synWrex (nb078AlphaDummy410) (Class.cv (nb078AlphaDummy368))
                (Wff.classEq (Class.cv (nb078AlphaDummy409))
                  (synCphi (Class.cv (nb078AlphaDummy410)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy416 g))
          (Class.cab (nb078AlphaDummy411 g)
            (synWrex (nb078AlphaDummy412 g) (Class.cv (nb078AlphaDummy370 g))
              (Wff.classEq (Class.cv (nb078AlphaDummy411 g))
                (synCphi (Class.cv (nb078AlphaDummy412 g))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy416 g))
            (Class.cab (nb078AlphaDummy411 g)
              (synWrex (nb078AlphaDummy412 g) (Class.cv (nb078AlphaDummy370 g))
                (Wff.classEq (Class.cv (nb078AlphaDummy411 g))
                  (synCphi (Class.cv (nb078AlphaDummy412 g))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_368_ne_410 (nb078_alphaDummy_370_ne_412 g) <|
      TAlphaVar.there nb078_alphaDummy_368_ne_409 (nb078_alphaDummy_370_ne_411 g) <|
      TAlphaVar.there nb078_alphaDummy_368_ne_415 (nb078_alphaDummy_370_ne_416 g) <|
      TAlphaVar.there nb078_alphaDummy_368_ne_413 (nb078_alphaDummy_370_ne_414 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy368))).fv ∪ ((Class.cv
            (nb078AlphaDummy367))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy370 g))).fv ∪ ((Class.cv (nb078AlphaDummy369
            g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_410_ne_417 (nb078_alphaDummy_412_ne_419 g) <|
      TAlphaVar.there nb078_alphaDummy_410_ne_418 (nb078_alphaDummy_412_ne_420 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy410))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy412 g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_417_ne_424 (nb078_alphaDummy_419_ne_427 g) <|
              TAlphaVar.there nb078_alphaDummy_417_ne_423 (nb078_alphaDummy_419_ne_426 g) <|
              TAlphaVar.there nb078_alphaDummy_417_ne_421 (nb078_alphaDummy_419_ne_422 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_424_ne_431 (nb078_alphaDummy_427_ne_432 g) <|
                      TAlphaVar.there nb078_alphaDummy_424_ne_429 (nb078_alphaDummy_427_ne_430 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy417))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy419 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_425_ne_431 (nb078_alphaDummy_428_ne_432 g) <|
                  TAlphaVar.there nb078_alphaDummy_425_ne_429 (nb078_alphaDummy_428_ne_430 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy417))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy419 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy417))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy419 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_424_ne_435 (nb078_alphaDummy_427_ne_436 g) <|
              TAlphaVar.there nb078_alphaDummy_424_ne_433 (nb078_alphaDummy_427_ne_434 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy417))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy419 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_425_ne_437 (nb078_alphaDummy_428_ne_438 g) <|
          TAlphaVar.there nb078_alphaDummy_425_ne_433 (nb078_alphaDummy_428_ne_434 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_417_ne_421 (nb078_alphaDummy_419_ne_422 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_417_ne_421 (nb078_alphaDummy_419_ne_422 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_417_ne_421 (nb078_alphaDummy_419_ne_422 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part067`. -/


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

theorem nb078_alphaDummy_410_ne_443 : nb078AlphaDummy410 ≠ nb078AlphaDummy443 := by
  unfold nb078AlphaDummy443
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0448 0)

theorem nb078_alphaDummy_412_ne_444 (g : Var) :
    (nb078AlphaDummy412 g) ≠ (nb078AlphaDummy444 g) := by
  unfold nb078AlphaDummy444
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0449 g) 0)

theorem nb078_alphaDummy_410_ne_441 : nb078AlphaDummy410 ≠ nb078AlphaDummy441 := by
  unfold nb078AlphaDummy441
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0446 0)

theorem nb078_alphaDummy_412_ne_442 (g : Var) :
    (nb078AlphaDummy412 g) ≠ (nb078AlphaDummy442 g) := by
  unfold nb078AlphaDummy442
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0447 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0037`. -/
@[expose]
noncomputable def nb078SplitAlpha0037 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy443), (nb078AlphaDummy444 g)),
        ((nb078AlphaDummy441), (nb078AlphaDummy442 g)),
        ((nb078AlphaDummy410), (nb078AlphaDummy412 g)),
        ((nb078AlphaDummy409), (nb078AlphaDummy411 g)),
        ((nb078AlphaDummy439), (nb078AlphaDummy440 g)),
        ((nb078AlphaDummy413), (nb078AlphaDummy414 g)),
        ((nb078AlphaDummy368), (nb078AlphaDummy370 g)),
        ((nb078AlphaDummy367), (nb078AlphaDummy369 g)),
        ((nb078AlphaDummy371), (nb078AlphaDummy372 g)),
        ((nb078AlphaDummy289), (nb078AlphaDummy292 g)),
        ((nb078AlphaDummy288), (nb078AlphaDummy291 g)),
        ((nb078AlphaDummy287), (nb078AlphaDummy290 g)),
        ((nb078AlphaDummy293), (nb078AlphaDummy294 g)),
        ((nb078AlphaDummy285), (nb078AlphaDummy286 g)),
        ((nb078AlphaDummy283), (nb078AlphaDummy284 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy443))
          (synCphi (Class.cv (nb078AlphaDummy410)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy443))
            (synCphi (Class.cv (nb078AlphaDummy410))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy444 g))
          (synCphi (Class.cv (nb078AlphaDummy412 g)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy444 g))
            (synCphi (Class.cv (nb078AlphaDummy412 g)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_410_ne_417 (nb078_alphaDummy_412_ne_419 g) <|
      TAlphaVar.there nb078_alphaDummy_410_ne_418 (nb078_alphaDummy_412_ne_420 g) <|
      TAlphaVar.there nb078_alphaDummy_410_ne_443 (nb078_alphaDummy_412_ne_444 g) <|
      TAlphaVar.there nb078_alphaDummy_410_ne_441 (nb078_alphaDummy_412_ne_442 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy410))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy412 g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_417_ne_424 (nb078_alphaDummy_419_ne_427 g) <|
              TAlphaVar.there nb078_alphaDummy_417_ne_423 (nb078_alphaDummy_419_ne_426 g) <|
              TAlphaVar.there nb078_alphaDummy_417_ne_421 (nb078_alphaDummy_419_ne_422 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_424_ne_431 (nb078_alphaDummy_427_ne_432 g) <|
                      TAlphaVar.there nb078_alphaDummy_424_ne_429 (nb078_alphaDummy_427_ne_430 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy417))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy419 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_425_ne_431 (nb078_alphaDummy_428_ne_432 g) <|
                  TAlphaVar.there nb078_alphaDummy_425_ne_429 (nb078_alphaDummy_428_ne_430 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy417))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy419 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy417))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy419 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_424_ne_435 (nb078_alphaDummy_427_ne_436 g) <|
              TAlphaVar.there nb078_alphaDummy_424_ne_433 (nb078_alphaDummy_427_ne_434 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy417))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy419 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_425_ne_437 (nb078_alphaDummy_428_ne_438 g) <|
          TAlphaVar.there nb078_alphaDummy_425_ne_433 (nb078_alphaDummy_428_ne_434 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_417_ne_421 (nb078_alphaDummy_419_ne_422 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_417_ne_421 (nb078_alphaDummy_419_ne_422 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_417_ne_421 (nb078_alphaDummy_419_ne_422 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part068`. -/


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

theorem nb078_alphaDummy_289_ne_446 : nb078AlphaDummy289 ≠ nb078AlphaDummy446 := by
  unfold nb078AlphaDummy446
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0462 1)

theorem nb078_alphaDummy_292_ne_448 (g : Var) :
    (nb078AlphaDummy292 g) ≠ (nb078AlphaDummy448 g) := by
  unfold nb078AlphaDummy448
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0464 g) 1)

theorem nb078_alphaDummy_289_ne_445 : nb078AlphaDummy289 ≠ nb078AlphaDummy445 := by
  unfold nb078AlphaDummy445
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0462 0)

theorem nb078_alphaDummy_292_ne_447 (g : Var) :
    (nb078AlphaDummy292 g) ≠ (nb078AlphaDummy447 g) := by
  unfold nb078AlphaDummy447
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0464 g) 0)

theorem nb078_alphaDummy_289_ne_451 : nb078AlphaDummy289 ≠ nb078AlphaDummy451 := by
  unfold nb078AlphaDummy451
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0466 0)

theorem nb078_alphaDummy_292_ne_452 (g : Var) :
    (nb078AlphaDummy292 g) ≠ (nb078AlphaDummy452 g) := by
  unfold nb078AlphaDummy452
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0467 g) 0)

theorem nb078_alphaDummy_289_ne_449 : nb078AlphaDummy289 ≠ nb078AlphaDummy449 := by
  unfold nb078AlphaDummy449
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0463 0)

theorem nb078_alphaDummy_292_ne_450 (g : Var) :
    (nb078AlphaDummy292 g) ≠ (nb078AlphaDummy450 g) := by
  unfold nb078AlphaDummy450
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0465 g) 0)

theorem nb078_alphaDummy_446_ne_453 : nb078AlphaDummy446 ≠ nb078AlphaDummy453 := by
  unfold nb078AlphaDummy453
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0468 0)

theorem nb078_alphaDummy_448_ne_455 (g : Var) :
    (nb078AlphaDummy448 g) ≠ (nb078AlphaDummy455 g) := by
  unfold nb078AlphaDummy455
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0469 g) 0)

theorem nb078_alphaDummy_446_ne_454 : nb078AlphaDummy446 ≠ nb078AlphaDummy454 := by
  unfold nb078AlphaDummy454
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0468 1)

theorem nb078_alphaDummy_448_ne_456 (g : Var) :
    (nb078AlphaDummy448 g) ≠ (nb078AlphaDummy456 g) := by
  unfold nb078AlphaDummy456
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0469 g) 1)

theorem nb078_alphaDummy_453_ne_460 : nb078AlphaDummy453 ≠ nb078AlphaDummy460 := by
  unfold nb078AlphaDummy460
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0472 1)

theorem nb078_alphaDummy_455_ne_463 (g : Var) :
    (nb078AlphaDummy455 g) ≠ (nb078AlphaDummy463 g) := by
  unfold nb078AlphaDummy463
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0473 g) 1)

theorem nb078_alphaDummy_453_ne_459 : nb078AlphaDummy453 ≠ nb078AlphaDummy459 := by
  unfold nb078AlphaDummy459
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0472 0)

theorem nb078_alphaDummy_455_ne_462 (g : Var) :
    (nb078AlphaDummy455 g) ≠ (nb078AlphaDummy462 g) := by
  unfold nb078AlphaDummy462
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0473 g) 0)

theorem nb078_alphaDummy_453_ne_457 : nb078AlphaDummy453 ≠ nb078AlphaDummy457 := by
  unfold nb078AlphaDummy457
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0470 0)

theorem nb078_alphaDummy_455_ne_458 (g : Var) :
    (nb078AlphaDummy455 g) ≠ (nb078AlphaDummy458 g) := by
  unfold nb078AlphaDummy458
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0471 g) 0)

theorem nb078_alphaDummy_460_ne_467 : nb078AlphaDummy460 ≠ nb078AlphaDummy467 := by
  unfold nb078AlphaDummy467
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0476 0)

theorem nb078_alphaDummy_463_ne_468 (g : Var) :
    (nb078AlphaDummy463 g) ≠ (nb078AlphaDummy468 g) := by
  unfold nb078AlphaDummy468
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0477 g) 0)

theorem nb078_alphaDummy_460_ne_465 : nb078AlphaDummy460 ≠ nb078AlphaDummy465 := by
  unfold nb078AlphaDummy465
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0474 0)

theorem nb078_alphaDummy_463_ne_466 (g : Var) :
    (nb078AlphaDummy463 g) ≠ (nb078AlphaDummy466 g) := by
  unfold nb078AlphaDummy466
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0475 g) 0)

theorem nb078_alphaDummy_461_ne_467 : nb078AlphaDummy461 ≠ nb078AlphaDummy467 := by
  unfold nb078AlphaDummy467
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0480 0)

theorem nb078_alphaDummy_464_ne_468 (g : Var) :
    (nb078AlphaDummy464 g) ≠ (nb078AlphaDummy468 g) := by
  unfold nb078AlphaDummy468
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0481 g) 0)

theorem nb078_alphaDummy_461_ne_465 : nb078AlphaDummy461 ≠ nb078AlphaDummy465 := by
  unfold nb078AlphaDummy465
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0478 0)

theorem nb078_alphaDummy_464_ne_466 (g : Var) :
    (nb078AlphaDummy464 g) ≠ (nb078AlphaDummy466 g) := by
  unfold nb078AlphaDummy466
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0479 g) 0)

theorem nb078_alphaDummy_460_ne_471 : nb078AlphaDummy460 ≠ nb078AlphaDummy471 := by
  unfold nb078AlphaDummy471
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0484 0)

theorem nb078_alphaDummy_463_ne_472 (g : Var) :
    (nb078AlphaDummy463 g) ≠ (nb078AlphaDummy472 g) := by
  unfold nb078AlphaDummy472
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0485 g) 0)

theorem nb078_alphaDummy_460_ne_469 : nb078AlphaDummy460 ≠ nb078AlphaDummy469 := by
  unfold nb078AlphaDummy469
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0482 0)

theorem nb078_alphaDummy_463_ne_470 (g : Var) :
    (nb078AlphaDummy463 g) ≠ (nb078AlphaDummy470 g) := by
  unfold nb078AlphaDummy470
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0483 g) 0)

theorem nb078_alphaDummy_461_ne_473 : nb078AlphaDummy461 ≠ nb078AlphaDummy473 := by
  unfold nb078AlphaDummy473
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0488 0)

theorem nb078_alphaDummy_464_ne_474 (g : Var) :
    (nb078AlphaDummy464 g) ≠ (nb078AlphaDummy474 g) := by
  unfold nb078AlphaDummy474
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0489 g) 0)

theorem nb078_alphaDummy_461_ne_469 : nb078AlphaDummy461 ≠ nb078AlphaDummy469 := by
  unfold nb078AlphaDummy469
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0486 0)

theorem nb078_alphaDummy_464_ne_470 (g : Var) :
    (nb078AlphaDummy464 g) ≠ (nb078AlphaDummy470 g) := by
  unfold nb078AlphaDummy470
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0487 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0038`. -/
@[expose]
noncomputable def nb078SplitAlpha0038 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy451), (nb078AlphaDummy452 g)),
        ((nb078AlphaDummy449), (nb078AlphaDummy450 g)),
        ((nb078AlphaDummy289), (nb078AlphaDummy292 g)),
        ((nb078AlphaDummy288), (nb078AlphaDummy291 g)),
        ((nb078AlphaDummy287), (nb078AlphaDummy290 g)),
        ((nb078AlphaDummy293), (nb078AlphaDummy294 g)),
        ((nb078AlphaDummy285), (nb078AlphaDummy286 g)),
        ((nb078AlphaDummy283), (nb078AlphaDummy284 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy451))
          (Class.cab (nb078AlphaDummy445)
            (synWrex (nb078AlphaDummy446) (Class.cv (nb078AlphaDummy289))
              (Wff.classEq (Class.cv (nb078AlphaDummy445))
                (synCphi (Class.cv (nb078AlphaDummy446))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy451)) (Class.cab (nb078AlphaDummy445)
              (synWrex (nb078AlphaDummy446) (Class.cv (nb078AlphaDummy289))
                (Wff.classEq (Class.cv (nb078AlphaDummy445))
                  (synCphi (Class.cv (nb078AlphaDummy446)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy452 g))
          (Class.cab (nb078AlphaDummy447 g)
            (synWrex (nb078AlphaDummy448 g) (Class.cv (nb078AlphaDummy292 g))
              (Wff.classEq (Class.cv (nb078AlphaDummy447 g))
                (synCphi (Class.cv (nb078AlphaDummy448 g))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy452 g))
            (Class.cab (nb078AlphaDummy447 g)
              (synWrex (nb078AlphaDummy448 g) (Class.cv (nb078AlphaDummy292 g))
                (Wff.classEq (Class.cv (nb078AlphaDummy447 g))
                  (synCphi (Class.cv (nb078AlphaDummy448 g))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_289_ne_446 (nb078_alphaDummy_292_ne_448 g) <|
      TAlphaVar.there nb078_alphaDummy_289_ne_445 (nb078_alphaDummy_292_ne_447 g) <|
      TAlphaVar.there nb078_alphaDummy_289_ne_451 (nb078_alphaDummy_292_ne_452 g) <|
      TAlphaVar.there nb078_alphaDummy_289_ne_449 (nb078_alphaDummy_292_ne_450 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy289))).fv ∪ ((Class.cv
            (nb078AlphaDummy288))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy292 g))).fv ∪ ((Class.cv (nb078AlphaDummy291
            g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_446_ne_453 (nb078_alphaDummy_448_ne_455 g) <|
      TAlphaVar.there nb078_alphaDummy_446_ne_454 (nb078_alphaDummy_448_ne_456 g) <|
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
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_460_ne_467 (nb078_alphaDummy_463_ne_468 g) <|
                      TAlphaVar.there nb078_alphaDummy_460_ne_465 (nb078_alphaDummy_463_ne_466 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy453))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy455 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_461_ne_467 (nb078_alphaDummy_464_ne_468 g) <|
                  TAlphaVar.there nb078_alphaDummy_461_ne_465 (nb078_alphaDummy_464_ne_466 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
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
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
