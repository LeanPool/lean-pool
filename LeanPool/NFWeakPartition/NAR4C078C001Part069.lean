/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block020

/-! NF weak partition development: NAR4C078C001Part069. -/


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

theorem nb078_alphaDummy_446_ne_479 : nb078AlphaDummy446 ≠ nb078AlphaDummy479 := by
  unfold nb078AlphaDummy479
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0498 0)

theorem nb078_alphaDummy_448_ne_480 (g : Var) :
    (nb078AlphaDummy448 g) ≠ (nb078AlphaDummy480 g) := by
  unfold nb078AlphaDummy480
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0499 g) 0)

theorem nb078_alphaDummy_446_ne_477 : nb078AlphaDummy446 ≠ nb078AlphaDummy477 := by
  unfold nb078AlphaDummy477
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0496 0)

theorem nb078_alphaDummy_448_ne_478 (g : Var) :
    (nb078AlphaDummy448 g) ≠ (nb078AlphaDummy478 g) := by
  unfold nb078AlphaDummy478
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0497 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0039`. -/
@[expose]
noncomputable def nb078SplitAlpha0039 (x : Var) (y : Var) (g : Var) :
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
        ((nb078AlphaDummy285), (nb078AlphaDummy286 g)),
        ((nb078AlphaDummy283), (nb078AlphaDummy284 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.classMem (Class.cv (nb078AlphaDummy477))
        (synCcompl (synCphi (Class.cv (nb078AlphaDummy446)))))
      (Wff.classMem (Class.cv (nb078AlphaDummy478 g))
        (synCcompl (synCphi (Class.cv (nb078AlphaDummy448 g))))) :=
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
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

theorem nb078_alphaDummy_288_ne_293 : nb078AlphaDummy288 ≠ nb078AlphaDummy293 := by
  unfold nb078AlphaDummy293
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0292 0)

theorem nb078_alphaDummy_291_ne_294 (g : Var) :
    (nb078AlphaDummy291 g) ≠ (nb078AlphaDummy294 g) := by
  unfold nb078AlphaDummy294
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0293 g) 0)

theorem nb078_alphaDummy_287_ne_293 : nb078AlphaDummy287 ≠ nb078AlphaDummy293 := by
  unfold nb078AlphaDummy293
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0290 0)

theorem nb078_alphaDummy_290_ne_294 (g : Var) :
    (nb078AlphaDummy290 g) ≠ (nb078AlphaDummy294 g) := by
  unfold nb078AlphaDummy294
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0291 g) 0)

theorem nb078_alphaDummy_288_ne_296 : nb078AlphaDummy288 ≠ nb078AlphaDummy296 := by
  unfold nb078AlphaDummy296
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0322 1)

theorem nb078_alphaDummy_291_ne_298 (g : Var) :
    (nb078AlphaDummy291 g) ≠ (nb078AlphaDummy298 g) := by
  unfold nb078AlphaDummy298
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0324 g) 1)

theorem nb078_alphaDummy_288_ne_295 : nb078AlphaDummy288 ≠ nb078AlphaDummy295 := by
  unfold nb078AlphaDummy295
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0322 0)

theorem nb078_alphaDummy_291_ne_297 (g : Var) :
    (nb078AlphaDummy291 g) ≠ (nb078AlphaDummy297 g) := by
  unfold nb078AlphaDummy297
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0324 g) 0)

theorem nb078_alphaDummy_288_ne_325 : nb078AlphaDummy288 ≠ nb078AlphaDummy325 := by
  unfold nb078AlphaDummy325
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0326 0)

theorem nb078_alphaDummy_291_ne_326 (g : Var) :
    (nb078AlphaDummy291 g) ≠ (nb078AlphaDummy326 g) := by
  unfold nb078AlphaDummy326
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0327 g) 0)

theorem nb078_alphaDummy_288_ne_299 : nb078AlphaDummy288 ≠ nb078AlphaDummy299 := by
  unfold nb078AlphaDummy299
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0323 0)

theorem nb078_alphaDummy_291_ne_300 (g : Var) :
    (nb078AlphaDummy291 g) ≠ (nb078AlphaDummy300 g) := by
  unfold nb078AlphaDummy300
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0325 g) 0)

theorem nb078_alphaDummy_289_ne_332 : nb078AlphaDummy289 ≠ nb078AlphaDummy332 := by
  unfold nb078AlphaDummy332
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0360 1)

theorem nb078_alphaDummy_292_ne_334 (g : Var) :
    (nb078AlphaDummy292 g) ≠ (nb078AlphaDummy334 g) := by
  unfold nb078AlphaDummy334
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0362 g) 1)

theorem nb078_alphaDummy_289_ne_331 : nb078AlphaDummy289 ≠ nb078AlphaDummy331 := by
  unfold nb078AlphaDummy331
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0360 0)

theorem nb078_alphaDummy_292_ne_333 (g : Var) :
    (nb078AlphaDummy292 g) ≠ (nb078AlphaDummy333 g) := by
  unfold nb078AlphaDummy333
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0362 g) 0)

theorem nb078_alphaDummy_289_ne_361 : nb078AlphaDummy289 ≠ nb078AlphaDummy361 := by
  unfold nb078AlphaDummy361
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0364 0)

theorem nb078_alphaDummy_292_ne_362 (g : Var) :
    (nb078AlphaDummy292 g) ≠ (nb078AlphaDummy362 g) := by
  unfold nb078AlphaDummy362
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0365 g) 0)

theorem nb078_alphaDummy_289_ne_335 : nb078AlphaDummy289 ≠ nb078AlphaDummy335 := by
  unfold nb078AlphaDummy335
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0361 0)

theorem nb078_alphaDummy_292_ne_336 (g : Var) :
    (nb078AlphaDummy292 g) ≠ (nb078AlphaDummy336 g) := by
  unfold nb078AlphaDummy336
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0363 g) 0)

theorem nb078_alphaDummy_368_ne_371 : nb078AlphaDummy368 ≠ nb078AlphaDummy371 := by
  unfold nb078AlphaDummy371
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0372 0)

theorem nb078_alphaDummy_370_ne_372 (g : Var) :
    (nb078AlphaDummy370 g) ≠ (nb078AlphaDummy372 g) := by
  unfold nb078AlphaDummy372
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0373 g) 0)

theorem nb078_alphaDummy_367_ne_371 : nb078AlphaDummy367 ≠ nb078AlphaDummy371 := by
  unfold nb078AlphaDummy371
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0370 0)

theorem nb078_alphaDummy_369_ne_372 (g : Var) :
    (nb078AlphaDummy369 g) ≠ (nb078AlphaDummy372 g) := by
  unfold nb078AlphaDummy372
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0371 g) 0)

theorem nb078_alphaDummy_368_ne_374 : nb078AlphaDummy368 ≠ nb078AlphaDummy374 := by
  unfold nb078AlphaDummy374
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0402 1)

theorem nb078_alphaDummy_370_ne_376 (g : Var) :
    (nb078AlphaDummy370 g) ≠ (nb078AlphaDummy376 g) := by
  unfold nb078AlphaDummy376
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0404 g) 1)

theorem nb078_alphaDummy_368_ne_373 : nb078AlphaDummy368 ≠ nb078AlphaDummy373 := by
  unfold nb078AlphaDummy373
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0402 0)

theorem nb078_alphaDummy_370_ne_375 (g : Var) :
    (nb078AlphaDummy370 g) ≠ (nb078AlphaDummy375 g) := by
  unfold nb078AlphaDummy375
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0404 g) 0)

theorem nb078_alphaDummy_368_ne_403 : nb078AlphaDummy368 ≠ nb078AlphaDummy403 := by
  unfold nb078AlphaDummy403
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0406 0)

theorem nb078_alphaDummy_370_ne_404 (g : Var) :
    (nb078AlphaDummy370 g) ≠ (nb078AlphaDummy404 g) := by
  unfold nb078AlphaDummy404
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0407 g) 0)

theorem nb078_alphaDummy_368_ne_377 : nb078AlphaDummy368 ≠ nb078AlphaDummy377 := by
  unfold nb078AlphaDummy377
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0403 0)

theorem nb078_alphaDummy_370_ne_378 (g : Var) :
    (nb078AlphaDummy370 g) ≠ (nb078AlphaDummy378 g) := by
  unfold nb078AlphaDummy378
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0405 g) 0)

theorem nb078_alphaDummy_367_ne_410 : nb078AlphaDummy367 ≠ nb078AlphaDummy410 := by
  unfold nb078AlphaDummy410
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0440 1)

theorem nb078_alphaDummy_369_ne_412 (g : Var) :
    (nb078AlphaDummy369 g) ≠ (nb078AlphaDummy412 g) := by
  unfold nb078AlphaDummy412
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0442 g) 1)

theorem nb078_alphaDummy_367_ne_409 : nb078AlphaDummy367 ≠ nb078AlphaDummy409 := by
  unfold nb078AlphaDummy409
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0440 0)

theorem nb078_alphaDummy_369_ne_411 (g : Var) :
    (nb078AlphaDummy369 g) ≠ (nb078AlphaDummy411 g) := by
  unfold nb078AlphaDummy411
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0442 g) 0)

theorem nb078_alphaDummy_367_ne_439 : nb078AlphaDummy367 ≠ nb078AlphaDummy439 := by
  unfold nb078AlphaDummy439
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0444 0)

theorem nb078_alphaDummy_369_ne_440 (g : Var) :
    (nb078AlphaDummy369 g) ≠ (nb078AlphaDummy440 g) := by
  unfold nb078AlphaDummy440
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0445 g) 0)

theorem nb078_alphaDummy_367_ne_413 : nb078AlphaDummy367 ≠ nb078AlphaDummy413 := by
  unfold nb078AlphaDummy413
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0441 0)

theorem nb078_alphaDummy_369_ne_414 (g : Var) :
    (nb078AlphaDummy369 g) ≠ (nb078AlphaDummy414 g) := by
  unfold nb078AlphaDummy414
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0443 g) 0)

theorem nb078_alphaDummy_001_ne_368 : nb078AlphaDummy001 ≠ nb078AlphaDummy368 := by
  unfold nb078AlphaDummy368
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0460 1)

theorem nb078_alphaDummy_g_ne_370 (g : Var) : g ≠ (nb078AlphaDummy370 g) := by
  unfold nb078AlphaDummy370
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0461 g) 1)

theorem nb078_alphaDummy_001_ne_367 : nb078AlphaDummy001 ≠ nb078AlphaDummy367 := by
  unfold nb078AlphaDummy367
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0460 0)

theorem nb078_alphaDummy_g_ne_369 (g : Var) : g ≠ (nb078AlphaDummy369 g) := by
  unfold nb078AlphaDummy369
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0461 g) 0)

theorem nb078_alphaDummy_001_ne_371 : nb078AlphaDummy001 ≠ nb078AlphaDummy371 := by
  unfold nb078AlphaDummy371
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0458 0)

theorem nb078_alphaDummy_g_ne_372 (g : Var) : g ≠ (nb078AlphaDummy372 g) := by
  unfold nb078AlphaDummy372
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0459 g) 0)

theorem nb078_alphaDummy_001_ne_289 : nb078AlphaDummy001 ≠ nb078AlphaDummy289 := by
  unfold nb078AlphaDummy289
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0454 2)

theorem nb078_alphaDummy_g_ne_292 (g : Var) : g ≠ (nb078AlphaDummy292 g) := by
  unfold nb078AlphaDummy292
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0456 g) 2)

theorem nb078_alphaDummy_001_ne_288 : nb078AlphaDummy001 ≠ nb078AlphaDummy288 := by
  unfold nb078AlphaDummy288
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0454 1)

theorem nb078_alphaDummy_g_ne_291 (g : Var) : g ≠ (nb078AlphaDummy291 g) := by
  unfold nb078AlphaDummy291
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0456 g) 1)

theorem nb078_alphaDummy_001_ne_287 : nb078AlphaDummy001 ≠ nb078AlphaDummy287 := by
  unfold nb078AlphaDummy287
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0454 0)

theorem nb078_alphaDummy_g_ne_290 (g : Var) : g ≠ (nb078AlphaDummy290 g) := by
  unfold nb078AlphaDummy290
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0456 g) 0)

theorem nb078_alphaDummy_001_ne_293 : nb078AlphaDummy001 ≠ nb078AlphaDummy293 := by
  unfold nb078AlphaDummy293
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0455 0)

theorem nb078_alphaDummy_g_ne_294 (g : Var) : g ≠ (nb078AlphaDummy294 g) := by
  unfold nb078AlphaDummy294
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0457 g) 0)

theorem nb078_alphaDummy_001_ne_285 : nb078AlphaDummy001 ≠ nb078AlphaDummy285 := by
  unfold nb078AlphaDummy285
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0452 0)

theorem nb078_alphaDummy_g_ne_286 (g : Var) : g ≠ (nb078AlphaDummy286 g) := by
  unfold nb078AlphaDummy286
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0453 g) 0)

theorem nb078_alphaDummy_001_ne_283 : nb078AlphaDummy001 ≠ nb078AlphaDummy283 := by
  unfold nb078AlphaDummy283
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0450 0)

theorem nb078_alphaDummy_g_ne_284 (g : Var) : g ≠ (nb078AlphaDummy284 g) := by
  unfold nb078AlphaDummy284
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0451 g) 0)

theorem nb078_alphaDummy_288_ne_446 : nb078AlphaDummy288 ≠ nb078AlphaDummy446 := by
  unfold nb078AlphaDummy446
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0490 1)

theorem nb078_alphaDummy_291_ne_448 (g : Var) :
    (nb078AlphaDummy291 g) ≠ (nb078AlphaDummy448 g) := by
  unfold nb078AlphaDummy448
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0492 g) 1)

theorem nb078_alphaDummy_288_ne_445 : nb078AlphaDummy288 ≠ nb078AlphaDummy445 := by
  unfold nb078AlphaDummy445
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0490 0)

theorem nb078_alphaDummy_291_ne_447 (g : Var) :
    (nb078AlphaDummy291 g) ≠ (nb078AlphaDummy447 g) := by
  unfold nb078AlphaDummy447
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0492 g) 0)

theorem nb078_alphaDummy_288_ne_475 : nb078AlphaDummy288 ≠ nb078AlphaDummy475 := by
  unfold nb078AlphaDummy475
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0494 0)

theorem nb078_alphaDummy_291_ne_476 (g : Var) :
    (nb078AlphaDummy291 g) ≠ (nb078AlphaDummy476 g) := by
  unfold nb078AlphaDummy476
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0495 g) 0)

theorem nb078_alphaDummy_288_ne_449 : nb078AlphaDummy288 ≠ nb078AlphaDummy449 := by
  unfold nb078AlphaDummy449
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0491 0)

theorem nb078_alphaDummy_291_ne_450 (g : Var) :
    (nb078AlphaDummy291 g) ≠ (nb078AlphaDummy450 g) := by
  unfold nb078AlphaDummy450
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0493 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0040`. -/
@[expose]
noncomputable def nb078SplitAlpha0040 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy288), (nb078AlphaDummy291 g)),
        ((nb078AlphaDummy287), (nb078AlphaDummy290 g)),
        ((nb078AlphaDummy293), (nb078AlphaDummy294 g)),
        ((nb078AlphaDummy285), (nb078AlphaDummy286 g)),
        ((nb078AlphaDummy283), (nb078AlphaDummy284 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classEq (Class.cv (nb078AlphaDummy293))
          (synCop (Class.cv (nb078AlphaDummy287)) (Class.cv (nb078AlphaDummy288))))
        (Wff.neg (synWex (nb078AlphaDummy289) (synWa
              (synWbr (Class.cv (nb078AlphaDummy287))
                (synCcnv (Class.cv (nb078AlphaDummy001)))
                (Class.cv (nb078AlphaDummy289))) (synWbr (Class.cv (nb078AlphaDummy289))
                (Class.cv (nb078AlphaDummy001)) (Class.cv (nb078AlphaDummy288)))))))
      (Wff.imp (Wff.classEq (Class.cv (nb078AlphaDummy294 g))
          (synCop (Class.cv (nb078AlphaDummy290 g)) (Class.cv (nb078AlphaDummy291 g))))
        (Wff.neg (synWex (nb078AlphaDummy292 g) (synWa
              (synWbr (Class.cv (nb078AlphaDummy290 g)) (synCcnv (Class.cv g))
                (Class.cv (nb078AlphaDummy292 g)))
              (synWbr (Class.cv (nb078AlphaDummy292 g)) (Class.cv g)
                (Class.cv (nb078AlphaDummy291 g))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_288_ne_293)
            (Ne.symm (nb078_alphaDummy_291_ne_294 g)) <| TAlphaVar.there
            (Ne.symm nb078_alphaDummy_287_ne_293) (Ne.symm (nb078_alphaDummy_290_ne_294 g)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0030 x y g))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_288_ne_296 (nb078_alphaDummy_291_ne_298 g) <|
          TAlphaVar.there nb078_alphaDummy_288_ne_295 (nb078_alphaDummy_291_ne_297 g) <|
          TAlphaVar.there nb078_alphaDummy_288_ne_325 (nb078_alphaDummy_291_ne_326 g) <|
          TAlphaVar.there nb078_alphaDummy_288_ne_299 (nb078_alphaDummy_291_ne_300 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy287))).fv ∪ ((Class.cv
                (nb078AlphaDummy288))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy290 g))).fv ∪ ((Class.cv
                (nb078AlphaDummy291 g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0031 x y g)))) <|
  TAlphaWff.neg <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0032 x y g))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_289_ne_332 (nb078_alphaDummy_292_ne_334 g) <|
              TAlphaVar.there nb078_alphaDummy_289_ne_331 (nb078_alphaDummy_292_ne_333 g) <|
              TAlphaVar.there nb078_alphaDummy_289_ne_361 (nb078_alphaDummy_292_ne_362 g) <|
              TAlphaVar.there nb078_alphaDummy_289_ne_335 (nb078_alphaDummy_292_ne_336 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy287))).fv ∪ ((Class.cv
                    (nb078AlphaDummy289))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy290 g))).fv ∪ ((Class.cv
                    (nb078AlphaDummy292 g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb078SplitAlpha0033 x y g) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_368_ne_371)
                (Ne.symm (nb078_alphaDummy_370_ne_372 g)) <| TAlphaVar.there
                (Ne.symm nb078_alphaDummy_367_ne_371) (Ne.symm (nb078_alphaDummy_369_ne_372 g)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0034 x y g))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_368_ne_374 (nb078_alphaDummy_370_ne_376 g) <|
              TAlphaVar.there nb078_alphaDummy_368_ne_373 (nb078_alphaDummy_370_ne_375 g) <|
              TAlphaVar.there nb078_alphaDummy_368_ne_403 (nb078_alphaDummy_370_ne_404 g) <|
              TAlphaVar.there nb078_alphaDummy_368_ne_377 (nb078_alphaDummy_370_ne_378 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy367))).fv ∪ ((Class.cv
                    (nb078AlphaDummy368))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy369 g))).fv ∪ ((Class.cv
                    (nb078AlphaDummy370 g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0035 x y g))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0036 x y g))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_367_ne_410 (nb078_alphaDummy_369_ne_412 g) <|
              TAlphaVar.there nb078_alphaDummy_367_ne_409 (nb078_alphaDummy_369_ne_411 g) <|
              TAlphaVar.there nb078_alphaDummy_367_ne_439 (nb078_alphaDummy_369_ne_440 g) <|
              TAlphaVar.there nb078_alphaDummy_367_ne_413 (nb078_alphaDummy_369_ne_414 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy001))).fv) (by decide))
                (freshVar_injective (((Class.cv g)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy368))).fv ∪ ((Class.cv
                    (nb078AlphaDummy367))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy370 g))).fv ∪ ((Class.cv
                    (nb078AlphaDummy369 g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0037 x y g))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_001_ne_368 (nb078_alphaDummy_g_ne_370 g) <|
      TAlphaVar.there nb078_alphaDummy_001_ne_367 (nb078_alphaDummy_g_ne_369 g) <|
      TAlphaVar.there nb078_alphaDummy_001_ne_371 (nb078_alphaDummy_g_ne_372 g) <|
      TAlphaVar.there nb078_alphaDummy_001_ne_289 (nb078_alphaDummy_g_ne_292 g) <|
      TAlphaVar.there nb078_alphaDummy_001_ne_288 (nb078_alphaDummy_g_ne_291 g) <|
      TAlphaVar.there nb078_alphaDummy_001_ne_287 (nb078_alphaDummy_g_ne_290 g) <|
      TAlphaVar.there nb078_alphaDummy_001_ne_293 (nb078_alphaDummy_g_ne_294 g) <|
      TAlphaVar.there nb078_alphaDummy_001_ne_285 (nb078_alphaDummy_g_ne_286 g) <|
      TAlphaVar.there nb078_alphaDummy_001_ne_283 (nb078_alphaDummy_g_ne_284 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0038 x y g))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_288_ne_446 (nb078_alphaDummy_291_ne_448 g) <|
          TAlphaVar.there nb078_alphaDummy_288_ne_445 (nb078_alphaDummy_291_ne_447 g) <|
          TAlphaVar.there nb078_alphaDummy_288_ne_475 (nb078_alphaDummy_291_ne_476 g) <|
          TAlphaVar.there nb078_alphaDummy_288_ne_449 (nb078_alphaDummy_291_ne_450 g) <|
          TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy001))).fv ∪ ((synCcnv (Class.cv
                (nb078AlphaDummy001)))).fv) (by decide))
            (freshVar_injective (((Class.cv g)).fv ∪ ((synCcnv (Class.cv g))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy289))).fv ∪ ((Class.cv
                (nb078AlphaDummy288))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy292 g))).fv ∪ ((Class.cv
                (nb078AlphaDummy291 g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb078SplitAlpha0039 x y g) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
  TAlphaVar.there nb078_alphaDummy_001_ne_289 (nb078_alphaDummy_g_ne_292 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_288 (nb078_alphaDummy_g_ne_291 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_287 (nb078_alphaDummy_g_ne_290 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_293 (nb078_alphaDummy_g_ne_294 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_285 (nb078_alphaDummy_g_ne_286 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_283 (nb078_alphaDummy_g_ne_284 g) (TAlphaVar.here _ _ _)

theorem nb078_wpp_notmem_1216 : (nb078AlphaDummy285) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy285, fv_syn_cid] using (nb078_compact_fv_empty_0240)

theorem nb078_wpp_notmem_1217 (g : Var) : (nb078AlphaDummy286 g) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy286, fv_syn_cid] using (nb078_compact_fv_empty_0241 g)

theorem nb078_wpp_notmem_1218 : (nb078AlphaDummy283) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy283, fv_syn_cid] using (nb078_compact_fv_empty_0242)

theorem nb078_wpp_notmem_1219 (g : Var) : (nb078AlphaDummy284 g) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy284, fv_syn_cid] using (nb078_compact_fv_empty_0243 g)

theorem nb078_wpp_notmem_1220 : (nb078AlphaDummy001) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy001, fv_syn_cid] using (nb078_compact_fv_empty_0244)

theorem nb078_wpp_notmem_1221 (g : Var) : g ∉ ((synCid)).fv := by
  simpa only [fv_syn_cid] using (nb078_compact_fv_empty_0245 g)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
