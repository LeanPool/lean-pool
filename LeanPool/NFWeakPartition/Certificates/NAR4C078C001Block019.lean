/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block018

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part063`. -/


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

theorem nb078_alphaDummy_332_ne_365 : nb078AlphaDummy332 ≠ nb078AlphaDummy365 := by
  unfold nb078AlphaDummy365
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0368 0)

theorem nb078_alphaDummy_334_ne_366 (g : Var) :
    (nb078AlphaDummy334 g) ≠ (nb078AlphaDummy366 g) := by
  unfold nb078AlphaDummy366
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0369 g) 0)

theorem nb078_alphaDummy_332_ne_363 : nb078AlphaDummy332 ≠ nb078AlphaDummy363 := by
  unfold nb078AlphaDummy363
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0366 0)

theorem nb078_alphaDummy_334_ne_364 (g : Var) :
    (nb078AlphaDummy334 g) ≠ (nb078AlphaDummy364 g) := by
  unfold nb078AlphaDummy364
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0367 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0033`. -/
@[expose]
noncomputable def nb078SplitAlpha0033 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy363), (nb078AlphaDummy364 g)),
        ((nb078AlphaDummy332), (nb078AlphaDummy334 g)),
        ((nb078AlphaDummy331), (nb078AlphaDummy333 g)),
        ((nb078AlphaDummy361), (nb078AlphaDummy362 g)),
        ((nb078AlphaDummy335), (nb078AlphaDummy336 g)),
        ((nb078AlphaDummy289), (nb078AlphaDummy292 g)),
        ((nb078AlphaDummy288), (nb078AlphaDummy291 g)),
        ((nb078AlphaDummy287), (nb078AlphaDummy290 g)),
        ((nb078AlphaDummy293), (nb078AlphaDummy294 g)),
        ((nb078AlphaDummy285), (nb078AlphaDummy286 g)),
        ((nb078AlphaDummy283), (nb078AlphaDummy284 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.classMem (Class.cv (nb078AlphaDummy363))
        (synCcompl (synCphi (Class.cv (nb078AlphaDummy332)))))
      (Wff.classMem (Class.cv (nb078AlphaDummy364 g))
        (synCcompl (synCphi (Class.cv (nb078AlphaDummy334 g))))) :=
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_332_ne_339 (nb078_alphaDummy_334_ne_341 g) <|
      TAlphaVar.there nb078_alphaDummy_332_ne_340 (nb078_alphaDummy_334_ne_342 g) <|
      TAlphaVar.there nb078_alphaDummy_332_ne_365 (nb078_alphaDummy_334_ne_366 g) <|
      TAlphaVar.there nb078_alphaDummy_332_ne_363 (nb078_alphaDummy_334_ne_364 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy332))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy334 g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_339_ne_346 (nb078_alphaDummy_341_ne_349 g) <|
              TAlphaVar.there nb078_alphaDummy_339_ne_345 (nb078_alphaDummy_341_ne_348 g) <|
              TAlphaVar.there nb078_alphaDummy_339_ne_343 (nb078_alphaDummy_341_ne_344 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_346_ne_353 (nb078_alphaDummy_349_ne_354 g) <|
                      TAlphaVar.there nb078_alphaDummy_346_ne_351 (nb078_alphaDummy_349_ne_352 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy339))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy341 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_347_ne_353 (nb078_alphaDummy_350_ne_354 g) <|
                  TAlphaVar.there nb078_alphaDummy_347_ne_351 (nb078_alphaDummy_350_ne_352 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy339))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy341 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy339))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy341 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_346_ne_357 (nb078_alphaDummy_349_ne_358 g) <|
              TAlphaVar.there nb078_alphaDummy_346_ne_355 (nb078_alphaDummy_349_ne_356 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy339))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy341 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_347_ne_359 (nb078_alphaDummy_350_ne_360 g) <|
          TAlphaVar.there nb078_alphaDummy_347_ne_355 (nb078_alphaDummy_350_ne_356 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_339_ne_343 (nb078_alphaDummy_341_ne_344 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_339_ne_343 (nb078_alphaDummy_341_ne_344 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_339_ne_343 (nb078_alphaDummy_341_ne_344 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part064`. -/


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

theorem nb078_alphaDummy_367_ne_374 : nb078AlphaDummy367 ≠ nb078AlphaDummy374 := by
  unfold nb078AlphaDummy374
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0374 1)

theorem nb078_alphaDummy_369_ne_376 (g : Var) :
    (nb078AlphaDummy369 g) ≠ (nb078AlphaDummy376 g) := by
  unfold nb078AlphaDummy376
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0376 g) 1)

theorem nb078_alphaDummy_367_ne_373 : nb078AlphaDummy367 ≠ nb078AlphaDummy373 := by
  unfold nb078AlphaDummy373
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0374 0)

theorem nb078_alphaDummy_369_ne_375 (g : Var) :
    (nb078AlphaDummy369 g) ≠ (nb078AlphaDummy375 g) := by
  unfold nb078AlphaDummy375
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0376 g) 0)

theorem nb078_alphaDummy_367_ne_379 : nb078AlphaDummy367 ≠ nb078AlphaDummy379 := by
  unfold nb078AlphaDummy379
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0378 0)

theorem nb078_alphaDummy_369_ne_380 (g : Var) :
    (nb078AlphaDummy369 g) ≠ (nb078AlphaDummy380 g) := by
  unfold nb078AlphaDummy380
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0379 g) 0)

theorem nb078_alphaDummy_367_ne_377 : nb078AlphaDummy367 ≠ nb078AlphaDummy377 := by
  unfold nb078AlphaDummy377
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0375 0)

theorem nb078_alphaDummy_369_ne_378 (g : Var) :
    (nb078AlphaDummy369 g) ≠ (nb078AlphaDummy378 g) := by
  unfold nb078AlphaDummy378
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0377 g) 0)

theorem nb078_alphaDummy_374_ne_381 : nb078AlphaDummy374 ≠ nb078AlphaDummy381 := by
  unfold nb078AlphaDummy381
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0380 0)

theorem nb078_alphaDummy_376_ne_383 (g : Var) :
    (nb078AlphaDummy376 g) ≠ (nb078AlphaDummy383 g) := by
  unfold nb078AlphaDummy383
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0381 g) 0)

theorem nb078_alphaDummy_374_ne_382 : nb078AlphaDummy374 ≠ nb078AlphaDummy382 := by
  unfold nb078AlphaDummy382
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0380 1)

theorem nb078_alphaDummy_376_ne_384 (g : Var) :
    (nb078AlphaDummy376 g) ≠ (nb078AlphaDummy384 g) := by
  unfold nb078AlphaDummy384
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0381 g) 1)

theorem nb078_alphaDummy_381_ne_388 : nb078AlphaDummy381 ≠ nb078AlphaDummy388 := by
  unfold nb078AlphaDummy388
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0384 1)

theorem nb078_alphaDummy_383_ne_391 (g : Var) :
    (nb078AlphaDummy383 g) ≠ (nb078AlphaDummy391 g) := by
  unfold nb078AlphaDummy391
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0385 g) 1)

theorem nb078_alphaDummy_381_ne_387 : nb078AlphaDummy381 ≠ nb078AlphaDummy387 := by
  unfold nb078AlphaDummy387
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0384 0)

theorem nb078_alphaDummy_383_ne_390 (g : Var) :
    (nb078AlphaDummy383 g) ≠ (nb078AlphaDummy390 g) := by
  unfold nb078AlphaDummy390
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0385 g) 0)

theorem nb078_alphaDummy_381_ne_385 : nb078AlphaDummy381 ≠ nb078AlphaDummy385 := by
  unfold nb078AlphaDummy385
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0382 0)

theorem nb078_alphaDummy_383_ne_386 (g : Var) :
    (nb078AlphaDummy383 g) ≠ (nb078AlphaDummy386 g) := by
  unfold nb078AlphaDummy386
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0383 g) 0)

theorem nb078_alphaDummy_388_ne_395 : nb078AlphaDummy388 ≠ nb078AlphaDummy395 := by
  unfold nb078AlphaDummy395
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0388 0)

theorem nb078_alphaDummy_391_ne_396 (g : Var) :
    (nb078AlphaDummy391 g) ≠ (nb078AlphaDummy396 g) := by
  unfold nb078AlphaDummy396
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0389 g) 0)

theorem nb078_alphaDummy_388_ne_393 : nb078AlphaDummy388 ≠ nb078AlphaDummy393 := by
  unfold nb078AlphaDummy393
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0386 0)

theorem nb078_alphaDummy_391_ne_394 (g : Var) :
    (nb078AlphaDummy391 g) ≠ (nb078AlphaDummy394 g) := by
  unfold nb078AlphaDummy394
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0387 g) 0)

theorem nb078_alphaDummy_389_ne_395 : nb078AlphaDummy389 ≠ nb078AlphaDummy395 := by
  unfold nb078AlphaDummy395
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0392 0)

theorem nb078_alphaDummy_392_ne_396 (g : Var) :
    (nb078AlphaDummy392 g) ≠ (nb078AlphaDummy396 g) := by
  unfold nb078AlphaDummy396
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0393 g) 0)

theorem nb078_alphaDummy_389_ne_393 : nb078AlphaDummy389 ≠ nb078AlphaDummy393 := by
  unfold nb078AlphaDummy393
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0390 0)

theorem nb078_alphaDummy_392_ne_394 (g : Var) :
    (nb078AlphaDummy392 g) ≠ (nb078AlphaDummy394 g) := by
  unfold nb078AlphaDummy394
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0391 g) 0)

theorem nb078_alphaDummy_388_ne_399 : nb078AlphaDummy388 ≠ nb078AlphaDummy399 := by
  unfold nb078AlphaDummy399
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0396 0)

theorem nb078_alphaDummy_391_ne_400 (g : Var) :
    (nb078AlphaDummy391 g) ≠ (nb078AlphaDummy400 g) := by
  unfold nb078AlphaDummy400
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0397 g) 0)

theorem nb078_alphaDummy_388_ne_397 : nb078AlphaDummy388 ≠ nb078AlphaDummy397 := by
  unfold nb078AlphaDummy397
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0394 0)

theorem nb078_alphaDummy_391_ne_398 (g : Var) :
    (nb078AlphaDummy391 g) ≠ (nb078AlphaDummy398 g) := by
  unfold nb078AlphaDummy398
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0395 g) 0)

theorem nb078_alphaDummy_389_ne_401 : nb078AlphaDummy389 ≠ nb078AlphaDummy401 := by
  unfold nb078AlphaDummy401
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0400 0)

theorem nb078_alphaDummy_392_ne_402 (g : Var) :
    (nb078AlphaDummy392 g) ≠ (nb078AlphaDummy402 g) := by
  unfold nb078AlphaDummy402
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0401 g) 0)

theorem nb078_alphaDummy_389_ne_397 : nb078AlphaDummy389 ≠ nb078AlphaDummy397 := by
  unfold nb078AlphaDummy397
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0398 0)

theorem nb078_alphaDummy_392_ne_398 (g : Var) :
    (nb078AlphaDummy392 g) ≠ (nb078AlphaDummy398 g) := by
  unfold nb078AlphaDummy398
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0399 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0034`. -/
@[expose]
noncomputable def nb078SplitAlpha0034 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy379), (nb078AlphaDummy380 g)),
        ((nb078AlphaDummy377), (nb078AlphaDummy378 g)),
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
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy379))
          (Class.cab (nb078AlphaDummy373)
            (synWrex (nb078AlphaDummy374) (Class.cv (nb078AlphaDummy367))
              (Wff.classEq (Class.cv (nb078AlphaDummy373))
                (synCphi (Class.cv (nb078AlphaDummy374))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy379)) (Class.cab (nb078AlphaDummy373)
              (synWrex (nb078AlphaDummy374) (Class.cv (nb078AlphaDummy367))
                (Wff.classEq (Class.cv (nb078AlphaDummy373))
                  (synCphi (Class.cv (nb078AlphaDummy374)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy380 g))
          (Class.cab (nb078AlphaDummy375 g)
            (synWrex (nb078AlphaDummy376 g) (Class.cv (nb078AlphaDummy369 g))
              (Wff.classEq (Class.cv (nb078AlphaDummy375 g))
                (synCphi (Class.cv (nb078AlphaDummy376 g))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy380 g))
            (Class.cab (nb078AlphaDummy375 g)
              (synWrex (nb078AlphaDummy376 g) (Class.cv (nb078AlphaDummy369 g))
                (Wff.classEq (Class.cv (nb078AlphaDummy375 g))
                  (synCphi (Class.cv (nb078AlphaDummy376 g))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_367_ne_374 (nb078_alphaDummy_369_ne_376 g) <|
      TAlphaVar.there nb078_alphaDummy_367_ne_373 (nb078_alphaDummy_369_ne_375 g) <|
      TAlphaVar.there nb078_alphaDummy_367_ne_379 (nb078_alphaDummy_369_ne_380 g) <|
      TAlphaVar.there nb078_alphaDummy_367_ne_377 (nb078_alphaDummy_369_ne_378 g) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy001))).fv) (by decide))
        (freshVar_injective (((Class.cv g)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy367))).fv ∪ ((Class.cv
            (nb078AlphaDummy368))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy369 g))).fv ∪ ((Class.cv (nb078AlphaDummy370
            g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_374_ne_381 (nb078_alphaDummy_376_ne_383 g) <|
      TAlphaVar.there nb078_alphaDummy_374_ne_382 (nb078_alphaDummy_376_ne_384 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy374))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy376 g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_381_ne_388 (nb078_alphaDummy_383_ne_391 g) <|
              TAlphaVar.there nb078_alphaDummy_381_ne_387 (nb078_alphaDummy_383_ne_390 g) <|
              TAlphaVar.there nb078_alphaDummy_381_ne_385 (nb078_alphaDummy_383_ne_386 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_388_ne_395 (nb078_alphaDummy_391_ne_396 g) <|
                      TAlphaVar.there nb078_alphaDummy_388_ne_393 (nb078_alphaDummy_391_ne_394 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy381))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy383 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_389_ne_395 (nb078_alphaDummy_392_ne_396 g) <|
                  TAlphaVar.there nb078_alphaDummy_389_ne_393 (nb078_alphaDummy_392_ne_394 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy381))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy383 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy381))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy383 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_388_ne_399 (nb078_alphaDummy_391_ne_400 g) <|
              TAlphaVar.there nb078_alphaDummy_388_ne_397 (nb078_alphaDummy_391_ne_398 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy381))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy383 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_389_ne_401 (nb078_alphaDummy_392_ne_402 g) <|
          TAlphaVar.there nb078_alphaDummy_389_ne_397 (nb078_alphaDummy_392_ne_398 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_381_ne_385 (nb078_alphaDummy_383_ne_386 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_381_ne_385 (nb078_alphaDummy_383_ne_386 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_381_ne_385 (nb078_alphaDummy_383_ne_386 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part065`. -/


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

theorem nb078_alphaDummy_374_ne_407 : nb078AlphaDummy374 ≠ nb078AlphaDummy407 := by
  unfold nb078AlphaDummy407
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0410 0)

theorem nb078_alphaDummy_376_ne_408 (g : Var) :
    (nb078AlphaDummy376 g) ≠ (nb078AlphaDummy408 g) := by
  unfold nb078AlphaDummy408
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0411 g) 0)

theorem nb078_alphaDummy_374_ne_405 : nb078AlphaDummy374 ≠ nb078AlphaDummy405 := by
  unfold nb078AlphaDummy405
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0408 0)

theorem nb078_alphaDummy_376_ne_406 (g : Var) :
    (nb078AlphaDummy376 g) ≠ (nb078AlphaDummy406 g) := by
  unfold nb078AlphaDummy406
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0409 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0035`. -/
@[expose]
noncomputable def nb078SplitAlpha0035 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy407), (nb078AlphaDummy408 g)),
        ((nb078AlphaDummy405), (nb078AlphaDummy406 g)),
        ((nb078AlphaDummy374), (nb078AlphaDummy376 g)),
        ((nb078AlphaDummy373), (nb078AlphaDummy375 g)),
        ((nb078AlphaDummy403), (nb078AlphaDummy404 g)),
        ((nb078AlphaDummy377), (nb078AlphaDummy378 g)),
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
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy407))
          (synCphi (Class.cv (nb078AlphaDummy374)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy407))
            (synCphi (Class.cv (nb078AlphaDummy374))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy408 g))
          (synCphi (Class.cv (nb078AlphaDummy376 g)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy408 g))
            (synCphi (Class.cv (nb078AlphaDummy376 g)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_374_ne_381 (nb078_alphaDummy_376_ne_383 g) <|
      TAlphaVar.there nb078_alphaDummy_374_ne_382 (nb078_alphaDummy_376_ne_384 g) <|
      TAlphaVar.there nb078_alphaDummy_374_ne_407 (nb078_alphaDummy_376_ne_408 g) <|
      TAlphaVar.there nb078_alphaDummy_374_ne_405 (nb078_alphaDummy_376_ne_406 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy374))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy376 g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_381_ne_388 (nb078_alphaDummy_383_ne_391 g) <|
              TAlphaVar.there nb078_alphaDummy_381_ne_387 (nb078_alphaDummy_383_ne_390 g) <|
              TAlphaVar.there nb078_alphaDummy_381_ne_385 (nb078_alphaDummy_383_ne_386 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_388_ne_395 (nb078_alphaDummy_391_ne_396 g) <|
                      TAlphaVar.there nb078_alphaDummy_388_ne_393 (nb078_alphaDummy_391_ne_394 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy381))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy383 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_389_ne_395 (nb078_alphaDummy_392_ne_396 g) <|
                  TAlphaVar.there nb078_alphaDummy_389_ne_393 (nb078_alphaDummy_392_ne_394 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy381))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy383 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy381))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy383 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_388_ne_399 (nb078_alphaDummy_391_ne_400 g) <|
              TAlphaVar.there nb078_alphaDummy_388_ne_397 (nb078_alphaDummy_391_ne_398 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy381))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy383 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_389_ne_401 (nb078_alphaDummy_392_ne_402 g) <|
          TAlphaVar.there nb078_alphaDummy_389_ne_397 (nb078_alphaDummy_392_ne_398 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_381_ne_385 (nb078_alphaDummy_383_ne_386 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_381_ne_385 (nb078_alphaDummy_383_ne_386 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_381_ne_385 (nb078_alphaDummy_383_ne_386 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
