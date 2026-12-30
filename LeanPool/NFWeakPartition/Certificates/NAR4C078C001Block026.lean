/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block025

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part085`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0056`. -/
@[expose]
noncomputable def nb078SplitAlpha0056 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy441), (nb078AlphaDummy442 g)),
        ((nb078AlphaDummy410), (nb078AlphaDummy412 g)),
        ((nb078AlphaDummy409), (nb078AlphaDummy411 g)),
        ((nb078AlphaDummy439), (nb078AlphaDummy440 g)),
        ((nb078AlphaDummy413), (nb078AlphaDummy414 g)),
        ((nb078AlphaDummy368), (nb078AlphaDummy370 g)),
        ((nb078AlphaDummy367), (nb078AlphaDummy369 g)),
        ((nb078AlphaDummy371), (nb078AlphaDummy372 g)),
        ((nb078AlphaDummy482), (nb078AlphaDummy484 g)),
        ((nb078AlphaDummy481), (nb078AlphaDummy483 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy441))
          (synCcompl (synCphi (Class.cv (nb078AlphaDummy410))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy441)) (synCcompl (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy442 g))
          (synCcompl (synCphi (Class.cv (nb078AlphaDummy412 g))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy442 g))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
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
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_424_ne_431
                            (nb078_alphaDummy_427_ne_432 g) <| TAlphaVar.there
                            nb078_alphaDummy_424_ne_429 (nb078_alphaDummy_427_ne_430 g) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy417))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy419 g))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_425_ne_431 (nb078_alphaDummy_428_ne_432 g) <|
                      TAlphaVar.there nb078_alphaDummy_425_ne_429 (nb078_alphaDummy_428_ne_430 g) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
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
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb078_alphaDummy_001_ne_482 : nb078AlphaDummy001 ≠ nb078AlphaDummy482 := by
  unfold nb078AlphaDummy482
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0538 1)

theorem nb078_alphaDummy_g_ne_484 (g : Var) : g ≠ (nb078AlphaDummy484 g) := by
  unfold nb078AlphaDummy484
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0539 g) 1)

theorem nb078_alphaDummy_001_ne_481 : nb078AlphaDummy001 ≠ nb078AlphaDummy481 := by
  unfold nb078AlphaDummy481
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0538 0)

theorem nb078_alphaDummy_g_ne_483 (g : Var) : g ≠ (nb078AlphaDummy483 g) := by
  unfold nb078AlphaDummy483
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0539 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0057`. -/
@[expose]
noncomputable def nb078SplitAlpha0057 (x : Var) (y : Var) (g : Var) (dv_g_y : g ≠ y) :
    TAlphaWff
      [((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (synWfun (Class.cv (nb078AlphaDummy001))) (Wff.neg
          (Wff.classEq (synCdm (Class.cv (nb078AlphaDummy001)))
            (Class.cv (nb078AlphaDummy004)))))
      (Wff.imp (synWfun (Class.cv g))
        (Wff.neg (Wff.classEq (synCdm (Class.cv g)) (Class.cv y)))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex (TAlphaWff.ex (TAlphaWff.neg (nb078SplitAlpha0040 x y g)))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfReflOn _ (synCid) (nb078WppRefl0136 x y g)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_288_ne_293)
                (Ne.symm (nb078_alphaDummy_291_ne_294 g)) <| TAlphaVar.there
                (Ne.symm nb078_alphaDummy_287_ne_293) (Ne.symm (nb078_alphaDummy_290_ne_294 g)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0041 x y g))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex (TAlphaWff.neg (nb078SplitAlpha0042 x y g))) <| TAlphaWff.ex <|
      TAlphaWff.conj
        (TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0043 x y g))) <|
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
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab (nb078SplitAlpha0044 x y g)) <| TAlphaClass.cab <| TAlphaWff.ex <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_368_ne_371)
                    (Ne.symm (nb078_alphaDummy_370_ne_372 g)) <| TAlphaVar.there
                    (Ne.symm nb078_alphaDummy_367_ne_371)
                    (Ne.symm (nb078_alphaDummy_369_ne_372 g)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0045 x y g))) <|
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
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0046 x y g))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
                (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0047 x y g))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_367_ne_410 (nb078_alphaDummy_369_ne_412 g) <|
                  TAlphaVar.there nb078_alphaDummy_367_ne_409 (nb078_alphaDummy_369_ne_411 g) <|
                  TAlphaVar.there nb078_alphaDummy_367_ne_439 (nb078_alphaDummy_369_ne_440 g) <|
                  TAlphaVar.there nb078_alphaDummy_367_ne_413 (nb078_alphaDummy_369_ne_414 g) <|
                  TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0048 x y g))) <|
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
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0049 x y g))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_288_ne_446 (nb078_alphaDummy_291_ne_448 g) <|
              TAlphaVar.there nb078_alphaDummy_288_ne_445 (nb078_alphaDummy_291_ne_447 g) <|
              TAlphaVar.there nb078_alphaDummy_288_ne_475 (nb078_alphaDummy_291_ne_476 g) <|
              TAlphaVar.there nb078_alphaDummy_288_ne_449 (nb078_alphaDummy_291_ne_450 g) <|
              TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab (nb078SplitAlpha0050 x y g)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_001_ne_289 (nb078_alphaDummy_g_ne_292 g) <|
      TAlphaVar.there nb078_alphaDummy_001_ne_288 (nb078_alphaDummy_g_ne_291 g) <|
      TAlphaVar.there nb078_alphaDummy_001_ne_287 (nb078_alphaDummy_g_ne_290 g) <|
      TAlphaVar.there nb078_alphaDummy_001_ne_293 (nb078_alphaDummy_g_ne_294 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
        (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0052 x y g)))) <|
      TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_368_ne_371)
                (Ne.symm (nb078_alphaDummy_370_ne_372 g)) <| TAlphaVar.there
                (Ne.symm nb078_alphaDummy_367_ne_371) (Ne.symm (nb078_alphaDummy_369_ne_372 g)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0053 x y g))) <|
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
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0054 x y g))) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0055 x y g))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_367_ne_410 (nb078_alphaDummy_369_ne_412 g) <|
              TAlphaVar.there nb078_alphaDummy_367_ne_409 (nb078_alphaDummy_369_ne_411 g) <|
              TAlphaVar.there nb078_alphaDummy_367_ne_439 (nb078_alphaDummy_369_ne_440 g) <|
              TAlphaVar.there nb078_alphaDummy_367_ne_413 (nb078_alphaDummy_369_ne_414 g) <|
              TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0056 x y g))) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_001_ne_368 (nb078_alphaDummy_g_ne_370 g) <|
      TAlphaVar.there nb078_alphaDummy_001_ne_367 (nb078_alphaDummy_g_ne_369 g) <|
      TAlphaVar.there nb078_alphaDummy_001_ne_371 (nb078_alphaDummy_g_ne_372 g) <|
      TAlphaVar.there nb078_alphaDummy_001_ne_482 (nb078_alphaDummy_g_ne_484 g) <|
      TAlphaVar.there nb078_alphaDummy_001_ne_481 (nb078_alphaDummy_g_ne_483 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cv <|
  TAlphaVar.there (freshVar_injective _ (by decide)) (Ne.symm dv_g_y) (TAlphaVar.here _ _ _)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part086`. -/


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

theorem nb078_alphaDummy_526_ne_530 : nb078AlphaDummy526 ≠ nb078AlphaDummy530 := by
  unfold nb078AlphaDummy530
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0540 1)

theorem nb078_alphaDummy_528_ne_532 (g : Var) :
    (nb078AlphaDummy528 g) ≠ (nb078AlphaDummy532 g) := by
  unfold nb078AlphaDummy532
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0542 g) 1)

theorem nb078_alphaDummy_526_ne_529 : nb078AlphaDummy526 ≠ nb078AlphaDummy529 := by
  unfold nb078AlphaDummy529
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0540 0)

theorem nb078_alphaDummy_528_ne_531 (g : Var) :
    (nb078AlphaDummy528 g) ≠ (nb078AlphaDummy531 g) := by
  unfold nb078AlphaDummy531
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0542 g) 0)

theorem nb078_alphaDummy_526_ne_535 : nb078AlphaDummy526 ≠ nb078AlphaDummy535 := by
  unfold nb078AlphaDummy535
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0544 0)

theorem nb078_alphaDummy_528_ne_536 (g : Var) :
    (nb078AlphaDummy528 g) ≠ (nb078AlphaDummy536 g) := by
  unfold nb078AlphaDummy536
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0545 g) 0)

theorem nb078_alphaDummy_526_ne_533 : nb078AlphaDummy526 ≠ nb078AlphaDummy533 := by
  unfold nb078AlphaDummy533
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0541 0)

theorem nb078_alphaDummy_528_ne_534 (g : Var) :
    (nb078AlphaDummy528 g) ≠ (nb078AlphaDummy534 g) := by
  unfold nb078AlphaDummy534
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0543 g) 0)

theorem nb078_alphaDummy_530_ne_537 : nb078AlphaDummy530 ≠ nb078AlphaDummy537 := by
  unfold nb078AlphaDummy537
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0546 0)

theorem nb078_alphaDummy_532_ne_539 (g : Var) :
    (nb078AlphaDummy532 g) ≠ (nb078AlphaDummy539 g) := by
  unfold nb078AlphaDummy539
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0547 g) 0)

theorem nb078_alphaDummy_530_ne_538 : nb078AlphaDummy530 ≠ nb078AlphaDummy538 := by
  unfold nb078AlphaDummy538
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0546 1)

theorem nb078_alphaDummy_532_ne_540 (g : Var) :
    (nb078AlphaDummy532 g) ≠ (nb078AlphaDummy540 g) := by
  unfold nb078AlphaDummy540
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0547 g) 1)

theorem nb078_alphaDummy_537_ne_544 : nb078AlphaDummy537 ≠ nb078AlphaDummy544 := by
  unfold nb078AlphaDummy544
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0550 1)

theorem nb078_alphaDummy_539_ne_547 (g : Var) :
    (nb078AlphaDummy539 g) ≠ (nb078AlphaDummy547 g) := by
  unfold nb078AlphaDummy547
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0551 g) 1)

theorem nb078_alphaDummy_537_ne_543 : nb078AlphaDummy537 ≠ nb078AlphaDummy543 := by
  unfold nb078AlphaDummy543
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0550 0)

theorem nb078_alphaDummy_539_ne_546 (g : Var) :
    (nb078AlphaDummy539 g) ≠ (nb078AlphaDummy546 g) := by
  unfold nb078AlphaDummy546
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0551 g) 0)

theorem nb078_alphaDummy_537_ne_541 : nb078AlphaDummy537 ≠ nb078AlphaDummy541 := by
  unfold nb078AlphaDummy541
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0548 0)

theorem nb078_alphaDummy_539_ne_542 (g : Var) :
    (nb078AlphaDummy539 g) ≠ (nb078AlphaDummy542 g) := by
  unfold nb078AlphaDummy542
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0549 g) 0)

theorem nb078_alphaDummy_544_ne_551 : nb078AlphaDummy544 ≠ nb078AlphaDummy551 := by
  unfold nb078AlphaDummy551
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0554 0)

theorem nb078_alphaDummy_547_ne_552 (g : Var) :
    (nb078AlphaDummy547 g) ≠ (nb078AlphaDummy552 g) := by
  unfold nb078AlphaDummy552
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0555 g) 0)

theorem nb078_alphaDummy_544_ne_549 : nb078AlphaDummy544 ≠ nb078AlphaDummy549 := by
  unfold nb078AlphaDummy549
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0552 0)

theorem nb078_alphaDummy_547_ne_550 (g : Var) :
    (nb078AlphaDummy547 g) ≠ (nb078AlphaDummy550 g) := by
  unfold nb078AlphaDummy550
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0553 g) 0)

theorem nb078_alphaDummy_545_ne_551 : nb078AlphaDummy545 ≠ nb078AlphaDummy551 := by
  unfold nb078AlphaDummy551
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0558 0)

theorem nb078_alphaDummy_548_ne_552 (g : Var) :
    (nb078AlphaDummy548 g) ≠ (nb078AlphaDummy552 g) := by
  unfold nb078AlphaDummy552
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0559 g) 0)

theorem nb078_alphaDummy_545_ne_549 : nb078AlphaDummy545 ≠ nb078AlphaDummy549 := by
  unfold nb078AlphaDummy549
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0556 0)

theorem nb078_alphaDummy_548_ne_550 (g : Var) :
    (nb078AlphaDummy548 g) ≠ (nb078AlphaDummy550 g) := by
  unfold nb078AlphaDummy550
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0557 g) 0)

theorem nb078_alphaDummy_544_ne_555 : nb078AlphaDummy544 ≠ nb078AlphaDummy555 := by
  unfold nb078AlphaDummy555
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0562 0)

theorem nb078_alphaDummy_547_ne_556 (g : Var) :
    (nb078AlphaDummy547 g) ≠ (nb078AlphaDummy556 g) := by
  unfold nb078AlphaDummy556
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0563 g) 0)

theorem nb078_alphaDummy_544_ne_553 : nb078AlphaDummy544 ≠ nb078AlphaDummy553 := by
  unfold nb078AlphaDummy553
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0560 0)

theorem nb078_alphaDummy_547_ne_554 (g : Var) :
    (nb078AlphaDummy547 g) ≠ (nb078AlphaDummy554 g) := by
  unfold nb078AlphaDummy554
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0561 g) 0)

theorem nb078_alphaDummy_545_ne_557 : nb078AlphaDummy545 ≠ nb078AlphaDummy557 := by
  unfold nb078AlphaDummy557
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0566 0)

theorem nb078_alphaDummy_548_ne_558 (g : Var) :
    (nb078AlphaDummy548 g) ≠ (nb078AlphaDummy558 g) := by
  unfold nb078AlphaDummy558
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0567 g) 0)

theorem nb078_alphaDummy_545_ne_553 : nb078AlphaDummy545 ≠ nb078AlphaDummy553 := by
  unfold nb078AlphaDummy553
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0564 0)

theorem nb078_alphaDummy_548_ne_554 (g : Var) :
    (nb078AlphaDummy548 g) ≠ (nb078AlphaDummy554 g) := by
  unfold nb078AlphaDummy554
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0565 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0058`. -/
@[expose]
noncomputable def nb078SplitAlpha0058 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy535), (nb078AlphaDummy536 g)),
        ((nb078AlphaDummy533), (nb078AlphaDummy534 g)),
        ((nb078AlphaDummy526), (nb078AlphaDummy528 g)),
        ((nb078AlphaDummy525), (nb078AlphaDummy527 g)),
        ((nb078AlphaDummy523), (nb078AlphaDummy524 x g)),
        ((nb078AlphaDummy521), (nb078AlphaDummy522 x g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy535))
          (Class.cab (nb078AlphaDummy529)
            (synWrex (nb078AlphaDummy530) (Class.cv (nb078AlphaDummy526))
              (Wff.classEq (Class.cv (nb078AlphaDummy529))
                (synCphi (Class.cv (nb078AlphaDummy530))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy535)) (Class.cab (nb078AlphaDummy529)
              (synWrex (nb078AlphaDummy530) (Class.cv (nb078AlphaDummy526))
                (Wff.classEq (Class.cv (nb078AlphaDummy529))
                  (synCphi (Class.cv (nb078AlphaDummy530)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy536 g))
          (Class.cab (nb078AlphaDummy531 g)
            (synWrex (nb078AlphaDummy532 g) (Class.cv (nb078AlphaDummy528 g))
              (Wff.classEq (Class.cv (nb078AlphaDummy531 g))
                (synCphi (Class.cv (nb078AlphaDummy532 g))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy536 g))
            (Class.cab (nb078AlphaDummy531 g)
              (synWrex (nb078AlphaDummy532 g) (Class.cv (nb078AlphaDummy528 g))
                (Wff.classEq (Class.cv (nb078AlphaDummy531 g))
                  (synCphi (Class.cv (nb078AlphaDummy532 g))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_526_ne_530 (nb078_alphaDummy_528_ne_532 g) <|
      TAlphaVar.there nb078_alphaDummy_526_ne_529 (nb078_alphaDummy_528_ne_531 g) <|
      TAlphaVar.there nb078_alphaDummy_526_ne_535 (nb078_alphaDummy_528_ne_536 g) <|
      TAlphaVar.there nb078_alphaDummy_526_ne_533 (nb078_alphaDummy_528_ne_534 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy526))).fv ∪ ((Class.cv
            (nb078AlphaDummy525))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy528 g))).fv ∪ ((Class.cv (nb078AlphaDummy527
            g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_530_ne_537 (nb078_alphaDummy_532_ne_539 g) <|
      TAlphaVar.there nb078_alphaDummy_530_ne_538 (nb078_alphaDummy_532_ne_540 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy530))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy532 g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_537_ne_544 (nb078_alphaDummy_539_ne_547 g) <|
              TAlphaVar.there nb078_alphaDummy_537_ne_543 (nb078_alphaDummy_539_ne_546 g) <|
              TAlphaVar.there nb078_alphaDummy_537_ne_541 (nb078_alphaDummy_539_ne_542 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_544_ne_551 (nb078_alphaDummy_547_ne_552 g) <|
                      TAlphaVar.there nb078_alphaDummy_544_ne_549 (nb078_alphaDummy_547_ne_550 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy537))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy539 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_545_ne_551 (nb078_alphaDummy_548_ne_552 g) <|
                  TAlphaVar.there nb078_alphaDummy_545_ne_549 (nb078_alphaDummy_548_ne_550 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy537))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy539 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy537))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy539 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_544_ne_555 (nb078_alphaDummy_547_ne_556 g) <|
              TAlphaVar.there nb078_alphaDummy_544_ne_553 (nb078_alphaDummy_547_ne_554 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy537))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy539 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_545_ne_557 (nb078_alphaDummy_548_ne_558 g) <|
          TAlphaVar.there nb078_alphaDummy_545_ne_553 (nb078_alphaDummy_548_ne_554 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_537_ne_541 (nb078_alphaDummy_539_ne_542 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_537_ne_541 (nb078_alphaDummy_539_ne_542 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_537_ne_541 (nb078_alphaDummy_539_ne_542 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
