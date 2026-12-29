/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block022

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part076`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0047`. -/
@[expose]
noncomputable def nb078SplitAlpha0047 (x : Var) (y : Var) (g : Var) :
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

/-! Certificates from `NAR4C078C001Part077`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0048`. -/
@[expose]
noncomputable def nb078SplitAlpha0048 (x : Var) (y : Var) (g : Var) :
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

/-! Certificates from `NAR4C078C001Part078`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0049`. -/
@[expose]
noncomputable def nb078SplitAlpha0049 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy451), (nb078AlphaDummy452 g)),
        ((nb078AlphaDummy449), (nb078AlphaDummy450 g)),
        ((nb078AlphaDummy289), (nb078AlphaDummy292 g)),
        ((nb078AlphaDummy288), (nb078AlphaDummy291 g)),
        ((nb078AlphaDummy287), (nb078AlphaDummy290 g)),
        ((nb078AlphaDummy293), (nb078AlphaDummy294 g)),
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
