/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block033

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part105`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0079`. -/
@[expose]
noncomputable def nb078SplitAlpha0079 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy415), (nb078AlphaDummy416 g)),
        ((nb078AlphaDummy413), (nb078AlphaDummy414 g)),
        ((nb078AlphaDummy368), (nb078AlphaDummy370 g)),
        ((nb078AlphaDummy367), (nb078AlphaDummy369 g)),
        ((nb078AlphaDummy371), (nb078AlphaDummy372 g)),
        ((nb078AlphaDummy571), (nb078AlphaDummy574 g)),
        ((nb078AlphaDummy570), (nb078AlphaDummy573 g)),
        ((nb078AlphaDummy569), (nb078AlphaDummy572 g)),
        ((nb078AlphaDummy575), (nb078AlphaDummy576 g)),
        ((nb078AlphaDummy567), (nb078AlphaDummy568 g)),
        ((nb078AlphaDummy565), (nb078AlphaDummy566 g)),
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

/-! Certificates from `NAR4C078C001Part106`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0080`. -/
@[expose]
noncomputable def nb078SplitAlpha0080 (x : Var) (y : Var) (g : Var) :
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
        ((nb078AlphaDummy571), (nb078AlphaDummy574 g)),
        ((nb078AlphaDummy570), (nb078AlphaDummy573 g)),
        ((nb078AlphaDummy569), (nb078AlphaDummy572 g)),
        ((nb078AlphaDummy575), (nb078AlphaDummy576 g)),
        ((nb078AlphaDummy567), (nb078AlphaDummy568 g)),
        ((nb078AlphaDummy565), (nb078AlphaDummy566 g)),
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

theorem nb078_alphaDummy_570_ne_575 : nb078AlphaDummy570 ≠ nb078AlphaDummy575 := by
  unfold nb078AlphaDummy575
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0590 0)

theorem nb078_alphaDummy_573_ne_576 (g : Var) :
    (nb078AlphaDummy573 g) ≠ (nb078AlphaDummy576 g) := by
  unfold nb078AlphaDummy576
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0591 g) 0)

theorem nb078_alphaDummy_569_ne_575 : nb078AlphaDummy569 ≠ nb078AlphaDummy575 := by
  unfold nb078AlphaDummy575
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0588 0)

theorem nb078_alphaDummy_572_ne_576 (g : Var) :
    (nb078AlphaDummy572 g) ≠ (nb078AlphaDummy576 g) := by
  unfold nb078AlphaDummy576
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0589 g) 0)

theorem nb078_alphaDummy_570_ne_578 : nb078AlphaDummy570 ≠ nb078AlphaDummy578 := by
  unfold nb078AlphaDummy578
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0620 1)

theorem nb078_alphaDummy_573_ne_580 (g : Var) :
    (nb078AlphaDummy573 g) ≠ (nb078AlphaDummy580 g) := by
  unfold nb078AlphaDummy580
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0622 g) 1)

theorem nb078_alphaDummy_570_ne_577 : nb078AlphaDummy570 ≠ nb078AlphaDummy577 := by
  unfold nb078AlphaDummy577
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0620 0)

theorem nb078_alphaDummy_573_ne_579 (g : Var) :
    (nb078AlphaDummy573 g) ≠ (nb078AlphaDummy579 g) := by
  unfold nb078AlphaDummy579
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0622 g) 0)

theorem nb078_alphaDummy_570_ne_607 : nb078AlphaDummy570 ≠ nb078AlphaDummy607 := by
  unfold nb078AlphaDummy607
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0624 0)

theorem nb078_alphaDummy_573_ne_608 (g : Var) :
    (nb078AlphaDummy573 g) ≠ (nb078AlphaDummy608 g) := by
  unfold nb078AlphaDummy608
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0625 g) 0)

theorem nb078_alphaDummy_570_ne_581 : nb078AlphaDummy570 ≠ nb078AlphaDummy581 := by
  unfold nb078AlphaDummy581
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0621 0)

theorem nb078_alphaDummy_573_ne_582 (g : Var) :
    (nb078AlphaDummy573 g) ≠ (nb078AlphaDummy582 g) := by
  unfold nb078AlphaDummy582
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0623 g) 0)

theorem nb078_alphaDummy_571_ne_614 : nb078AlphaDummy571 ≠ nb078AlphaDummy614 := by
  unfold nb078AlphaDummy614
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0658 1)

theorem nb078_alphaDummy_574_ne_616 (g : Var) :
    (nb078AlphaDummy574 g) ≠ (nb078AlphaDummy616 g) := by
  unfold nb078AlphaDummy616
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0660 g) 1)

theorem nb078_alphaDummy_571_ne_613 : nb078AlphaDummy571 ≠ nb078AlphaDummy613 := by
  unfold nb078AlphaDummy613
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0658 0)

theorem nb078_alphaDummy_574_ne_615 (g : Var) :
    (nb078AlphaDummy574 g) ≠ (nb078AlphaDummy615 g) := by
  unfold nb078AlphaDummy615
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0660 g) 0)

theorem nb078_alphaDummy_571_ne_643 : nb078AlphaDummy571 ≠ nb078AlphaDummy643 := by
  unfold nb078AlphaDummy643
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0662 0)

theorem nb078_alphaDummy_574_ne_644 (g : Var) :
    (nb078AlphaDummy574 g) ≠ (nb078AlphaDummy644 g) := by
  unfold nb078AlphaDummy644
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0663 g) 0)

theorem nb078_alphaDummy_571_ne_617 : nb078AlphaDummy571 ≠ nb078AlphaDummy617 := by
  unfold nb078AlphaDummy617
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0659 0)

theorem nb078_alphaDummy_574_ne_618 (g : Var) :
    (nb078AlphaDummy574 g) ≠ (nb078AlphaDummy618 g) := by
  unfold nb078AlphaDummy618
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0661 g) 0)

theorem nb078_alphaDummy_570_ne_728 : nb078AlphaDummy570 ≠ nb078AlphaDummy728 := by
  unfold nb078AlphaDummy728
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0788 1)

theorem nb078_alphaDummy_573_ne_730 (g : Var) :
    (nb078AlphaDummy573 g) ≠ (nb078AlphaDummy730 g) := by
  unfold nb078AlphaDummy730
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0790 g) 1)

theorem nb078_alphaDummy_570_ne_727 : nb078AlphaDummy570 ≠ nb078AlphaDummy727 := by
  unfold nb078AlphaDummy727
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0788 0)

theorem nb078_alphaDummy_573_ne_729 (g : Var) :
    (nb078AlphaDummy573 g) ≠ (nb078AlphaDummy729 g) := by
  unfold nb078AlphaDummy729
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0790 g) 0)

theorem nb078_alphaDummy_570_ne_757 : nb078AlphaDummy570 ≠ nb078AlphaDummy757 := by
  unfold nb078AlphaDummy757
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0792 0)

theorem nb078_alphaDummy_573_ne_758 (g : Var) :
    (nb078AlphaDummy573 g) ≠ (nb078AlphaDummy758 g) := by
  unfold nb078AlphaDummy758
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0793 g) 0)

theorem nb078_alphaDummy_570_ne_731 : nb078AlphaDummy570 ≠ nb078AlphaDummy731 := by
  unfold nb078AlphaDummy731
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0789 0)

theorem nb078_alphaDummy_573_ne_732 (g : Var) :
    (nb078AlphaDummy573 g) ≠ (nb078AlphaDummy732 g) := by
  unfold nb078AlphaDummy732
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0791 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0081`. -/
@[expose]
noncomputable def nb078SplitAlpha0081 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy570), (nb078AlphaDummy573 g)),
        ((nb078AlphaDummy569), (nb078AlphaDummy572 g)),
        ((nb078AlphaDummy575), (nb078AlphaDummy576 g)),
        ((nb078AlphaDummy567), (nb078AlphaDummy568 g)),
        ((nb078AlphaDummy565), (nb078AlphaDummy566 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classEq (Class.cv (nb078AlphaDummy575))
          (synCop (Class.cv (nb078AlphaDummy569)) (Class.cv (nb078AlphaDummy570))))
        (Wff.neg (synWex (nb078AlphaDummy571) (synWa
              (synWbr (Class.cv (nb078AlphaDummy569))
                (synCcnv (synCcnv (Class.cv (nb078AlphaDummy001))))
                (Class.cv (nb078AlphaDummy571))) (synWbr (Class.cv (nb078AlphaDummy571))
                (synCcnv (Class.cv (nb078AlphaDummy001)))
                (Class.cv (nb078AlphaDummy570)))))))
      (Wff.imp (Wff.classEq (Class.cv (nb078AlphaDummy576 g))
          (synCop (Class.cv (nb078AlphaDummy572 g)) (Class.cv (nb078AlphaDummy573 g))))
        (Wff.neg (synWex (nb078AlphaDummy574 g) (synWa
              (synWbr (Class.cv (nb078AlphaDummy572 g))
                (synCcnv (synCcnv (Class.cv g))) (Class.cv (nb078AlphaDummy574 g)))
              (synWbr (Class.cv (nb078AlphaDummy574 g)) (synCcnv (Class.cv g))
                (Class.cv (nb078AlphaDummy573 g))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_570_ne_575)
            (Ne.symm (nb078_alphaDummy_573_ne_576 g)) <| TAlphaVar.there
            (Ne.symm nb078_alphaDummy_569_ne_575) (Ne.symm (nb078_alphaDummy_572_ne_576 g)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0062 x y g))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_570_ne_578 (nb078_alphaDummy_573_ne_580 g) <|
          TAlphaVar.there nb078_alphaDummy_570_ne_577 (nb078_alphaDummy_573_ne_579 g) <|
          TAlphaVar.there nb078_alphaDummy_570_ne_607 (nb078_alphaDummy_573_ne_608 g) <|
          TAlphaVar.there nb078_alphaDummy_570_ne_581 (nb078_alphaDummy_573_ne_582 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy569))).fv ∪ ((Class.cv
                (nb078AlphaDummy570))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy572 g))).fv ∪ ((Class.cv
                (nb078AlphaDummy573 g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0063 x y g)))) <|
  TAlphaWff.neg <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0064 x y g))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_571_ne_614 (nb078_alphaDummy_574_ne_616 g) <|
              TAlphaVar.there nb078_alphaDummy_571_ne_613 (nb078_alphaDummy_574_ne_615 g) <|
              TAlphaVar.there nb078_alphaDummy_571_ne_643 (nb078_alphaDummy_574_ne_644 g) <|
              TAlphaVar.there nb078_alphaDummy_571_ne_617 (nb078_alphaDummy_574_ne_618 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy569))).fv ∪ ((Class.cv
                    (nb078AlphaDummy571))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy572 g))).fv ∪ ((Class.cv
                    (nb078AlphaDummy574 g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb078SplitAlpha0065 x y g) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.ex (TAlphaWff.neg (nb078SplitAlpha0074 x y g)))) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0075 x y g))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_570_ne_728 (nb078_alphaDummy_573_ne_730 g) <|
          TAlphaVar.there nb078_alphaDummy_570_ne_727 (nb078_alphaDummy_573_ne_729 g) <|
          TAlphaVar.there nb078_alphaDummy_570_ne_757 (nb078_alphaDummy_573_ne_758 g) <|
          TAlphaVar.there nb078_alphaDummy_570_ne_731 (nb078_alphaDummy_573_ne_732 g) <|
          TAlphaVar.there
            (freshVar_injective (((synCcnv (Class.cv (nb078AlphaDummy001)))).fv ∪ ((synCcnv (synCcnv
                (Class.cv (nb078AlphaDummy001))))).fv) (by decide))
            (freshVar_injective (((synCcnv (Class.cv g))).fv ∪ ((synCcnv (synCcnv (Class.cv
                g)))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy571))).fv ∪ ((Class.cv
                (nb078AlphaDummy570))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy574 g))).fv ∪ ((Class.cv
                (nb078AlphaDummy573 g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb078SplitAlpha0076 x y g) <|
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
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0077 x y g))) <|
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
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0078 x y g))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0079 x y g))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_367_ne_410 (nb078_alphaDummy_369_ne_412 g) <|
          TAlphaVar.there nb078_alphaDummy_367_ne_409 (nb078_alphaDummy_369_ne_411 g) <|
          TAlphaVar.there nb078_alphaDummy_367_ne_439 (nb078_alphaDummy_369_ne_440 g) <|
          TAlphaVar.there nb078_alphaDummy_367_ne_413 (nb078_alphaDummy_369_ne_414 g) <|
          TAlphaVar.there (freshVar_injective (((Class.cv (nb078AlphaDummy001))).fv) (by decide))
            (freshVar_injective (((Class.cv g)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy368))).fv ∪ ((Class.cv
                (nb078AlphaDummy367))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy370 g))).fv ∪ ((Class.cv
                (nb078AlphaDummy369 g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0080 x y g))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
  TAlphaVar.there nb078_alphaDummy_001_ne_368 (nb078_alphaDummy_g_ne_370 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_367 (nb078_alphaDummy_g_ne_369 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_371 (nb078_alphaDummy_g_ne_372 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_571 (nb078_alphaDummy_g_ne_574 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_570 (nb078_alphaDummy_g_ne_573 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_569 (nb078_alphaDummy_g_ne_572 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_575 (nb078_alphaDummy_g_ne_576 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_567 (nb078_alphaDummy_g_ne_568 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_565 (nb078_alphaDummy_g_ne_566 g) (TAlphaVar.here _ _ _)

theorem nb078_wpp_notmem_1930 : (nb078AlphaDummy567) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy567, fv_syn_cid] using (nb078_compact_fv_empty_0454)

theorem nb078_wpp_notmem_1931 (g : Var) : (nb078AlphaDummy568 g) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy568, fv_syn_cid] using (nb078_compact_fv_empty_0455 g)

theorem nb078_wpp_notmem_1932 : (nb078AlphaDummy565) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy565, fv_syn_cid] using (nb078_compact_fv_empty_0456)

theorem nb078_wpp_notmem_1933 (g : Var) : (nb078AlphaDummy566 g) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy566, fv_syn_cid] using (nb078_compact_fv_empty_0457 g)

theorem nb078_compact_envfresh_0273 (x : Var) (y : Var) (g : Var) :
    TEnvFresh
      [((nb078AlphaDummy567), (nb078AlphaDummy568 g)),
        ((nb078AlphaDummy565), (nb078AlphaDummy566 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      ((synCid)).fv :=
  by
  exact
    (TEnvFresh.consFresh (nb078AlphaDummy567) (nb078AlphaDummy568 g)
      (nb078_wpp_notmem_1930) (nb078_wpp_notmem_1931 g)
      (TEnvFresh.consFresh (nb078AlphaDummy565) (nb078AlphaDummy566 g)
        (nb078_wpp_notmem_1932) (nb078_wpp_notmem_1933 g)
        (TEnvFresh.consFresh (nb078AlphaDummy001) g (nb078_wpp_notmem_1220)
          (nb078_wpp_notmem_1221 g)
          (TEnvFresh.consFresh (nb078AlphaDummy004) y (nb078_wpp_notmem_0512)
            (nb078_wpp_notmem_0513 y)
            (TEnvFresh.consFresh (nb078AlphaDummy003) x (nb078_wpp_notmem_0514)
              (nb078_wpp_notmem_0515 x) (TEnvFresh.nil ((synCid)).fv))))))

/-- Checked nominal proof certificate identified upstream as `nb078_wpp_refl_0273`. -/
@[expose]
noncomputable def nb078WppRefl0273 (x : Var) (y : Var) (g : Var) :
    TReflOn
      [((nb078AlphaDummy567), (nb078AlphaDummy568 g)),
        ((nb078AlphaDummy565), (nb078AlphaDummy566 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      ((synCid)).fv :=
  TEnvFresh.reflOn (nb078_compact_envfresh_0273 x y g)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
