/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C090C001Block028

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C090C001Part083`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0061`. -/
@[expose]
noncomputable def nb090SplitAlpha0061 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy499 A), (nb090AlphaDummy500 h)),
        ((nb090AlphaDummy468 A), (nb090AlphaDummy470 h)),
        ((nb090AlphaDummy467 A), (nb090AlphaDummy469 h)),
        ((nb090AlphaDummy497 A), (nb090AlphaDummy498 h)),
        ((nb090AlphaDummy471 A), (nb090AlphaDummy472 h)),
        ((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy499 A))
          (synCcompl (synCphi (Class.cv (nb090AlphaDummy468 A))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy499 A)) (synCcompl (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy500 h))
          (synCcompl (synCphi (Class.cv (nb090AlphaDummy470 h))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy500 h))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_468_ne_475 A) (nb090_alphaDummy_470_ne_477 h) <|
          TAlphaVar.there (nb090_alphaDummy_468_ne_476 A) (nb090_alphaDummy_470_ne_478 h) <|
          TAlphaVar.there (nb090_alphaDummy_468_ne_501 A) (nb090_alphaDummy_470_ne_502 h) <|
          TAlphaVar.there (nb090_alphaDummy_468_ne_499 A) (nb090_alphaDummy_470_ne_500 h) <|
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
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_482_ne_489 A)
                            (nb090_alphaDummy_485_ne_490 h) <| TAlphaVar.there
                            (nb090_alphaDummy_482_ne_487 A) (nb090_alphaDummy_485_ne_488 h) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb090AlphaDummy475 A))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb090AlphaDummy477 h))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_483_ne_489 A)
                        (nb090_alphaDummy_486_ne_490 h) <| TAlphaVar.there
                        (nb090_alphaDummy_483_ne_487 A) (nb090_alphaDummy_486_ne_488 h) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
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
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part084`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0062`. -/
@[expose]
noncomputable def nb090SplitAlpha0062 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy515 A), (nb090AlphaDummy516 h)),
        ((nb090AlphaDummy513 A), (nb090AlphaDummy514 h)),
        ((nb090AlphaDummy504 A), (nb090AlphaDummy506 h)),
        ((nb090AlphaDummy503 A), (nb090AlphaDummy505 h)),
        ((nb090AlphaDummy507 A), (nb090AlphaDummy508 h)),
        ((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy515 A))
          (Class.cab (nb090AlphaDummy509 A)
            (synWrex (nb090AlphaDummy510 A) (Class.cv (nb090AlphaDummy503 A))
              (Wff.classEq (Class.cv (nb090AlphaDummy509 A))
                (synCphi (Class.cv (nb090AlphaDummy510 A))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy515 A))
            (Class.cab (nb090AlphaDummy509 A)
              (synWrex (nb090AlphaDummy510 A) (Class.cv (nb090AlphaDummy503 A))
                (Wff.classEq (Class.cv (nb090AlphaDummy509 A))
                  (synCphi (Class.cv (nb090AlphaDummy510 A)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy516 h))
          (Class.cab (nb090AlphaDummy511 h)
            (synWrex (nb090AlphaDummy512 h) (Class.cv (nb090AlphaDummy505 h))
              (Wff.classEq (Class.cv (nb090AlphaDummy511 h))
                (synCphi (Class.cv (nb090AlphaDummy512 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy516 h))
            (Class.cab (nb090AlphaDummy511 h)
              (synWrex (nb090AlphaDummy512 h) (Class.cv (nb090AlphaDummy505 h))
                (Wff.classEq (Class.cv (nb090AlphaDummy511 h))
                  (synCphi (Class.cv (nb090AlphaDummy512 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_503_ne_510 A) (nb090_alphaDummy_505_ne_512 h) <|
      TAlphaVar.there (nb090_alphaDummy_503_ne_509 A) (nb090_alphaDummy_505_ne_511 h) <|
      TAlphaVar.there (nb090_alphaDummy_503_ne_515 A) (nb090_alphaDummy_505_ne_516 h) <|
      TAlphaVar.there (nb090_alphaDummy_503_ne_513 A) (nb090_alphaDummy_505_ne_514 h) <|
      TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb090AlphaDummy000 A)))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy503 A))).fv ∪ ((Class.cv (nb090AlphaDummy504
            A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy505 h))).fv ∪ ((Class.cv (nb090AlphaDummy506
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_510_ne_517 A) (nb090_alphaDummy_512_ne_519 h) <|
      TAlphaVar.there (nb090_alphaDummy_510_ne_518 A) (nb090_alphaDummy_512_ne_520 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy510 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy512 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_517_ne_524 A) (nb090_alphaDummy_519_ne_527 h) <|
              TAlphaVar.there (nb090_alphaDummy_517_ne_523 A) (nb090_alphaDummy_519_ne_526 h) <|
              TAlphaVar.there (nb090_alphaDummy_517_ne_521 A) (nb090_alphaDummy_519_ne_522 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_524_ne_531 A)
                        (nb090_alphaDummy_527_ne_532 h) <| TAlphaVar.there
                        (nb090_alphaDummy_524_ne_529 A) (nb090_alphaDummy_527_ne_530 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy517 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy519 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_525_ne_531 A) (nb090_alphaDummy_528_ne_532 h) <|
                  TAlphaVar.there (nb090_alphaDummy_525_ne_529 A) (nb090_alphaDummy_528_ne_530 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy517 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy519 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy517 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy519 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_524_ne_535 A) (nb090_alphaDummy_527_ne_536 h) <|
              TAlphaVar.there (nb090_alphaDummy_524_ne_533 A) (nb090_alphaDummy_527_ne_534 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy517 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy519 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_525_ne_537 A) (nb090_alphaDummy_528_ne_538 h) <|
          TAlphaVar.there (nb090_alphaDummy_525_ne_533 A) (nb090_alphaDummy_528_ne_534 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_517_ne_521 A) (nb090_alphaDummy_519_ne_522 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_517_ne_521 A) (nb090_alphaDummy_519_ne_522 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_517_ne_521 A) (nb090_alphaDummy_519_ne_522 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part085`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0063`. -/
@[expose]
noncomputable def nb090SplitAlpha0063 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy543 A), (nb090AlphaDummy544 h)),
        ((nb090AlphaDummy541 A), (nb090AlphaDummy542 h)),
        ((nb090AlphaDummy510 A), (nb090AlphaDummy512 h)),
        ((nb090AlphaDummy509 A), (nb090AlphaDummy511 h)),
        ((nb090AlphaDummy539 A), (nb090AlphaDummy540 h)),
        ((nb090AlphaDummy513 A), (nb090AlphaDummy514 h)),
        ((nb090AlphaDummy504 A), (nb090AlphaDummy506 h)),
        ((nb090AlphaDummy503 A), (nb090AlphaDummy505 h)),
        ((nb090AlphaDummy507 A), (nb090AlphaDummy508 h)),
        ((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy543 A))
          (synCphi (Class.cv (nb090AlphaDummy510 A)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy543 A))
            (synCphi (Class.cv (nb090AlphaDummy510 A))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy544 h))
          (synCphi (Class.cv (nb090AlphaDummy512 h)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy544 h))
            (synCphi (Class.cv (nb090AlphaDummy512 h)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_510_ne_517 A) (nb090_alphaDummy_512_ne_519 h) <|
      TAlphaVar.there (nb090_alphaDummy_510_ne_518 A) (nb090_alphaDummy_512_ne_520 h) <|
      TAlphaVar.there (nb090_alphaDummy_510_ne_543 A) (nb090_alphaDummy_512_ne_544 h) <|
      TAlphaVar.there (nb090_alphaDummy_510_ne_541 A) (nb090_alphaDummy_512_ne_542 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy510 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy512 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_517_ne_524 A) (nb090_alphaDummy_519_ne_527 h) <|
              TAlphaVar.there (nb090_alphaDummy_517_ne_523 A) (nb090_alphaDummy_519_ne_526 h) <|
              TAlphaVar.there (nb090_alphaDummy_517_ne_521 A) (nb090_alphaDummy_519_ne_522 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_524_ne_531 A)
                        (nb090_alphaDummy_527_ne_532 h) <| TAlphaVar.there
                        (nb090_alphaDummy_524_ne_529 A) (nb090_alphaDummy_527_ne_530 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy517 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy519 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_525_ne_531 A) (nb090_alphaDummy_528_ne_532 h) <|
                  TAlphaVar.there (nb090_alphaDummy_525_ne_529 A) (nb090_alphaDummy_528_ne_530 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy517 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy519 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy517 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy519 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_524_ne_535 A) (nb090_alphaDummy_527_ne_536 h) <|
              TAlphaVar.there (nb090_alphaDummy_524_ne_533 A) (nb090_alphaDummy_527_ne_534 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy517 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy519 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_525_ne_537 A) (nb090_alphaDummy_528_ne_538 h) <|
          TAlphaVar.there (nb090_alphaDummy_525_ne_533 A) (nb090_alphaDummy_528_ne_534 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_517_ne_521 A) (nb090_alphaDummy_519_ne_522 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_517_ne_521 A) (nb090_alphaDummy_519_ne_522 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_517_ne_521 A) (nb090_alphaDummy_519_ne_522 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
