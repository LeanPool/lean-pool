/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block026

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part087`. -/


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

theorem nb078_alphaDummy_530_ne_563 : nb078AlphaDummy530 ≠ nb078AlphaDummy563 := by
  unfold nb078AlphaDummy563
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0576 0)

theorem nb078_alphaDummy_532_ne_564 (g : Var) :
    (nb078AlphaDummy532 g) ≠ (nb078AlphaDummy564 g) := by
  unfold nb078AlphaDummy564
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0577 g) 0)

theorem nb078_alphaDummy_530_ne_561 : nb078AlphaDummy530 ≠ nb078AlphaDummy561 := by
  unfold nb078AlphaDummy561
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0574 0)

theorem nb078_alphaDummy_532_ne_562 (g : Var) :
    (nb078AlphaDummy532 g) ≠ (nb078AlphaDummy562 g) := by
  unfold nb078AlphaDummy562
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0575 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0059`. -/
@[expose]
noncomputable def nb078SplitAlpha0059 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy561), (nb078AlphaDummy562 g)),
        ((nb078AlphaDummy530), (nb078AlphaDummy532 g)),
        ((nb078AlphaDummy529), (nb078AlphaDummy531 g)),
        ((nb078AlphaDummy559), (nb078AlphaDummy560 g)),
        ((nb078AlphaDummy533), (nb078AlphaDummy534 g)),
        ((nb078AlphaDummy526), (nb078AlphaDummy528 g)),
        ((nb078AlphaDummy525), (nb078AlphaDummy527 g)),
        ((nb078AlphaDummy523), (nb078AlphaDummy524 x g)),
        ((nb078AlphaDummy521), (nb078AlphaDummy522 x g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb078AlphaDummy561))
            (synCcompl (synCphi (Class.cv (nb078AlphaDummy530)))))
          (Wff.classMem (Class.cv (nb078AlphaDummy561)) (synCcompl (synCsn (synC0c))))))
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb078AlphaDummy562 g))
            (synCcompl (synCphi (Class.cv (nb078AlphaDummy532 g)))))
          (Wff.classMem (Class.cv (nb078AlphaDummy562 g))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_530_ne_537 (nb078_alphaDummy_532_ne_539 g) <|
          TAlphaVar.there nb078_alphaDummy_530_ne_538 (nb078_alphaDummy_532_ne_540 g) <|
          TAlphaVar.there nb078_alphaDummy_530_ne_563 (nb078_alphaDummy_532_ne_564 g) <|
          TAlphaVar.there nb078_alphaDummy_530_ne_561 (nb078_alphaDummy_532_ne_562 g) <|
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
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_544_ne_551
                            (nb078_alphaDummy_547_ne_552 g) <| TAlphaVar.there
                            nb078_alphaDummy_544_ne_549 (nb078_alphaDummy_547_ne_550 g) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy537))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy539 g))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_545_ne_551 (nb078_alphaDummy_548_ne_552 g) <|
                      TAlphaVar.there nb078_alphaDummy_545_ne_549 (nb078_alphaDummy_548_ne_550 g) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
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
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part088`. -/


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

theorem nb078_alphaDummy_525_ne_530 : nb078AlphaDummy525 ≠ nb078AlphaDummy530 := by
  unfold nb078AlphaDummy530
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0568 1)

theorem nb078_alphaDummy_527_ne_532 (g : Var) :
    (nb078AlphaDummy527 g) ≠ (nb078AlphaDummy532 g) := by
  unfold nb078AlphaDummy532
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0570 g) 1)

theorem nb078_alphaDummy_525_ne_529 : nb078AlphaDummy525 ≠ nb078AlphaDummy529 := by
  unfold nb078AlphaDummy529
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0568 0)

theorem nb078_alphaDummy_527_ne_531 (g : Var) :
    (nb078AlphaDummy527 g) ≠ (nb078AlphaDummy531 g) := by
  unfold nb078AlphaDummy531
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0570 g) 0)

theorem nb078_alphaDummy_525_ne_559 : nb078AlphaDummy525 ≠ nb078AlphaDummy559 := by
  unfold nb078AlphaDummy559
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0572 0)

theorem nb078_alphaDummy_527_ne_560 (g : Var) :
    (nb078AlphaDummy527 g) ≠ (nb078AlphaDummy560 g) := by
  unfold nb078AlphaDummy560
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0573 g) 0)

theorem nb078_alphaDummy_525_ne_533 : nb078AlphaDummy525 ≠ nb078AlphaDummy533 := by
  unfold nb078AlphaDummy533
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0569 0)

theorem nb078_alphaDummy_527_ne_534 (g : Var) :
    (nb078AlphaDummy527 g) ≠ (nb078AlphaDummy534 g) := by
  unfold nb078AlphaDummy534
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0571 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0060`. -/
@[expose]
noncomputable def nb078SplitAlpha0060 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy530), (nb078AlphaDummy532 g)),
        ((nb078AlphaDummy529), (nb078AlphaDummy531 g)),
        ((nb078AlphaDummy559), (nb078AlphaDummy560 g)),
        ((nb078AlphaDummy533), (nb078AlphaDummy534 g)),
        ((nb078AlphaDummy526), (nb078AlphaDummy528 g)),
        ((nb078AlphaDummy525), (nb078AlphaDummy527 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy530))
          (Class.cv (nb078AlphaDummy525))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy529))
            (synCun (synCphi (Class.cv (nb078AlphaDummy530))) (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy532 g))
          (Class.cv (nb078AlphaDummy527 g))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy531 g))
            (synCun (synCphi (Class.cv (nb078AlphaDummy532 g))) (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_525_ne_530 (nb078_alphaDummy_527_ne_532 g) <|
      TAlphaVar.there nb078_alphaDummy_525_ne_529 (nb078_alphaDummy_527_ne_531 g) <|
      TAlphaVar.there nb078_alphaDummy_525_ne_559 (nb078_alphaDummy_527_ne_560 g) <|
      TAlphaVar.there nb078_alphaDummy_525_ne_533 (nb078_alphaDummy_527_ne_534 g) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy001))).fv ∪ ((synCvv)).fv) (by decide))
        (freshVar_injective (((Class.cv g)).fv ∪ ((synCvv)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy526))).fv ∪ ((Class.cv
            (nb078AlphaDummy525))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy528 g))).fv ∪ ((Class.cv (nb078AlphaDummy527
            g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_530_ne_537 (nb078_alphaDummy_532_ne_539 g) <|
          TAlphaVar.there nb078_alphaDummy_530_ne_538 (nb078_alphaDummy_532_ne_540 g) <|
          TAlphaVar.there nb078_alphaDummy_530_ne_563 (nb078_alphaDummy_532_ne_564 g) <|
          TAlphaVar.there nb078_alphaDummy_530_ne_561 (nb078_alphaDummy_532_ne_562 g) <|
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
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_544_ne_551
                            (nb078_alphaDummy_547_ne_552 g) <| TAlphaVar.there
                            nb078_alphaDummy_544_ne_549 (nb078_alphaDummy_547_ne_550 g) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy537))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy539 g))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_545_ne_551 (nb078_alphaDummy_548_ne_552 g) <|
                      TAlphaVar.there nb078_alphaDummy_545_ne_549 (nb078_alphaDummy_548_ne_550 g) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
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
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0061`. -/
@[expose]
noncomputable def nb078SplitAlpha0061 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy533), (nb078AlphaDummy534 g)),
        ((nb078AlphaDummy526), (nb078AlphaDummy528 g)),
        ((nb078AlphaDummy525), (nb078AlphaDummy527 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy533)) (synCcompl
            (Class.cab (nb078AlphaDummy529)
              (synWrex (nb078AlphaDummy530) (Class.cv (nb078AlphaDummy526))
                (Wff.classEq (Class.cv (nb078AlphaDummy529))
                  (synCphi (Class.cv (nb078AlphaDummy530)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy533)) (synCcompl
              (Class.cab (nb078AlphaDummy529)
                (synWrex (nb078AlphaDummy530) (Class.cv (nb078AlphaDummy525))
                  (Wff.classEq (Class.cv (nb078AlphaDummy529))
                    (synCun (synCphi (Class.cv (nb078AlphaDummy530)))
                      (synCsn (synC0c))))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy534 g)) (synCcompl
            (Class.cab (nb078AlphaDummy531 g)
              (synWrex (nb078AlphaDummy532 g) (Class.cv (nb078AlphaDummy528 g))
                (Wff.classEq (Class.cv (nb078AlphaDummy531 g))
                  (synCphi (Class.cv (nb078AlphaDummy532 g)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy534 g)) (synCcompl
              (Class.cab (nb078AlphaDummy531 g)
                (synWrex (nb078AlphaDummy532 g) (Class.cv (nb078AlphaDummy527 g))
                  (Wff.classEq (Class.cv (nb078AlphaDummy531 g))
                    (synCun (synCphi (Class.cv (nb078AlphaDummy532 g)))
                      (synCsn (synC0c)))))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_526_ne_530 (nb078_alphaDummy_528_ne_532 g) <|
          TAlphaVar.there nb078_alphaDummy_526_ne_529 (nb078_alphaDummy_528_ne_531 g) <|
          TAlphaVar.there nb078_alphaDummy_526_ne_535 (nb078_alphaDummy_528_ne_536 g) <|
          TAlphaVar.there nb078_alphaDummy_526_ne_533 (nb078_alphaDummy_528_ne_534 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy526))).fv ∪ ((Class.cv
                (nb078AlphaDummy525))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy528 g))).fv ∪ ((Class.cv
                (nb078AlphaDummy527 g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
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
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_544_ne_551
                            (nb078_alphaDummy_547_ne_552 g) <| TAlphaVar.there
                            nb078_alphaDummy_544_ne_549 (nb078_alphaDummy_547_ne_550 g) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy537))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy539 g))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_545_ne_551 (nb078_alphaDummy_548_ne_552 g) <|
                      TAlphaVar.there nb078_alphaDummy_545_ne_549 (nb078_alphaDummy_548_ne_550 g) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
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
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.neg (nb078SplitAlpha0060 x y g)))


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
