/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block031

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part100`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0073`. -/
@[expose]
noncomputable def nb078SplitAlpha0073 (x : Var) (y : Var) (g : Var) :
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
        ((nb078AlphaDummy650), (nb078AlphaDummy652 g)),
        ((nb078AlphaDummy649), (nb078AlphaDummy651 g)),
        ((nb078AlphaDummy653), (nb078AlphaDummy654 g)),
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

theorem nb078_alphaDummy_650_ne_653 : nb078AlphaDummy650 ≠ nb078AlphaDummy653 := by
  unfold nb078AlphaDummy653
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0670 0)

theorem nb078_alphaDummy_652_ne_654 (g : Var) :
    (nb078AlphaDummy652 g) ≠ (nb078AlphaDummy654 g) := by
  unfold nb078AlphaDummy654
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0671 g) 0)

theorem nb078_alphaDummy_649_ne_653 : nb078AlphaDummy649 ≠ nb078AlphaDummy653 := by
  unfold nb078AlphaDummy653
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0668 0)

theorem nb078_alphaDummy_651_ne_654 (g : Var) :
    (nb078AlphaDummy651 g) ≠ (nb078AlphaDummy654 g) := by
  unfold nb078AlphaDummy654
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0669 g) 0)

theorem nb078_alphaDummy_650_ne_656 : nb078AlphaDummy650 ≠ nb078AlphaDummy656 := by
  unfold nb078AlphaDummy656
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0700 1)

theorem nb078_alphaDummy_652_ne_658 (g : Var) :
    (nb078AlphaDummy652 g) ≠ (nb078AlphaDummy658 g) := by
  unfold nb078AlphaDummy658
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0702 g) 1)

theorem nb078_alphaDummy_650_ne_655 : nb078AlphaDummy650 ≠ nb078AlphaDummy655 := by
  unfold nb078AlphaDummy655
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0700 0)

theorem nb078_alphaDummy_652_ne_657 (g : Var) :
    (nb078AlphaDummy652 g) ≠ (nb078AlphaDummy657 g) := by
  unfold nb078AlphaDummy657
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0702 g) 0)

theorem nb078_alphaDummy_650_ne_685 : nb078AlphaDummy650 ≠ nb078AlphaDummy685 := by
  unfold nb078AlphaDummy685
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0704 0)

theorem nb078_alphaDummy_652_ne_686 (g : Var) :
    (nb078AlphaDummy652 g) ≠ (nb078AlphaDummy686 g) := by
  unfold nb078AlphaDummy686
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0705 g) 0)

theorem nb078_alphaDummy_650_ne_659 : nb078AlphaDummy650 ≠ nb078AlphaDummy659 := by
  unfold nb078AlphaDummy659
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0701 0)

theorem nb078_alphaDummy_652_ne_660 (g : Var) :
    (nb078AlphaDummy652 g) ≠ (nb078AlphaDummy660 g) := by
  unfold nb078AlphaDummy660
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0703 g) 0)

theorem nb078_alphaDummy_649_ne_692 : nb078AlphaDummy649 ≠ nb078AlphaDummy692 := by
  unfold nb078AlphaDummy692
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0738 1)

theorem nb078_alphaDummy_651_ne_694 (g : Var) :
    (nb078AlphaDummy651 g) ≠ (nb078AlphaDummy694 g) := by
  unfold nb078AlphaDummy694
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0740 g) 1)

theorem nb078_alphaDummy_649_ne_691 : nb078AlphaDummy649 ≠ nb078AlphaDummy691 := by
  unfold nb078AlphaDummy691
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0738 0)

theorem nb078_alphaDummy_651_ne_693 (g : Var) :
    (nb078AlphaDummy651 g) ≠ (nb078AlphaDummy693 g) := by
  unfold nb078AlphaDummy693
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0740 g) 0)

theorem nb078_alphaDummy_649_ne_721 : nb078AlphaDummy649 ≠ nb078AlphaDummy721 := by
  unfold nb078AlphaDummy721
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0742 0)

theorem nb078_alphaDummy_651_ne_722 (g : Var) :
    (nb078AlphaDummy651 g) ≠ (nb078AlphaDummy722 g) := by
  unfold nb078AlphaDummy722
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0743 g) 0)

theorem nb078_alphaDummy_649_ne_695 : nb078AlphaDummy649 ≠ nb078AlphaDummy695 := by
  unfold nb078AlphaDummy695
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0739 0)

theorem nb078_alphaDummy_651_ne_696 (g : Var) :
    (nb078AlphaDummy651 g) ≠ (nb078AlphaDummy696 g) := by
  unfold nb078AlphaDummy696
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0741 g) 0)

theorem nb078_alphaDummy_001_ne_650 : nb078AlphaDummy001 ≠ nb078AlphaDummy650 := by
  unfold nb078AlphaDummy650
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0758 1)

theorem nb078_alphaDummy_g_ne_652 (g : Var) : g ≠ (nb078AlphaDummy652 g) := by
  unfold nb078AlphaDummy652
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0759 g) 1)

theorem nb078_alphaDummy_001_ne_649 : nb078AlphaDummy001 ≠ nb078AlphaDummy649 := by
  unfold nb078AlphaDummy649
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0758 0)

theorem nb078_alphaDummy_g_ne_651 (g : Var) : g ≠ (nb078AlphaDummy651 g) := by
  unfold nb078AlphaDummy651
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0759 g) 0)

theorem nb078_alphaDummy_001_ne_653 : nb078AlphaDummy001 ≠ nb078AlphaDummy653 := by
  unfold nb078AlphaDummy653
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0756 0)

theorem nb078_alphaDummy_g_ne_654 (g : Var) : g ≠ (nb078AlphaDummy654 g) := by
  unfold nb078AlphaDummy654
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0757 g) 0)

theorem nb078_alphaDummy_001_ne_571 : nb078AlphaDummy001 ≠ nb078AlphaDummy571 := by
  unfold nb078AlphaDummy571
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0752 2)

theorem nb078_alphaDummy_g_ne_574 (g : Var) : g ≠ (nb078AlphaDummy574 g) := by
  unfold nb078AlphaDummy574
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0754 g) 2)

theorem nb078_alphaDummy_001_ne_570 : nb078AlphaDummy001 ≠ nb078AlphaDummy570 := by
  unfold nb078AlphaDummy570
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0752 1)

theorem nb078_alphaDummy_g_ne_573 (g : Var) : g ≠ (nb078AlphaDummy573 g) := by
  unfold nb078AlphaDummy573
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0754 g) 1)

theorem nb078_alphaDummy_001_ne_569 : nb078AlphaDummy001 ≠ nb078AlphaDummy569 := by
  unfold nb078AlphaDummy569
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0752 0)

theorem nb078_alphaDummy_g_ne_572 (g : Var) : g ≠ (nb078AlphaDummy572 g) := by
  unfold nb078AlphaDummy572
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0754 g) 0)

theorem nb078_alphaDummy_001_ne_575 : nb078AlphaDummy001 ≠ nb078AlphaDummy575 := by
  unfold nb078AlphaDummy575
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0753 0)

theorem nb078_alphaDummy_g_ne_576 (g : Var) : g ≠ (nb078AlphaDummy576 g) := by
  unfold nb078AlphaDummy576
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0755 g) 0)

theorem nb078_alphaDummy_001_ne_567 : nb078AlphaDummy001 ≠ nb078AlphaDummy567 := by
  unfold nb078AlphaDummy567
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0750 0)

theorem nb078_alphaDummy_g_ne_568 (g : Var) : g ≠ (nb078AlphaDummy568 g) := by
  unfold nb078AlphaDummy568
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0751 g) 0)

theorem nb078_alphaDummy_001_ne_565 : nb078AlphaDummy001 ≠ nb078AlphaDummy565 := by
  unfold nb078AlphaDummy565
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0748 0)

theorem nb078_alphaDummy_g_ne_566 (g : Var) : g ≠ (nb078AlphaDummy566 g) := by
  unfold nb078AlphaDummy566
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0749 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0074`. -/
@[expose]
noncomputable def nb078SplitAlpha0074 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy650), (nb078AlphaDummy652 g)),
        ((nb078AlphaDummy649), (nb078AlphaDummy651 g)),
        ((nb078AlphaDummy653), (nb078AlphaDummy654 g)),
        ((nb078AlphaDummy571), (nb078AlphaDummy574 g)),
        ((nb078AlphaDummy570), (nb078AlphaDummy573 g)),
        ((nb078AlphaDummy569), (nb078AlphaDummy572 g)),
        ((nb078AlphaDummy575), (nb078AlphaDummy576 g)),
        ((nb078AlphaDummy567), (nb078AlphaDummy568 g)),
        ((nb078AlphaDummy565), (nb078AlphaDummy566 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classEq (Class.cv (nb078AlphaDummy653))
          (synCop (Class.cv (nb078AlphaDummy649)) (Class.cv (nb078AlphaDummy650))))
        (Wff.neg (synWbr (Class.cv (nb078AlphaDummy650))
            (synCcnv (Class.cv (nb078AlphaDummy001))) (Class.cv (nb078AlphaDummy649)))))
      (Wff.imp (Wff.classEq (Class.cv (nb078AlphaDummy654 g))
          (synCop (Class.cv (nb078AlphaDummy651 g)) (Class.cv (nb078AlphaDummy652 g))))
        (Wff.neg (synWbr (Class.cv (nb078AlphaDummy652 g)) (synCcnv (Class.cv g))
            (Class.cv (nb078AlphaDummy651 g))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_650_ne_653)
            (Ne.symm (nb078_alphaDummy_652_ne_654 g)) <| TAlphaVar.there
            (Ne.symm nb078_alphaDummy_649_ne_653) (Ne.symm (nb078_alphaDummy_651_ne_654 g)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0066 x y g))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_650_ne_656 (nb078_alphaDummy_652_ne_658 g) <|
          TAlphaVar.there nb078_alphaDummy_650_ne_655 (nb078_alphaDummy_652_ne_657 g) <|
          TAlphaVar.there nb078_alphaDummy_650_ne_685 (nb078_alphaDummy_652_ne_686 g) <|
          TAlphaVar.there nb078_alphaDummy_650_ne_659 (nb078_alphaDummy_652_ne_660 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy649))).fv ∪ ((Class.cv
                (nb078AlphaDummy650))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy651 g))).fv ∪ ((Class.cv
                (nb078AlphaDummy652 g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0067 x y g))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.neg <|
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0068 x y g))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_649_ne_692 (nb078_alphaDummy_651_ne_694 g) <|
          TAlphaVar.there nb078_alphaDummy_649_ne_691 (nb078_alphaDummy_651_ne_693 g) <|
          TAlphaVar.there nb078_alphaDummy_649_ne_721 (nb078_alphaDummy_651_ne_722 g) <|
          TAlphaVar.there nb078_alphaDummy_649_ne_695 (nb078_alphaDummy_651_ne_696 g) <|
          TAlphaVar.there
            (freshVar_injective (((synCcnv (Class.cv (nb078AlphaDummy001)))).fv) (by decide))
            (freshVar_injective (((synCcnv (Class.cv g))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy650))).fv ∪ ((Class.cv
                (nb078AlphaDummy649))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy652 g))).fv ∪ ((Class.cv
                (nb078AlphaDummy651 g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0069 x y g))) <|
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
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0070 x y g))) <|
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
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0071 x y g))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0072 x y g))) <|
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
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0073 x y g))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
  TAlphaVar.there nb078_alphaDummy_001_ne_368 (nb078_alphaDummy_g_ne_370 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_367 (nb078_alphaDummy_g_ne_369 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_371 (nb078_alphaDummy_g_ne_372 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_650 (nb078_alphaDummy_g_ne_652 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_649 (nb078_alphaDummy_g_ne_651 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_653 (nb078_alphaDummy_g_ne_654 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_571 (nb078_alphaDummy_g_ne_574 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_570 (nb078_alphaDummy_g_ne_573 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_569 (nb078_alphaDummy_g_ne_572 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_575 (nb078_alphaDummy_g_ne_576 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_567 (nb078_alphaDummy_g_ne_568 g) <|
  TAlphaVar.there nb078_alphaDummy_001_ne_565 (nb078_alphaDummy_g_ne_566 g) (TAlphaVar.here _ _ _)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part101`. -/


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

theorem nb078_alphaDummy_571_ne_728 : nb078AlphaDummy571 ≠ nb078AlphaDummy728 := by
  unfold nb078AlphaDummy728
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0760 1)

theorem nb078_alphaDummy_574_ne_730 (g : Var) :
    (nb078AlphaDummy574 g) ≠ (nb078AlphaDummy730 g) := by
  unfold nb078AlphaDummy730
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0762 g) 1)

theorem nb078_alphaDummy_571_ne_727 : nb078AlphaDummy571 ≠ nb078AlphaDummy727 := by
  unfold nb078AlphaDummy727
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0760 0)

theorem nb078_alphaDummy_574_ne_729 (g : Var) :
    (nb078AlphaDummy574 g) ≠ (nb078AlphaDummy729 g) := by
  unfold nb078AlphaDummy729
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0762 g) 0)

theorem nb078_alphaDummy_571_ne_733 : nb078AlphaDummy571 ≠ nb078AlphaDummy733 := by
  unfold nb078AlphaDummy733
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0764 0)

theorem nb078_alphaDummy_574_ne_734 (g : Var) :
    (nb078AlphaDummy574 g) ≠ (nb078AlphaDummy734 g) := by
  unfold nb078AlphaDummy734
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0765 g) 0)

theorem nb078_alphaDummy_571_ne_731 : nb078AlphaDummy571 ≠ nb078AlphaDummy731 := by
  unfold nb078AlphaDummy731
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0761 0)

theorem nb078_alphaDummy_574_ne_732 (g : Var) :
    (nb078AlphaDummy574 g) ≠ (nb078AlphaDummy732 g) := by
  unfold nb078AlphaDummy732
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0763 g) 0)

theorem nb078_alphaDummy_728_ne_735 : nb078AlphaDummy728 ≠ nb078AlphaDummy735 := by
  unfold nb078AlphaDummy735
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0766 0)

theorem nb078_alphaDummy_730_ne_737 (g : Var) :
    (nb078AlphaDummy730 g) ≠ (nb078AlphaDummy737 g) := by
  unfold nb078AlphaDummy737
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0767 g) 0)

theorem nb078_alphaDummy_728_ne_736 : nb078AlphaDummy728 ≠ nb078AlphaDummy736 := by
  unfold nb078AlphaDummy736
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0766 1)

theorem nb078_alphaDummy_730_ne_738 (g : Var) :
    (nb078AlphaDummy730 g) ≠ (nb078AlphaDummy738 g) := by
  unfold nb078AlphaDummy738
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0767 g) 1)

theorem nb078_alphaDummy_735_ne_742 : nb078AlphaDummy735 ≠ nb078AlphaDummy742 := by
  unfold nb078AlphaDummy742
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0770 1)

theorem nb078_alphaDummy_737_ne_745 (g : Var) :
    (nb078AlphaDummy737 g) ≠ (nb078AlphaDummy745 g) := by
  unfold nb078AlphaDummy745
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0771 g) 1)

theorem nb078_alphaDummy_735_ne_741 : nb078AlphaDummy735 ≠ nb078AlphaDummy741 := by
  unfold nb078AlphaDummy741
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0770 0)

theorem nb078_alphaDummy_737_ne_744 (g : Var) :
    (nb078AlphaDummy737 g) ≠ (nb078AlphaDummy744 g) := by
  unfold nb078AlphaDummy744
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0771 g) 0)

theorem nb078_alphaDummy_735_ne_739 : nb078AlphaDummy735 ≠ nb078AlphaDummy739 := by
  unfold nb078AlphaDummy739
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0768 0)

theorem nb078_alphaDummy_737_ne_740 (g : Var) :
    (nb078AlphaDummy737 g) ≠ (nb078AlphaDummy740 g) := by
  unfold nb078AlphaDummy740
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0769 g) 0)

theorem nb078_alphaDummy_742_ne_749 : nb078AlphaDummy742 ≠ nb078AlphaDummy749 := by
  unfold nb078AlphaDummy749
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0774 0)

theorem nb078_alphaDummy_745_ne_750 (g : Var) :
    (nb078AlphaDummy745 g) ≠ (nb078AlphaDummy750 g) := by
  unfold nb078AlphaDummy750
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0775 g) 0)

theorem nb078_alphaDummy_742_ne_747 : nb078AlphaDummy742 ≠ nb078AlphaDummy747 := by
  unfold nb078AlphaDummy747
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0772 0)

theorem nb078_alphaDummy_745_ne_748 (g : Var) :
    (nb078AlphaDummy745 g) ≠ (nb078AlphaDummy748 g) := by
  unfold nb078AlphaDummy748
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0773 g) 0)

theorem nb078_alphaDummy_743_ne_749 : nb078AlphaDummy743 ≠ nb078AlphaDummy749 := by
  unfold nb078AlphaDummy749
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0778 0)

theorem nb078_alphaDummy_746_ne_750 (g : Var) :
    (nb078AlphaDummy746 g) ≠ (nb078AlphaDummy750 g) := by
  unfold nb078AlphaDummy750
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0779 g) 0)

theorem nb078_alphaDummy_743_ne_747 : nb078AlphaDummy743 ≠ nb078AlphaDummy747 := by
  unfold nb078AlphaDummy747
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0776 0)

theorem nb078_alphaDummy_746_ne_748 (g : Var) :
    (nb078AlphaDummy746 g) ≠ (nb078AlphaDummy748 g) := by
  unfold nb078AlphaDummy748
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0777 g) 0)

theorem nb078_alphaDummy_742_ne_753 : nb078AlphaDummy742 ≠ nb078AlphaDummy753 := by
  unfold nb078AlphaDummy753
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0782 0)

theorem nb078_alphaDummy_745_ne_754 (g : Var) :
    (nb078AlphaDummy745 g) ≠ (nb078AlphaDummy754 g) := by
  unfold nb078AlphaDummy754
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0783 g) 0)

theorem nb078_alphaDummy_742_ne_751 : nb078AlphaDummy742 ≠ nb078AlphaDummy751 := by
  unfold nb078AlphaDummy751
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0780 0)

theorem nb078_alphaDummy_745_ne_752 (g : Var) :
    (nb078AlphaDummy745 g) ≠ (nb078AlphaDummy752 g) := by
  unfold nb078AlphaDummy752
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0781 g) 0)

theorem nb078_alphaDummy_743_ne_755 : nb078AlphaDummy743 ≠ nb078AlphaDummy755 := by
  unfold nb078AlphaDummy755
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0786 0)

theorem nb078_alphaDummy_746_ne_756 (g : Var) :
    (nb078AlphaDummy746 g) ≠ (nb078AlphaDummy756 g) := by
  unfold nb078AlphaDummy756
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0787 g) 0)

theorem nb078_alphaDummy_743_ne_751 : nb078AlphaDummy743 ≠ nb078AlphaDummy751 := by
  unfold nb078AlphaDummy751
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0784 0)

theorem nb078_alphaDummy_746_ne_752 (g : Var) :
    (nb078AlphaDummy746 g) ≠ (nb078AlphaDummy752 g) := by
  unfold nb078AlphaDummy752
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0785 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0075`. -/
@[expose]
noncomputable def nb078SplitAlpha0075 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy733), (nb078AlphaDummy734 g)),
        ((nb078AlphaDummy731), (nb078AlphaDummy732 g)),
        ((nb078AlphaDummy571), (nb078AlphaDummy574 g)),
        ((nb078AlphaDummy570), (nb078AlphaDummy573 g)),
        ((nb078AlphaDummy569), (nb078AlphaDummy572 g)),
        ((nb078AlphaDummy575), (nb078AlphaDummy576 g)),
        ((nb078AlphaDummy567), (nb078AlphaDummy568 g)),
        ((nb078AlphaDummy565), (nb078AlphaDummy566 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy733))
          (Class.cab (nb078AlphaDummy727)
            (synWrex (nb078AlphaDummy728) (Class.cv (nb078AlphaDummy571))
              (Wff.classEq (Class.cv (nb078AlphaDummy727))
                (synCphi (Class.cv (nb078AlphaDummy728))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy733)) (Class.cab (nb078AlphaDummy727)
              (synWrex (nb078AlphaDummy728) (Class.cv (nb078AlphaDummy571))
                (Wff.classEq (Class.cv (nb078AlphaDummy727))
                  (synCphi (Class.cv (nb078AlphaDummy728)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy734 g))
          (Class.cab (nb078AlphaDummy729 g)
            (synWrex (nb078AlphaDummy730 g) (Class.cv (nb078AlphaDummy574 g))
              (Wff.classEq (Class.cv (nb078AlphaDummy729 g))
                (synCphi (Class.cv (nb078AlphaDummy730 g))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy734 g))
            (Class.cab (nb078AlphaDummy729 g)
              (synWrex (nb078AlphaDummy730 g) (Class.cv (nb078AlphaDummy574 g))
                (Wff.classEq (Class.cv (nb078AlphaDummy729 g))
                  (synCphi (Class.cv (nb078AlphaDummy730 g))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_571_ne_728 (nb078_alphaDummy_574_ne_730 g) <|
      TAlphaVar.there nb078_alphaDummy_571_ne_727 (nb078_alphaDummy_574_ne_729 g) <|
      TAlphaVar.there nb078_alphaDummy_571_ne_733 (nb078_alphaDummy_574_ne_734 g) <|
      TAlphaVar.there nb078_alphaDummy_571_ne_731 (nb078_alphaDummy_574_ne_732 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy571))).fv ∪ ((Class.cv
            (nb078AlphaDummy570))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy574 g))).fv ∪ ((Class.cv (nb078AlphaDummy573
            g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_728_ne_735 (nb078_alphaDummy_730_ne_737 g) <|
      TAlphaVar.there nb078_alphaDummy_728_ne_736 (nb078_alphaDummy_730_ne_738 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy728))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy730 g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_735_ne_742 (nb078_alphaDummy_737_ne_745 g) <|
              TAlphaVar.there nb078_alphaDummy_735_ne_741 (nb078_alphaDummy_737_ne_744 g) <|
              TAlphaVar.there nb078_alphaDummy_735_ne_739 (nb078_alphaDummy_737_ne_740 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_742_ne_749 (nb078_alphaDummy_745_ne_750 g) <|
                      TAlphaVar.there nb078_alphaDummy_742_ne_747 (nb078_alphaDummy_745_ne_748 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy735))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy737 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_743_ne_749 (nb078_alphaDummy_746_ne_750 g) <|
                  TAlphaVar.there nb078_alphaDummy_743_ne_747 (nb078_alphaDummy_746_ne_748 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy735))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy737 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy735))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy737 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_742_ne_753 (nb078_alphaDummy_745_ne_754 g) <|
              TAlphaVar.there nb078_alphaDummy_742_ne_751 (nb078_alphaDummy_745_ne_752 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy735))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy737 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_743_ne_755 (nb078_alphaDummy_746_ne_756 g) <|
          TAlphaVar.there nb078_alphaDummy_743_ne_751 (nb078_alphaDummy_746_ne_752 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_735_ne_739 (nb078_alphaDummy_737_ne_740 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_735_ne_739 (nb078_alphaDummy_737_ne_740 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_735_ne_739 (nb078_alphaDummy_737_ne_740 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
