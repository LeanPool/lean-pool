/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block028

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part092`. -/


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

theorem nb078_alphaDummy_614_ne_647 : nb078AlphaDummy614 ≠ nb078AlphaDummy647 := by
  unfold nb078AlphaDummy647
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0666 0)

theorem nb078_alphaDummy_616_ne_648 (g : Var) :
    (nb078AlphaDummy616 g) ≠ (nb078AlphaDummy648 g) := by
  unfold nb078AlphaDummy648
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0667 g) 0)

theorem nb078_alphaDummy_614_ne_645 : nb078AlphaDummy614 ≠ nb078AlphaDummy645 := by
  unfold nb078AlphaDummy645
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0664 0)

theorem nb078_alphaDummy_616_ne_646 (g : Var) :
    (nb078AlphaDummy616 g) ≠ (nb078AlphaDummy646 g) := by
  unfold nb078AlphaDummy646
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0665 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0065`. -/
@[expose]
noncomputable def nb078SplitAlpha0065 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy645), (nb078AlphaDummy646 g)),
        ((nb078AlphaDummy614), (nb078AlphaDummy616 g)),
        ((nb078AlphaDummy613), (nb078AlphaDummy615 g)),
        ((nb078AlphaDummy643), (nb078AlphaDummy644 g)),
        ((nb078AlphaDummy617), (nb078AlphaDummy618 g)),
        ((nb078AlphaDummy571), (nb078AlphaDummy574 g)),
        ((nb078AlphaDummy570), (nb078AlphaDummy573 g)),
        ((nb078AlphaDummy569), (nb078AlphaDummy572 g)),
        ((nb078AlphaDummy575), (nb078AlphaDummy576 g)),
        ((nb078AlphaDummy567), (nb078AlphaDummy568 g)),
        ((nb078AlphaDummy565), (nb078AlphaDummy566 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.classMem (Class.cv (nb078AlphaDummy645))
        (synCcompl (synCphi (Class.cv (nb078AlphaDummy614)))))
      (Wff.classMem (Class.cv (nb078AlphaDummy646 g))
        (synCcompl (synCphi (Class.cv (nb078AlphaDummy616 g))))) :=
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_614_ne_621 (nb078_alphaDummy_616_ne_623 g) <|
      TAlphaVar.there nb078_alphaDummy_614_ne_622 (nb078_alphaDummy_616_ne_624 g) <|
      TAlphaVar.there nb078_alphaDummy_614_ne_647 (nb078_alphaDummy_616_ne_648 g) <|
      TAlphaVar.there nb078_alphaDummy_614_ne_645 (nb078_alphaDummy_616_ne_646 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy614))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy616 g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_621_ne_628 (nb078_alphaDummy_623_ne_631 g) <|
              TAlphaVar.there nb078_alphaDummy_621_ne_627 (nb078_alphaDummy_623_ne_630 g) <|
              TAlphaVar.there nb078_alphaDummy_621_ne_625 (nb078_alphaDummy_623_ne_626 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_628_ne_635 (nb078_alphaDummy_631_ne_636 g) <|
                      TAlphaVar.there nb078_alphaDummy_628_ne_633 (nb078_alphaDummy_631_ne_634 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy621))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy623 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_629_ne_635 (nb078_alphaDummy_632_ne_636 g) <|
                  TAlphaVar.there nb078_alphaDummy_629_ne_633 (nb078_alphaDummy_632_ne_634 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy621))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy623 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy621))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy623 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_628_ne_639 (nb078_alphaDummy_631_ne_640 g) <|
              TAlphaVar.there nb078_alphaDummy_628_ne_637 (nb078_alphaDummy_631_ne_638 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy621))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy623 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_629_ne_641 (nb078_alphaDummy_632_ne_642 g) <|
          TAlphaVar.there nb078_alphaDummy_629_ne_637 (nb078_alphaDummy_632_ne_638 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_621_ne_625 (nb078_alphaDummy_623_ne_626 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_621_ne_625 (nb078_alphaDummy_623_ne_626 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_621_ne_625 (nb078_alphaDummy_623_ne_626 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part093`. -/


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

theorem nb078_alphaDummy_649_ne_656 : nb078AlphaDummy649 ≠ nb078AlphaDummy656 := by
  unfold nb078AlphaDummy656
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0672 1)

theorem nb078_alphaDummy_651_ne_658 (g : Var) :
    (nb078AlphaDummy651 g) ≠ (nb078AlphaDummy658 g) := by
  unfold nb078AlphaDummy658
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0674 g) 1)

theorem nb078_alphaDummy_649_ne_655 : nb078AlphaDummy649 ≠ nb078AlphaDummy655 := by
  unfold nb078AlphaDummy655
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0672 0)

theorem nb078_alphaDummy_651_ne_657 (g : Var) :
    (nb078AlphaDummy651 g) ≠ (nb078AlphaDummy657 g) := by
  unfold nb078AlphaDummy657
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0674 g) 0)

theorem nb078_alphaDummy_649_ne_661 : nb078AlphaDummy649 ≠ nb078AlphaDummy661 := by
  unfold nb078AlphaDummy661
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0676 0)

theorem nb078_alphaDummy_651_ne_662 (g : Var) :
    (nb078AlphaDummy651 g) ≠ (nb078AlphaDummy662 g) := by
  unfold nb078AlphaDummy662
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0677 g) 0)

theorem nb078_alphaDummy_649_ne_659 : nb078AlphaDummy649 ≠ nb078AlphaDummy659 := by
  unfold nb078AlphaDummy659
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0673 0)

theorem nb078_alphaDummy_651_ne_660 (g : Var) :
    (nb078AlphaDummy651 g) ≠ (nb078AlphaDummy660 g) := by
  unfold nb078AlphaDummy660
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0675 g) 0)

theorem nb078_alphaDummy_656_ne_663 : nb078AlphaDummy656 ≠ nb078AlphaDummy663 := by
  unfold nb078AlphaDummy663
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0678 0)

theorem nb078_alphaDummy_658_ne_665 (g : Var) :
    (nb078AlphaDummy658 g) ≠ (nb078AlphaDummy665 g) := by
  unfold nb078AlphaDummy665
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0679 g) 0)

theorem nb078_alphaDummy_656_ne_664 : nb078AlphaDummy656 ≠ nb078AlphaDummy664 := by
  unfold nb078AlphaDummy664
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0678 1)

theorem nb078_alphaDummy_658_ne_666 (g : Var) :
    (nb078AlphaDummy658 g) ≠ (nb078AlphaDummy666 g) := by
  unfold nb078AlphaDummy666
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0679 g) 1)

theorem nb078_alphaDummy_663_ne_670 : nb078AlphaDummy663 ≠ nb078AlphaDummy670 := by
  unfold nb078AlphaDummy670
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0682 1)

theorem nb078_alphaDummy_665_ne_673 (g : Var) :
    (nb078AlphaDummy665 g) ≠ (nb078AlphaDummy673 g) := by
  unfold nb078AlphaDummy673
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0683 g) 1)

theorem nb078_alphaDummy_663_ne_669 : nb078AlphaDummy663 ≠ nb078AlphaDummy669 := by
  unfold nb078AlphaDummy669
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0682 0)

theorem nb078_alphaDummy_665_ne_672 (g : Var) :
    (nb078AlphaDummy665 g) ≠ (nb078AlphaDummy672 g) := by
  unfold nb078AlphaDummy672
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0683 g) 0)

theorem nb078_alphaDummy_663_ne_667 : nb078AlphaDummy663 ≠ nb078AlphaDummy667 := by
  unfold nb078AlphaDummy667
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0680 0)

theorem nb078_alphaDummy_665_ne_668 (g : Var) :
    (nb078AlphaDummy665 g) ≠ (nb078AlphaDummy668 g) := by
  unfold nb078AlphaDummy668
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0681 g) 0)

theorem nb078_alphaDummy_670_ne_677 : nb078AlphaDummy670 ≠ nb078AlphaDummy677 := by
  unfold nb078AlphaDummy677
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0686 0)

theorem nb078_alphaDummy_673_ne_678 (g : Var) :
    (nb078AlphaDummy673 g) ≠ (nb078AlphaDummy678 g) := by
  unfold nb078AlphaDummy678
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0687 g) 0)

theorem nb078_alphaDummy_670_ne_675 : nb078AlphaDummy670 ≠ nb078AlphaDummy675 := by
  unfold nb078AlphaDummy675
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0684 0)

theorem nb078_alphaDummy_673_ne_676 (g : Var) :
    (nb078AlphaDummy673 g) ≠ (nb078AlphaDummy676 g) := by
  unfold nb078AlphaDummy676
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0685 g) 0)

theorem nb078_alphaDummy_671_ne_677 : nb078AlphaDummy671 ≠ nb078AlphaDummy677 := by
  unfold nb078AlphaDummy677
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0690 0)

theorem nb078_alphaDummy_674_ne_678 (g : Var) :
    (nb078AlphaDummy674 g) ≠ (nb078AlphaDummy678 g) := by
  unfold nb078AlphaDummy678
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0691 g) 0)

theorem nb078_alphaDummy_671_ne_675 : nb078AlphaDummy671 ≠ nb078AlphaDummy675 := by
  unfold nb078AlphaDummy675
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0688 0)

theorem nb078_alphaDummy_674_ne_676 (g : Var) :
    (nb078AlphaDummy674 g) ≠ (nb078AlphaDummy676 g) := by
  unfold nb078AlphaDummy676
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0689 g) 0)

theorem nb078_alphaDummy_670_ne_681 : nb078AlphaDummy670 ≠ nb078AlphaDummy681 := by
  unfold nb078AlphaDummy681
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0694 0)

theorem nb078_alphaDummy_673_ne_682 (g : Var) :
    (nb078AlphaDummy673 g) ≠ (nb078AlphaDummy682 g) := by
  unfold nb078AlphaDummy682
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0695 g) 0)

theorem nb078_alphaDummy_670_ne_679 : nb078AlphaDummy670 ≠ nb078AlphaDummy679 := by
  unfold nb078AlphaDummy679
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0692 0)

theorem nb078_alphaDummy_673_ne_680 (g : Var) :
    (nb078AlphaDummy673 g) ≠ (nb078AlphaDummy680 g) := by
  unfold nb078AlphaDummy680
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0693 g) 0)

theorem nb078_alphaDummy_671_ne_683 : nb078AlphaDummy671 ≠ nb078AlphaDummy683 := by
  unfold nb078AlphaDummy683
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0698 0)

theorem nb078_alphaDummy_674_ne_684 (g : Var) :
    (nb078AlphaDummy674 g) ≠ (nb078AlphaDummy684 g) := by
  unfold nb078AlphaDummy684
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0699 g) 0)

theorem nb078_alphaDummy_671_ne_679 : nb078AlphaDummy671 ≠ nb078AlphaDummy679 := by
  unfold nb078AlphaDummy679
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0696 0)

theorem nb078_alphaDummy_674_ne_680 (g : Var) :
    (nb078AlphaDummy674 g) ≠ (nb078AlphaDummy680 g) := by
  unfold nb078AlphaDummy680
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0697 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0066`. -/
@[expose]
noncomputable def nb078SplitAlpha0066 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy661), (nb078AlphaDummy662 g)),
        ((nb078AlphaDummy659), (nb078AlphaDummy660 g)),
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
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy661))
          (Class.cab (nb078AlphaDummy655)
            (synWrex (nb078AlphaDummy656) (Class.cv (nb078AlphaDummy649))
              (Wff.classEq (Class.cv (nb078AlphaDummy655))
                (synCphi (Class.cv (nb078AlphaDummy656))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy661)) (Class.cab (nb078AlphaDummy655)
              (synWrex (nb078AlphaDummy656) (Class.cv (nb078AlphaDummy649))
                (Wff.classEq (Class.cv (nb078AlphaDummy655))
                  (synCphi (Class.cv (nb078AlphaDummy656)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy662 g))
          (Class.cab (nb078AlphaDummy657 g)
            (synWrex (nb078AlphaDummy658 g) (Class.cv (nb078AlphaDummy651 g))
              (Wff.classEq (Class.cv (nb078AlphaDummy657 g))
                (synCphi (Class.cv (nb078AlphaDummy658 g))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy662 g))
            (Class.cab (nb078AlphaDummy657 g)
              (synWrex (nb078AlphaDummy658 g) (Class.cv (nb078AlphaDummy651 g))
                (Wff.classEq (Class.cv (nb078AlphaDummy657 g))
                  (synCphi (Class.cv (nb078AlphaDummy658 g))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_649_ne_656 (nb078_alphaDummy_651_ne_658 g) <|
      TAlphaVar.there nb078_alphaDummy_649_ne_655 (nb078_alphaDummy_651_ne_657 g) <|
      TAlphaVar.there nb078_alphaDummy_649_ne_661 (nb078_alphaDummy_651_ne_662 g) <|
      TAlphaVar.there nb078_alphaDummy_649_ne_659 (nb078_alphaDummy_651_ne_660 g) <| TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb078AlphaDummy001)))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy649))).fv ∪ ((Class.cv
            (nb078AlphaDummy650))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy651 g))).fv ∪ ((Class.cv (nb078AlphaDummy652
            g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_656_ne_663 (nb078_alphaDummy_658_ne_665 g) <|
      TAlphaVar.there nb078_alphaDummy_656_ne_664 (nb078_alphaDummy_658_ne_666 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy656))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy658 g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_663_ne_670 (nb078_alphaDummy_665_ne_673 g) <|
              TAlphaVar.there nb078_alphaDummy_663_ne_669 (nb078_alphaDummy_665_ne_672 g) <|
              TAlphaVar.there nb078_alphaDummy_663_ne_667 (nb078_alphaDummy_665_ne_668 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_670_ne_677 (nb078_alphaDummy_673_ne_678 g) <|
                      TAlphaVar.there nb078_alphaDummy_670_ne_675 (nb078_alphaDummy_673_ne_676 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy663))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy665 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_671_ne_677 (nb078_alphaDummy_674_ne_678 g) <|
                  TAlphaVar.there nb078_alphaDummy_671_ne_675 (nb078_alphaDummy_674_ne_676 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy663))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy665 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy663))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy665 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_670_ne_681 (nb078_alphaDummy_673_ne_682 g) <|
              TAlphaVar.there nb078_alphaDummy_670_ne_679 (nb078_alphaDummy_673_ne_680 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy663))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy665 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_671_ne_683 (nb078_alphaDummy_674_ne_684 g) <|
          TAlphaVar.there nb078_alphaDummy_671_ne_679 (nb078_alphaDummy_674_ne_680 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_663_ne_667 (nb078_alphaDummy_665_ne_668 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_663_ne_667 (nb078_alphaDummy_665_ne_668 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_663_ne_667 (nb078_alphaDummy_665_ne_668 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part094`. -/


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

theorem nb078_alphaDummy_656_ne_689 : nb078AlphaDummy656 ≠ nb078AlphaDummy689 := by
  unfold nb078AlphaDummy689
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0708 0)

theorem nb078_alphaDummy_658_ne_690 (g : Var) :
    (nb078AlphaDummy658 g) ≠ (nb078AlphaDummy690 g) := by
  unfold nb078AlphaDummy690
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0709 g) 0)

theorem nb078_alphaDummy_656_ne_687 : nb078AlphaDummy656 ≠ nb078AlphaDummy687 := by
  unfold nb078AlphaDummy687
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0706 0)

theorem nb078_alphaDummy_658_ne_688 (g : Var) :
    (nb078AlphaDummy658 g) ≠ (nb078AlphaDummy688 g) := by
  unfold nb078AlphaDummy688
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0707 g) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0067`. -/
@[expose]
noncomputable def nb078SplitAlpha0067 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy689), (nb078AlphaDummy690 g)),
        ((nb078AlphaDummy687), (nb078AlphaDummy688 g)),
        ((nb078AlphaDummy656), (nb078AlphaDummy658 g)),
        ((nb078AlphaDummy655), (nb078AlphaDummy657 g)),
        ((nb078AlphaDummy685), (nb078AlphaDummy686 g)),
        ((nb078AlphaDummy659), (nb078AlphaDummy660 g)),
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
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy689))
          (synCphi (Class.cv (nb078AlphaDummy656)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy689))
            (synCphi (Class.cv (nb078AlphaDummy656))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy690 g))
          (synCphi (Class.cv (nb078AlphaDummy658 g)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy690 g))
            (synCphi (Class.cv (nb078AlphaDummy658 g)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_656_ne_663 (nb078_alphaDummy_658_ne_665 g) <|
      TAlphaVar.there nb078_alphaDummy_656_ne_664 (nb078_alphaDummy_658_ne_666 g) <|
      TAlphaVar.there nb078_alphaDummy_656_ne_689 (nb078_alphaDummy_658_ne_690 g) <|
      TAlphaVar.there nb078_alphaDummy_656_ne_687 (nb078_alphaDummy_658_ne_688 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy656))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy658 g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_663_ne_670 (nb078_alphaDummy_665_ne_673 g) <|
              TAlphaVar.there nb078_alphaDummy_663_ne_669 (nb078_alphaDummy_665_ne_672 g) <|
              TAlphaVar.there nb078_alphaDummy_663_ne_667 (nb078_alphaDummy_665_ne_668 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_670_ne_677 (nb078_alphaDummy_673_ne_678 g) <|
                      TAlphaVar.there nb078_alphaDummy_670_ne_675 (nb078_alphaDummy_673_ne_676 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy663))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy665 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_671_ne_677 (nb078_alphaDummy_674_ne_678 g) <|
                  TAlphaVar.there nb078_alphaDummy_671_ne_675 (nb078_alphaDummy_674_ne_676 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy663))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy665 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy663))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy665 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_670_ne_681 (nb078_alphaDummy_673_ne_682 g) <|
              TAlphaVar.there nb078_alphaDummy_670_ne_679 (nb078_alphaDummy_673_ne_680 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy663))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy665 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_671_ne_683 (nb078_alphaDummy_674_ne_684 g) <|
          TAlphaVar.there nb078_alphaDummy_671_ne_679 (nb078_alphaDummy_674_ne_680 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_663_ne_667 (nb078_alphaDummy_665_ne_668 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_663_ne_667 (nb078_alphaDummy_665_ne_668 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_663_ne_667 (nb078_alphaDummy_665_ne_668 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
