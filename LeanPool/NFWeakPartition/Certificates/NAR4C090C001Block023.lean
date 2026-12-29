/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C090C001Block022

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C090C001Part066`. -/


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

theorem nb090_alphaDummy_504_ne_546 (A : Class) :
    (nb090AlphaDummy504 A) ≠ (nb090AlphaDummy546 A) := by
  unfold nb090AlphaDummy546
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0554 A) 1)

theorem nb090_alphaDummy_506_ne_548 (h : Var) :
    (nb090AlphaDummy506 h) ≠ (nb090AlphaDummy548 h) := by
  unfold nb090AlphaDummy548
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0556 h) 1)

theorem nb090_alphaDummy_504_ne_545 (A : Class) :
    (nb090AlphaDummy504 A) ≠ (nb090AlphaDummy545 A) := by
  unfold nb090AlphaDummy545
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0554 A) 0)

theorem nb090_alphaDummy_506_ne_547 (h : Var) :
    (nb090AlphaDummy506 h) ≠ (nb090AlphaDummy547 h) := by
  unfold nb090AlphaDummy547
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0556 h) 0)

theorem nb090_alphaDummy_504_ne_551 (A : Class) :
    (nb090AlphaDummy504 A) ≠ (nb090AlphaDummy551 A) := by
  unfold nb090AlphaDummy551
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0558 A) 0)

theorem nb090_alphaDummy_506_ne_552 (h : Var) :
    (nb090AlphaDummy506 h) ≠ (nb090AlphaDummy552 h) := by
  unfold nb090AlphaDummy552
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0559 h) 0)

theorem nb090_alphaDummy_504_ne_549 (A : Class) :
    (nb090AlphaDummy504 A) ≠ (nb090AlphaDummy549 A) := by
  unfold nb090AlphaDummy549
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0555 A) 0)

theorem nb090_alphaDummy_506_ne_550 (h : Var) :
    (nb090AlphaDummy506 h) ≠ (nb090AlphaDummy550 h) := by
  unfold nb090AlphaDummy550
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0557 h) 0)

theorem nb090_alphaDummy_546_ne_553 (A : Class) :
    (nb090AlphaDummy546 A) ≠ (nb090AlphaDummy553 A) := by
  unfold nb090AlphaDummy553
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0560 A) 0)

theorem nb090_alphaDummy_548_ne_555 (h : Var) :
    (nb090AlphaDummy548 h) ≠ (nb090AlphaDummy555 h) := by
  unfold nb090AlphaDummy555
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0561 h) 0)

theorem nb090_alphaDummy_546_ne_554 (A : Class) :
    (nb090AlphaDummy546 A) ≠ (nb090AlphaDummy554 A) := by
  unfold nb090AlphaDummy554
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0560 A) 1)

theorem nb090_alphaDummy_548_ne_556 (h : Var) :
    (nb090AlphaDummy548 h) ≠ (nb090AlphaDummy556 h) := by
  unfold nb090AlphaDummy556
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0561 h) 1)

theorem nb090_alphaDummy_553_ne_560 (A : Class) :
    (nb090AlphaDummy553 A) ≠ (nb090AlphaDummy560 A) := by
  unfold nb090AlphaDummy560
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0564 A) 1)

theorem nb090_alphaDummy_555_ne_563 (h : Var) :
    (nb090AlphaDummy555 h) ≠ (nb090AlphaDummy563 h) := by
  unfold nb090AlphaDummy563
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0565 h) 1)

theorem nb090_alphaDummy_553_ne_559 (A : Class) :
    (nb090AlphaDummy553 A) ≠ (nb090AlphaDummy559 A) := by
  unfold nb090AlphaDummy559
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0564 A) 0)

theorem nb090_alphaDummy_555_ne_562 (h : Var) :
    (nb090AlphaDummy555 h) ≠ (nb090AlphaDummy562 h) := by
  unfold nb090AlphaDummy562
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0565 h) 0)

theorem nb090_alphaDummy_553_ne_557 (A : Class) :
    (nb090AlphaDummy553 A) ≠ (nb090AlphaDummy557 A) := by
  unfold nb090AlphaDummy557
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0562 A) 0)

theorem nb090_alphaDummy_555_ne_558 (h : Var) :
    (nb090AlphaDummy555 h) ≠ (nb090AlphaDummy558 h) := by
  unfold nb090AlphaDummy558
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0563 h) 0)

theorem nb090_alphaDummy_560_ne_567 (A : Class) :
    (nb090AlphaDummy560 A) ≠ (nb090AlphaDummy567 A) := by
  unfold nb090AlphaDummy567
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0568 A) 0)

theorem nb090_alphaDummy_563_ne_568 (h : Var) :
    (nb090AlphaDummy563 h) ≠ (nb090AlphaDummy568 h) := by
  unfold nb090AlphaDummy568
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0569 h) 0)

theorem nb090_alphaDummy_560_ne_565 (A : Class) :
    (nb090AlphaDummy560 A) ≠ (nb090AlphaDummy565 A) := by
  unfold nb090AlphaDummy565
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0566 A) 0)

theorem nb090_alphaDummy_563_ne_566 (h : Var) :
    (nb090AlphaDummy563 h) ≠ (nb090AlphaDummy566 h) := by
  unfold nb090AlphaDummy566
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0567 h) 0)

theorem nb090_alphaDummy_561_ne_567 (A : Class) :
    (nb090AlphaDummy561 A) ≠ (nb090AlphaDummy567 A) := by
  unfold nb090AlphaDummy567
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0572 A) 0)

theorem nb090_alphaDummy_564_ne_568 (h : Var) :
    (nb090AlphaDummy564 h) ≠ (nb090AlphaDummy568 h) := by
  unfold nb090AlphaDummy568
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0573 h) 0)

theorem nb090_alphaDummy_561_ne_565 (A : Class) :
    (nb090AlphaDummy561 A) ≠ (nb090AlphaDummy565 A) := by
  unfold nb090AlphaDummy565
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0570 A) 0)

theorem nb090_alphaDummy_564_ne_566 (h : Var) :
    (nb090AlphaDummy564 h) ≠ (nb090AlphaDummy566 h) := by
  unfold nb090AlphaDummy566
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0571 h) 0)

theorem nb090_alphaDummy_560_ne_571 (A : Class) :
    (nb090AlphaDummy560 A) ≠ (nb090AlphaDummy571 A) := by
  unfold nb090AlphaDummy571
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0576 A) 0)

theorem nb090_alphaDummy_563_ne_572 (h : Var) :
    (nb090AlphaDummy563 h) ≠ (nb090AlphaDummy572 h) := by
  unfold nb090AlphaDummy572
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0577 h) 0)

theorem nb090_alphaDummy_560_ne_569 (A : Class) :
    (nb090AlphaDummy560 A) ≠ (nb090AlphaDummy569 A) := by
  unfold nb090AlphaDummy569
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0574 A) 0)

theorem nb090_alphaDummy_563_ne_570 (h : Var) :
    (nb090AlphaDummy563 h) ≠ (nb090AlphaDummy570 h) := by
  unfold nb090AlphaDummy570
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0575 h) 0)

theorem nb090_alphaDummy_561_ne_573 (A : Class) :
    (nb090AlphaDummy561 A) ≠ (nb090AlphaDummy573 A) := by
  unfold nb090AlphaDummy573
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0580 A) 0)

theorem nb090_alphaDummy_564_ne_574 (h : Var) :
    (nb090AlphaDummy564 h) ≠ (nb090AlphaDummy574 h) := by
  unfold nb090AlphaDummy574
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0581 h) 0)

theorem nb090_alphaDummy_561_ne_569 (A : Class) :
    (nb090AlphaDummy561 A) ≠ (nb090AlphaDummy569 A) := by
  unfold nb090AlphaDummy569
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0578 A) 0)

theorem nb090_alphaDummy_564_ne_570 (h : Var) :
    (nb090AlphaDummy564 h) ≠ (nb090AlphaDummy570 h) := by
  unfold nb090AlphaDummy570
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0579 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0044`. -/
@[expose]
noncomputable def nb090SplitAlpha0044 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy551 A), (nb090AlphaDummy552 h)),
        ((nb090AlphaDummy549 A), (nb090AlphaDummy550 h)),
        ((nb090AlphaDummy504 A), (nb090AlphaDummy506 h)),
        ((nb090AlphaDummy503 A), (nb090AlphaDummy505 h)),
        ((nb090AlphaDummy507 A), (nb090AlphaDummy508 h)),
        ((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy421 A), (nb090AlphaDummy422 h)),
        ((nb090AlphaDummy419 A), (nb090AlphaDummy420 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy551 A))
          (Class.cab (nb090AlphaDummy545 A)
            (synWrex (nb090AlphaDummy546 A) (Class.cv (nb090AlphaDummy504 A))
              (Wff.classEq (Class.cv (nb090AlphaDummy545 A))
                (synCphi (Class.cv (nb090AlphaDummy546 A))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy551 A))
            (Class.cab (nb090AlphaDummy545 A)
              (synWrex (nb090AlphaDummy546 A) (Class.cv (nb090AlphaDummy504 A))
                (Wff.classEq (Class.cv (nb090AlphaDummy545 A))
                  (synCphi (Class.cv (nb090AlphaDummy546 A)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy552 h))
          (Class.cab (nb090AlphaDummy547 h)
            (synWrex (nb090AlphaDummy548 h) (Class.cv (nb090AlphaDummy506 h))
              (Wff.classEq (Class.cv (nb090AlphaDummy547 h))
                (synCphi (Class.cv (nb090AlphaDummy548 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy552 h))
            (Class.cab (nb090AlphaDummy547 h)
              (synWrex (nb090AlphaDummy548 h) (Class.cv (nb090AlphaDummy506 h))
                (Wff.classEq (Class.cv (nb090AlphaDummy547 h))
                  (synCphi (Class.cv (nb090AlphaDummy548 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_504_ne_546 A) (nb090_alphaDummy_506_ne_548 h) <|
      TAlphaVar.there (nb090_alphaDummy_504_ne_545 A) (nb090_alphaDummy_506_ne_547 h) <|
      TAlphaVar.there (nb090_alphaDummy_504_ne_551 A) (nb090_alphaDummy_506_ne_552 h) <|
      TAlphaVar.there (nb090_alphaDummy_504_ne_549 A) (nb090_alphaDummy_506_ne_550 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy504 A))).fv ∪ ((Class.cv (nb090AlphaDummy503
            A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy506 h))).fv ∪ ((Class.cv (nb090AlphaDummy505
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_546_ne_553 A) (nb090_alphaDummy_548_ne_555 h) <|
      TAlphaVar.there (nb090_alphaDummy_546_ne_554 A) (nb090_alphaDummy_548_ne_556 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy546 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy548 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_553_ne_560 A) (nb090_alphaDummy_555_ne_563 h) <|
              TAlphaVar.there (nb090_alphaDummy_553_ne_559 A) (nb090_alphaDummy_555_ne_562 h) <|
              TAlphaVar.there (nb090_alphaDummy_553_ne_557 A) (nb090_alphaDummy_555_ne_558 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_560_ne_567 A)
                        (nb090_alphaDummy_563_ne_568 h) <| TAlphaVar.there
                        (nb090_alphaDummy_560_ne_565 A) (nb090_alphaDummy_563_ne_566 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy553 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy555 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_561_ne_567 A) (nb090_alphaDummy_564_ne_568 h) <|
                  TAlphaVar.there (nb090_alphaDummy_561_ne_565 A) (nb090_alphaDummy_564_ne_566 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy553 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy555 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy553 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy555 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_560_ne_571 A) (nb090_alphaDummy_563_ne_572 h) <|
              TAlphaVar.there (nb090_alphaDummy_560_ne_569 A) (nb090_alphaDummy_563_ne_570 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy553 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy555 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_561_ne_573 A) (nb090_alphaDummy_564_ne_574 h) <|
          TAlphaVar.there (nb090_alphaDummy_561_ne_569 A) (nb090_alphaDummy_564_ne_570 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_553_ne_557 A) (nb090_alphaDummy_555_ne_558 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_553_ne_557 A) (nb090_alphaDummy_555_ne_558 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_553_ne_557 A) (nb090_alphaDummy_555_ne_558 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part067`. -/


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

theorem nb090_alphaDummy_546_ne_579 (A : Class) :
    (nb090AlphaDummy546 A) ≠ (nb090AlphaDummy579 A) := by
  unfold nb090AlphaDummy579
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0590 A) 0)

theorem nb090_alphaDummy_548_ne_580 (h : Var) :
    (nb090AlphaDummy548 h) ≠ (nb090AlphaDummy580 h) := by
  unfold nb090AlphaDummy580
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0591 h) 0)

theorem nb090_alphaDummy_546_ne_577 (A : Class) :
    (nb090AlphaDummy546 A) ≠ (nb090AlphaDummy577 A) := by
  unfold nb090AlphaDummy577
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0588 A) 0)

theorem nb090_alphaDummy_548_ne_578 (h : Var) :
    (nb090AlphaDummy548 h) ≠ (nb090AlphaDummy578 h) := by
  unfold nb090AlphaDummy578
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0589 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0045`. -/
@[expose]
noncomputable def nb090SplitAlpha0045 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy579 A), (nb090AlphaDummy580 h)),
        ((nb090AlphaDummy577 A), (nb090AlphaDummy578 h)),
        ((nb090AlphaDummy546 A), (nb090AlphaDummy548 h)),
        ((nb090AlphaDummy545 A), (nb090AlphaDummy547 h)),
        ((nb090AlphaDummy575 A), (nb090AlphaDummy576 h)),
        ((nb090AlphaDummy549 A), (nb090AlphaDummy550 h)),
        ((nb090AlphaDummy504 A), (nb090AlphaDummy506 h)),
        ((nb090AlphaDummy503 A), (nb090AlphaDummy505 h)),
        ((nb090AlphaDummy507 A), (nb090AlphaDummy508 h)),
        ((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy421 A), (nb090AlphaDummy422 h)),
        ((nb090AlphaDummy419 A), (nb090AlphaDummy420 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy579 A))
          (synCphi (Class.cv (nb090AlphaDummy546 A)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy579 A))
            (synCphi (Class.cv (nb090AlphaDummy546 A))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy580 h))
          (synCphi (Class.cv (nb090AlphaDummy548 h)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy580 h))
            (synCphi (Class.cv (nb090AlphaDummy548 h)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_546_ne_553 A) (nb090_alphaDummy_548_ne_555 h) <|
      TAlphaVar.there (nb090_alphaDummy_546_ne_554 A) (nb090_alphaDummy_548_ne_556 h) <|
      TAlphaVar.there (nb090_alphaDummy_546_ne_579 A) (nb090_alphaDummy_548_ne_580 h) <|
      TAlphaVar.there (nb090_alphaDummy_546_ne_577 A) (nb090_alphaDummy_548_ne_578 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy546 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy548 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_553_ne_560 A) (nb090_alphaDummy_555_ne_563 h) <|
              TAlphaVar.there (nb090_alphaDummy_553_ne_559 A) (nb090_alphaDummy_555_ne_562 h) <|
              TAlphaVar.there (nb090_alphaDummy_553_ne_557 A) (nb090_alphaDummy_555_ne_558 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_560_ne_567 A)
                        (nb090_alphaDummy_563_ne_568 h) <| TAlphaVar.there
                        (nb090_alphaDummy_560_ne_565 A) (nb090_alphaDummy_563_ne_566 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy553 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy555 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_561_ne_567 A) (nb090_alphaDummy_564_ne_568 h) <|
                  TAlphaVar.there (nb090_alphaDummy_561_ne_565 A) (nb090_alphaDummy_564_ne_566 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy553 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy555 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy553 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy555 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_560_ne_571 A) (nb090_alphaDummy_563_ne_572 h) <|
              TAlphaVar.there (nb090_alphaDummy_560_ne_569 A) (nb090_alphaDummy_563_ne_570 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy553 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy555 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_561_ne_573 A) (nb090_alphaDummy_564_ne_574 h) <|
          TAlphaVar.there (nb090_alphaDummy_561_ne_569 A) (nb090_alphaDummy_564_ne_570 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_553_ne_557 A) (nb090_alphaDummy_555_ne_558 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_553_ne_557 A) (nb090_alphaDummy_555_ne_558 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_553_ne_557 A) (nb090_alphaDummy_555_ne_558 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part068`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0046`. -/
@[expose]
noncomputable def nb090SplitAlpha0046 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy141 A), (nb090AlphaDummy142 h)),
        ((nb090AlphaDummy139 A), (nb090AlphaDummy140 h)),
        ((nb090AlphaDummy130 A), (nb090AlphaDummy132 h)),
        ((nb090AlphaDummy129 A), (nb090AlphaDummy131 h)),
        ((nb090AlphaDummy133 A), (nb090AlphaDummy134 h)),
        ((nb090AlphaDummy504 A), (nb090AlphaDummy506 h)),
        ((nb090AlphaDummy503 A), (nb090AlphaDummy505 h)),
        ((nb090AlphaDummy507 A), (nb090AlphaDummy508 h)),
        ((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy421 A), (nb090AlphaDummy422 h)),
        ((nb090AlphaDummy419 A), (nb090AlphaDummy420 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy141 A))
          (Class.cab (nb090AlphaDummy135 A)
            (synWrex (nb090AlphaDummy136 A) (Class.cv (nb090AlphaDummy129 A))
              (Wff.classEq (Class.cv (nb090AlphaDummy135 A))
                (synCphi (Class.cv (nb090AlphaDummy136 A))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy141 A))
            (Class.cab (nb090AlphaDummy135 A)
              (synWrex (nb090AlphaDummy136 A) (Class.cv (nb090AlphaDummy129 A))
                (Wff.classEq (Class.cv (nb090AlphaDummy135 A))
                  (synCphi (Class.cv (nb090AlphaDummy136 A)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy142 h))
          (Class.cab (nb090AlphaDummy137 h)
            (synWrex (nb090AlphaDummy138 h) (Class.cv (nb090AlphaDummy131 h))
              (Wff.classEq (Class.cv (nb090AlphaDummy137 h))
                (synCphi (Class.cv (nb090AlphaDummy138 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy142 h))
            (Class.cab (nb090AlphaDummy137 h)
              (synWrex (nb090AlphaDummy138 h) (Class.cv (nb090AlphaDummy131 h))
                (Wff.classEq (Class.cv (nb090AlphaDummy137 h))
                  (synCphi (Class.cv (nb090AlphaDummy138 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_129_ne_136 A) (nb090_alphaDummy_131_ne_138 h) <|
      TAlphaVar.there (nb090_alphaDummy_129_ne_135 A) (nb090_alphaDummy_131_ne_137 h) <|
      TAlphaVar.there (nb090_alphaDummy_129_ne_141 A) (nb090_alphaDummy_131_ne_142 h) <|
      TAlphaVar.there (nb090_alphaDummy_129_ne_139 A) (nb090_alphaDummy_131_ne_140 h) <|
      TAlphaVar.there (freshVar_injective (((Class.cv (nb090AlphaDummy000 A))).fv) (by decide))
        (freshVar_injective (((Class.cv h)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy129 A))).fv ∪ ((Class.cv (nb090AlphaDummy130
            A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy131 h))).fv ∪ ((Class.cv (nb090AlphaDummy132
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_136_ne_143 A) (nb090_alphaDummy_138_ne_145 h) <|
      TAlphaVar.there (nb090_alphaDummy_136_ne_144 A) (nb090_alphaDummy_138_ne_146 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy136 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy138 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_143_ne_150 A) (nb090_alphaDummy_145_ne_153 h) <|
              TAlphaVar.there (nb090_alphaDummy_143_ne_149 A) (nb090_alphaDummy_145_ne_152 h) <|
              TAlphaVar.there (nb090_alphaDummy_143_ne_147 A) (nb090_alphaDummy_145_ne_148 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_150_ne_157 A)
                        (nb090_alphaDummy_153_ne_158 h) <| TAlphaVar.there
                        (nb090_alphaDummy_150_ne_155 A) (nb090_alphaDummy_153_ne_156 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy143 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy145 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_151_ne_157 A) (nb090_alphaDummy_154_ne_158 h) <|
                  TAlphaVar.there (nb090_alphaDummy_151_ne_155 A) (nb090_alphaDummy_154_ne_156 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy143 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy145 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy143 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy145 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_150_ne_161 A) (nb090_alphaDummy_153_ne_162 h) <|
              TAlphaVar.there (nb090_alphaDummy_150_ne_159 A) (nb090_alphaDummy_153_ne_160 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy143 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy145 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_151_ne_163 A) (nb090_alphaDummy_154_ne_164 h) <|
          TAlphaVar.there (nb090_alphaDummy_151_ne_159 A) (nb090_alphaDummy_154_ne_160 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_143_ne_147 A) (nb090_alphaDummy_145_ne_148 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_143_ne_147 A) (nb090_alphaDummy_145_ne_148 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_143_ne_147 A) (nb090_alphaDummy_145_ne_148 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
