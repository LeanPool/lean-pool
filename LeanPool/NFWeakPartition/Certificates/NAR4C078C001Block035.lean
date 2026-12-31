/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block034

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part107`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0082`. -/
@[expose]
noncomputable def nb078SplitAlpha0082 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy583), (nb078AlphaDummy584 g)),
        ((nb078AlphaDummy581), (nb078AlphaDummy582 g)),
        ((nb078AlphaDummy570), (nb078AlphaDummy573 g)),
        ((nb078AlphaDummy569), (nb078AlphaDummy572 g)),
        ((nb078AlphaDummy575), (nb078AlphaDummy576 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy583))
          (Class.cab (nb078AlphaDummy577)
            (synWrex (nb078AlphaDummy578) (Class.cv (nb078AlphaDummy569))
              (Wff.classEq (Class.cv (nb078AlphaDummy577))
                (synCphi (Class.cv (nb078AlphaDummy578))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy583)) (Class.cab (nb078AlphaDummy577)
              (synWrex (nb078AlphaDummy578) (Class.cv (nb078AlphaDummy569))
                (Wff.classEq (Class.cv (nb078AlphaDummy577))
                  (synCphi (Class.cv (nb078AlphaDummy578)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy584 g))
          (Class.cab (nb078AlphaDummy579 g)
            (synWrex (nb078AlphaDummy580 g) (Class.cv (nb078AlphaDummy572 g))
              (Wff.classEq (Class.cv (nb078AlphaDummy579 g))
                (synCphi (Class.cv (nb078AlphaDummy580 g))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy584 g))
            (Class.cab (nb078AlphaDummy579 g)
              (synWrex (nb078AlphaDummy580 g) (Class.cv (nb078AlphaDummy572 g))
                (Wff.classEq (Class.cv (nb078AlphaDummy579 g))
                  (synCphi (Class.cv (nb078AlphaDummy580 g))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_569_ne_578 (nb078_alphaDummy_572_ne_580 g) <|
      TAlphaVar.there nb078_alphaDummy_569_ne_577 (nb078_alphaDummy_572_ne_579 g) <|
      TAlphaVar.there nb078_alphaDummy_569_ne_583 (nb078_alphaDummy_572_ne_584 g) <|
      TAlphaVar.there nb078_alphaDummy_569_ne_581 (nb078_alphaDummy_572_ne_582 g) <| TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb078AlphaDummy001)))).fv ∪ ((synCcnv (synCcnv
            (Class.cv (nb078AlphaDummy001))))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv g))).fv ∪ ((synCcnv (synCcnv (Class.cv g)))).fv)
            (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy569))).fv ∪ ((Class.cv
            (nb078AlphaDummy570))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy572 g))).fv ∪ ((Class.cv (nb078AlphaDummy573
            g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_578_ne_585 (nb078_alphaDummy_580_ne_587 g) <|
      TAlphaVar.there nb078_alphaDummy_578_ne_586 (nb078_alphaDummy_580_ne_588 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy578))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy580 g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_585_ne_592 (nb078_alphaDummy_587_ne_595 g) <|
              TAlphaVar.there nb078_alphaDummy_585_ne_591 (nb078_alphaDummy_587_ne_594 g) <|
              TAlphaVar.there nb078_alphaDummy_585_ne_589 (nb078_alphaDummy_587_ne_590 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_592_ne_599 (nb078_alphaDummy_595_ne_600 g) <|
                      TAlphaVar.there nb078_alphaDummy_592_ne_597 (nb078_alphaDummy_595_ne_598 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy585))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy587 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_593_ne_599 (nb078_alphaDummy_596_ne_600 g) <|
                  TAlphaVar.there nb078_alphaDummy_593_ne_597 (nb078_alphaDummy_596_ne_598 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy585))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy587 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy585))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy587 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_592_ne_603 (nb078_alphaDummy_595_ne_604 g) <|
              TAlphaVar.there nb078_alphaDummy_592_ne_601 (nb078_alphaDummy_595_ne_602 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy585))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy587 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_593_ne_605 (nb078_alphaDummy_596_ne_606 g) <|
          TAlphaVar.there nb078_alphaDummy_593_ne_601 (nb078_alphaDummy_596_ne_602 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_585_ne_589 (nb078_alphaDummy_587_ne_590 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_585_ne_589 (nb078_alphaDummy_587_ne_590 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_585_ne_589 (nb078_alphaDummy_587_ne_590 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part108`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0083`. -/
@[expose]
noncomputable def nb078SplitAlpha0083 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy578), (nb078AlphaDummy580 g)),
        ((nb078AlphaDummy577), (nb078AlphaDummy579 g)),
        ((nb078AlphaDummy607), (nb078AlphaDummy608 g)),
        ((nb078AlphaDummy581), (nb078AlphaDummy582 g)),
        ((nb078AlphaDummy570), (nb078AlphaDummy573 g)),
        ((nb078AlphaDummy569), (nb078AlphaDummy572 g)),
        ((nb078AlphaDummy575), (nb078AlphaDummy576 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy578))
          (Class.cv (nb078AlphaDummy570))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy577))
            (synCun (synCphi (Class.cv (nb078AlphaDummy578))) (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy580 g))
          (Class.cv (nb078AlphaDummy573 g))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy579 g))
            (synCun (synCphi (Class.cv (nb078AlphaDummy580 g))) (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_570_ne_578 (nb078_alphaDummy_573_ne_580 g) <|
      TAlphaVar.there nb078_alphaDummy_570_ne_577 (nb078_alphaDummy_573_ne_579 g) <|
      TAlphaVar.there nb078_alphaDummy_570_ne_607 (nb078_alphaDummy_573_ne_608 g) <|
      TAlphaVar.there nb078_alphaDummy_570_ne_581 (nb078_alphaDummy_573_ne_582 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy569))).fv ∪ ((Class.cv
            (nb078AlphaDummy570))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy572 g))).fv ∪ ((Class.cv (nb078AlphaDummy573
            g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_578_ne_585 (nb078_alphaDummy_580_ne_587 g) <|
          TAlphaVar.there nb078_alphaDummy_578_ne_586 (nb078_alphaDummy_580_ne_588 g) <|
          TAlphaVar.there nb078_alphaDummy_578_ne_611 (nb078_alphaDummy_580_ne_612 g) <|
          TAlphaVar.there nb078_alphaDummy_578_ne_609 (nb078_alphaDummy_580_ne_610 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy578))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy580 g))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_585_ne_592 (nb078_alphaDummy_587_ne_595 g) <|
                  TAlphaVar.there nb078_alphaDummy_585_ne_591 (nb078_alphaDummy_587_ne_594 g) <|
                  TAlphaVar.there nb078_alphaDummy_585_ne_589 (nb078_alphaDummy_587_ne_590 g) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_592_ne_599
                            (nb078_alphaDummy_595_ne_600 g) <| TAlphaVar.there
                            nb078_alphaDummy_592_ne_597 (nb078_alphaDummy_595_ne_598 g) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy585))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy587 g))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_593_ne_599 (nb078_alphaDummy_596_ne_600 g) <|
                      TAlphaVar.there nb078_alphaDummy_593_ne_597 (nb078_alphaDummy_596_ne_598 g) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy585))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy587 g))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy585))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy587 g))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_592_ne_603 (nb078_alphaDummy_595_ne_604 g) <|
                  TAlphaVar.there nb078_alphaDummy_592_ne_601 (nb078_alphaDummy_595_ne_602 g) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy585))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy587 g))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_593_ne_605 (nb078_alphaDummy_596_ne_606 g) <|
              TAlphaVar.there nb078_alphaDummy_593_ne_601 (nb078_alphaDummy_596_ne_602 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_585_ne_589 (nb078_alphaDummy_587_ne_590 g) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_585_ne_589 (nb078_alphaDummy_587_ne_590 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_585_ne_589 (nb078_alphaDummy_587_ne_590 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part109`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0084`. -/
@[expose]
noncomputable def nb078SplitAlpha0084 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy619), (nb078AlphaDummy620 g)),
        ((nb078AlphaDummy617), (nb078AlphaDummy618 g)),
        ((nb078AlphaDummy571), (nb078AlphaDummy574 g)),
        ((nb078AlphaDummy570), (nb078AlphaDummy573 g)),
        ((nb078AlphaDummy569), (nb078AlphaDummy572 g)),
        ((nb078AlphaDummy575), (nb078AlphaDummy576 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy619))
          (Class.cab (nb078AlphaDummy613)
            (synWrex (nb078AlphaDummy614) (Class.cv (nb078AlphaDummy569))
              (Wff.classEq (Class.cv (nb078AlphaDummy613))
                (synCphi (Class.cv (nb078AlphaDummy614))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy619)) (Class.cab (nb078AlphaDummy613)
              (synWrex (nb078AlphaDummy614) (Class.cv (nb078AlphaDummy569))
                (Wff.classEq (Class.cv (nb078AlphaDummy613))
                  (synCphi (Class.cv (nb078AlphaDummy614)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy620 g))
          (Class.cab (nb078AlphaDummy615 g)
            (synWrex (nb078AlphaDummy616 g) (Class.cv (nb078AlphaDummy572 g))
              (Wff.classEq (Class.cv (nb078AlphaDummy615 g))
                (synCphi (Class.cv (nb078AlphaDummy616 g))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy620 g))
            (Class.cab (nb078AlphaDummy615 g)
              (synWrex (nb078AlphaDummy616 g) (Class.cv (nb078AlphaDummy572 g))
                (Wff.classEq (Class.cv (nb078AlphaDummy615 g))
                  (synCphi (Class.cv (nb078AlphaDummy616 g))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_569_ne_614 (nb078_alphaDummy_572_ne_616 g) <|
      TAlphaVar.there nb078_alphaDummy_569_ne_613 (nb078_alphaDummy_572_ne_615 g) <|
      TAlphaVar.there nb078_alphaDummy_569_ne_619 (nb078_alphaDummy_572_ne_620 g) <|
      TAlphaVar.there nb078_alphaDummy_569_ne_617 (nb078_alphaDummy_572_ne_618 g) <| TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb078AlphaDummy001)))).fv ∪ ((synCcnv (synCcnv
            (Class.cv (nb078AlphaDummy001))))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv g))).fv ∪ ((synCcnv (synCcnv (Class.cv g)))).fv)
            (by decide)) <| TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb078AlphaDummy001)))).fv ∪ ((synCcnv (synCcnv
            (Class.cv (nb078AlphaDummy001))))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv g))).fv ∪ ((synCcnv (synCcnv (Class.cv g)))).fv)
            (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy569))).fv ∪ ((Class.cv
            (nb078AlphaDummy571))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy572 g))).fv ∪ ((Class.cv (nb078AlphaDummy574
            g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_614_ne_621 (nb078_alphaDummy_616_ne_623 g) <|
      TAlphaVar.there nb078_alphaDummy_614_ne_622 (nb078_alphaDummy_616_ne_624 g) <|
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
