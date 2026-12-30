/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.AlphaSupport.NAR4C078C001Part135Stage1

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part135`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_wpp_refl_0372`. -/
@[expose]
noncomputable def nb078WppRefl0372 (x : Var) (y : Var) (h : Var) :
    TReflOn
      [((nb078AlphaDummy765), (nb078AlphaDummy766 h)),
        ((nb078AlphaDummy763), (nb078AlphaDummy764 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      ((synCid)).fv :=
  TEnvFresh.reflOn (nb078_compact_envfresh_0372 x y h)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0113`. -/
@[expose]
noncomputable def nb078SplitAlpha0113 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy781), (nb078AlphaDummy782 h)),
        ((nb078AlphaDummy779), (nb078AlphaDummy780 h)),
        ((nb078AlphaDummy768), (nb078AlphaDummy771 h)),
        ((nb078AlphaDummy767), (nb078AlphaDummy770 h)),
        ((nb078AlphaDummy773), (nb078AlphaDummy774 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy781))
          (Class.cab (nb078AlphaDummy775)
            (synWrex (nb078AlphaDummy776) (Class.cv (nb078AlphaDummy767))
              (Wff.classEq (Class.cv (nb078AlphaDummy775))
                (synCphi (Class.cv (nb078AlphaDummy776))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy781)) (Class.cab (nb078AlphaDummy775)
              (synWrex (nb078AlphaDummy776) (Class.cv (nb078AlphaDummy767))
                (Wff.classEq (Class.cv (nb078AlphaDummy775))
                  (synCphi (Class.cv (nb078AlphaDummy776)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy782 h))
          (Class.cab (nb078AlphaDummy777 h)
            (synWrex (nb078AlphaDummy778 h) (Class.cv (nb078AlphaDummy770 h))
              (Wff.classEq (Class.cv (nb078AlphaDummy777 h))
                (synCphi (Class.cv (nb078AlphaDummy778 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy782 h))
            (Class.cab (nb078AlphaDummy777 h)
              (synWrex (nb078AlphaDummy778 h) (Class.cv (nb078AlphaDummy770 h))
                (Wff.classEq (Class.cv (nb078AlphaDummy777 h))
                  (synCphi (Class.cv (nb078AlphaDummy778 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_767_ne_776 (nb078_alphaDummy_770_ne_778 h) <|
      TAlphaVar.there nb078_alphaDummy_767_ne_775 (nb078_alphaDummy_770_ne_777 h) <|
      TAlphaVar.there nb078_alphaDummy_767_ne_781 (nb078_alphaDummy_770_ne_782 h) <|
      TAlphaVar.there nb078_alphaDummy_767_ne_779 (nb078_alphaDummy_770_ne_780 h) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy002))).fv ∪ ((synCcnv (Class.cv
            (nb078AlphaDummy002)))).fv) (by decide))
        (freshVar_injective (((Class.cv h)).fv ∪ ((synCcnv (Class.cv h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy767))).fv ∪ ((Class.cv
            (nb078AlphaDummy768))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy770 h))).fv ∪ ((Class.cv (nb078AlphaDummy771
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_776_ne_783 (nb078_alphaDummy_778_ne_785 h) <|
      TAlphaVar.there nb078_alphaDummy_776_ne_784 (nb078_alphaDummy_778_ne_786 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy776))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy778 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_783_ne_790 (nb078_alphaDummy_785_ne_793 h) <|
              TAlphaVar.there nb078_alphaDummy_783_ne_789 (nb078_alphaDummy_785_ne_792 h) <|
              TAlphaVar.there nb078_alphaDummy_783_ne_787 (nb078_alphaDummy_785_ne_788 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_790_ne_797 (nb078_alphaDummy_793_ne_798 h) <|
                      TAlphaVar.there nb078_alphaDummy_790_ne_795 (nb078_alphaDummy_793_ne_796 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy783))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy785 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_791_ne_797 (nb078_alphaDummy_794_ne_798 h) <|
                  TAlphaVar.there nb078_alphaDummy_791_ne_795 (nb078_alphaDummy_794_ne_796 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy783))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy785 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy783))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy785 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_790_ne_801 (nb078_alphaDummy_793_ne_802 h) <|
              TAlphaVar.there nb078_alphaDummy_790_ne_799 (nb078_alphaDummy_793_ne_800 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy783))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy785 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_791_ne_803 (nb078_alphaDummy_794_ne_804 h) <|
          TAlphaVar.there nb078_alphaDummy_791_ne_799 (nb078_alphaDummy_794_ne_800 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_783_ne_787 (nb078_alphaDummy_785_ne_788 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_783_ne_787 (nb078_alphaDummy_785_ne_788 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_783_ne_787 (nb078_alphaDummy_785_ne_788 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part136`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0114`. -/
@[expose]
noncomputable def nb078SplitAlpha0114 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy776), (nb078AlphaDummy778 h)),
        ((nb078AlphaDummy775), (nb078AlphaDummy777 h)),
        ((nb078AlphaDummy805), (nb078AlphaDummy806 h)),
        ((nb078AlphaDummy779), (nb078AlphaDummy780 h)),
        ((nb078AlphaDummy768), (nb078AlphaDummy771 h)),
        ((nb078AlphaDummy767), (nb078AlphaDummy770 h)),
        ((nb078AlphaDummy773), (nb078AlphaDummy774 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy776))
          (Class.cv (nb078AlphaDummy768))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy775))
            (synCun (synCphi (Class.cv (nb078AlphaDummy776))) (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy778 h))
          (Class.cv (nb078AlphaDummy771 h))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy777 h))
            (synCun (synCphi (Class.cv (nb078AlphaDummy778 h))) (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_768_ne_776 (nb078_alphaDummy_771_ne_778 h) <|
      TAlphaVar.there nb078_alphaDummy_768_ne_775 (nb078_alphaDummy_771_ne_777 h) <|
      TAlphaVar.there nb078_alphaDummy_768_ne_805 (nb078_alphaDummy_771_ne_806 h) <|
      TAlphaVar.there nb078_alphaDummy_768_ne_779 (nb078_alphaDummy_771_ne_780 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy767))).fv ∪ ((Class.cv
            (nb078AlphaDummy768))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy770 h))).fv ∪ ((Class.cv (nb078AlphaDummy771
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_776_ne_783 (nb078_alphaDummy_778_ne_785 h) <|
          TAlphaVar.there nb078_alphaDummy_776_ne_784 (nb078_alphaDummy_778_ne_786 h) <|
          TAlphaVar.there nb078_alphaDummy_776_ne_809 (nb078_alphaDummy_778_ne_810 h) <|
          TAlphaVar.there nb078_alphaDummy_776_ne_807 (nb078_alphaDummy_778_ne_808 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy776))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy778 h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_783_ne_790 (nb078_alphaDummy_785_ne_793 h) <|
                  TAlphaVar.there nb078_alphaDummy_783_ne_789 (nb078_alphaDummy_785_ne_792 h) <|
                  TAlphaVar.there nb078_alphaDummy_783_ne_787 (nb078_alphaDummy_785_ne_788 h) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_790_ne_797
                            (nb078_alphaDummy_793_ne_798 h) <| TAlphaVar.there
                            nb078_alphaDummy_790_ne_795 (nb078_alphaDummy_793_ne_796 h) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy783))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy785 h))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_791_ne_797 (nb078_alphaDummy_794_ne_798 h) <|
                      TAlphaVar.there nb078_alphaDummy_791_ne_795 (nb078_alphaDummy_794_ne_796 h) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy783))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy785 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy783))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy785 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_790_ne_801 (nb078_alphaDummy_793_ne_802 h) <|
                  TAlphaVar.there nb078_alphaDummy_790_ne_799 (nb078_alphaDummy_793_ne_800 h) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy783))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy785 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_791_ne_803 (nb078_alphaDummy_794_ne_804 h) <|
              TAlphaVar.there nb078_alphaDummy_791_ne_799 (nb078_alphaDummy_794_ne_800 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_783_ne_787 (nb078_alphaDummy_785_ne_788 h) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_783_ne_787 (nb078_alphaDummy_785_ne_788 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_783_ne_787 (nb078_alphaDummy_785_ne_788 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part137`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0115`. -/
@[expose]
noncomputable def nb078SplitAlpha0115 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy817), (nb078AlphaDummy818 h)),
        ((nb078AlphaDummy815), (nb078AlphaDummy816 h)),
        ((nb078AlphaDummy769), (nb078AlphaDummy772 h)),
        ((nb078AlphaDummy768), (nb078AlphaDummy771 h)),
        ((nb078AlphaDummy767), (nb078AlphaDummy770 h)),
        ((nb078AlphaDummy773), (nb078AlphaDummy774 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy817))
          (Class.cab (nb078AlphaDummy811)
            (synWrex (nb078AlphaDummy812) (Class.cv (nb078AlphaDummy767))
              (Wff.classEq (Class.cv (nb078AlphaDummy811))
                (synCphi (Class.cv (nb078AlphaDummy812))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy817)) (Class.cab (nb078AlphaDummy811)
              (synWrex (nb078AlphaDummy812) (Class.cv (nb078AlphaDummy767))
                (Wff.classEq (Class.cv (nb078AlphaDummy811))
                  (synCphi (Class.cv (nb078AlphaDummy812)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy818 h))
          (Class.cab (nb078AlphaDummy813 h)
            (synWrex (nb078AlphaDummy814 h) (Class.cv (nb078AlphaDummy770 h))
              (Wff.classEq (Class.cv (nb078AlphaDummy813 h))
                (synCphi (Class.cv (nb078AlphaDummy814 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy818 h))
            (Class.cab (nb078AlphaDummy813 h)
              (synWrex (nb078AlphaDummy814 h) (Class.cv (nb078AlphaDummy770 h))
                (Wff.classEq (Class.cv (nb078AlphaDummy813 h))
                  (synCphi (Class.cv (nb078AlphaDummy814 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_767_ne_812 (nb078_alphaDummy_770_ne_814 h) <|
      TAlphaVar.there nb078_alphaDummy_767_ne_811 (nb078_alphaDummy_770_ne_813 h) <|
      TAlphaVar.there nb078_alphaDummy_767_ne_817 (nb078_alphaDummy_770_ne_818 h) <|
      TAlphaVar.there nb078_alphaDummy_767_ne_815 (nb078_alphaDummy_770_ne_816 h) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy002))).fv ∪ ((synCcnv (Class.cv
            (nb078AlphaDummy002)))).fv) (by decide))
        (freshVar_injective (((Class.cv h)).fv ∪ ((synCcnv (Class.cv h))).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy002))).fv ∪ ((synCcnv (Class.cv
            (nb078AlphaDummy002)))).fv) (by decide))
        (freshVar_injective (((Class.cv h)).fv ∪ ((synCcnv (Class.cv h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy767))).fv ∪ ((Class.cv
            (nb078AlphaDummy769))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy770 h))).fv ∪ ((Class.cv (nb078AlphaDummy772
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_812_ne_819 (nb078_alphaDummy_814_ne_821 h) <|
      TAlphaVar.there nb078_alphaDummy_812_ne_820 (nb078_alphaDummy_814_ne_822 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy812))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy814 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_819_ne_826 (nb078_alphaDummy_821_ne_829 h) <|
              TAlphaVar.there nb078_alphaDummy_819_ne_825 (nb078_alphaDummy_821_ne_828 h) <|
              TAlphaVar.there nb078_alphaDummy_819_ne_823 (nb078_alphaDummy_821_ne_824 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_826_ne_833 (nb078_alphaDummy_829_ne_834 h) <|
                      TAlphaVar.there nb078_alphaDummy_826_ne_831 (nb078_alphaDummy_829_ne_832 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy819))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy821 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_827_ne_833 (nb078_alphaDummy_830_ne_834 h) <|
                  TAlphaVar.there nb078_alphaDummy_827_ne_831 (nb078_alphaDummy_830_ne_832 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy819))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy821 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy819))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy821 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_826_ne_837 (nb078_alphaDummy_829_ne_838 h) <|
              TAlphaVar.there nb078_alphaDummy_826_ne_835 (nb078_alphaDummy_829_ne_836 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy819))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy821 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_827_ne_839 (nb078_alphaDummy_830_ne_840 h) <|
          TAlphaVar.there nb078_alphaDummy_827_ne_835 (nb078_alphaDummy_830_ne_836 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_819_ne_823 (nb078_alphaDummy_821_ne_824 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_819_ne_823 (nb078_alphaDummy_821_ne_824 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_819_ne_823 (nb078_alphaDummy_821_ne_824 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
