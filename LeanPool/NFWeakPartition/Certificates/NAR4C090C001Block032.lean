/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C090C001Block031

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C090C001Part092`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0070`. -/
@[expose]
noncomputable def nb090SplitAlpha0070 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.classMem (synCop (Class.cv (nb090AlphaDummy423 A))
          (Class.cv (nb090AlphaDummy425 A)))
        (synCcnv (synCcnv (Class.cv (nb090AlphaDummy000 A)))))
      (Wff.classMem (synCop (Class.cv (nb090AlphaDummy426 h))
          (Class.cv (nb090AlphaDummy428 h))) (synCcnv (synCcnv (Class.cv h)))) :=
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0060 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_425_ne_468 A) (nb090_alphaDummy_428_ne_470 h) <|
          TAlphaVar.there (nb090_alphaDummy_425_ne_467 A) (nb090_alphaDummy_428_ne_469 h) <|
          TAlphaVar.there (nb090_alphaDummy_425_ne_497 A) (nb090_alphaDummy_428_ne_498 h) <|
          TAlphaVar.there (nb090_alphaDummy_425_ne_471 A) (nb090_alphaDummy_428_ne_472 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy423 A))).fv ∪ ((Class.cv
                (nb090AlphaDummy425 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy426 h))).fv ∪ ((Class.cv
                (nb090AlphaDummy428 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0061 v u A h)))) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb090_alphaDummy_504_ne_507 A))
            (Ne.symm (nb090_alphaDummy_506_ne_508 h)) <| TAlphaVar.there
            (Ne.symm (nb090_alphaDummy_503_ne_507 A)) (Ne.symm (nb090_alphaDummy_505_ne_508 h)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0062 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_504_ne_510 A) (nb090_alphaDummy_506_ne_512 h) <|
          TAlphaVar.there (nb090_alphaDummy_504_ne_509 A) (nb090_alphaDummy_506_ne_511 h) <|
          TAlphaVar.there (nb090_alphaDummy_504_ne_539 A) (nb090_alphaDummy_506_ne_540 h) <|
          TAlphaVar.there (nb090_alphaDummy_504_ne_513 A) (nb090_alphaDummy_506_ne_514 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy503 A))).fv ∪ ((Class.cv
                (nb090AlphaDummy504 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy505 h))).fv ∪ ((Class.cv
                (nb090AlphaDummy506 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0063 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0064 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_503_ne_546 A) (nb090_alphaDummy_505_ne_548 h) <|
          TAlphaVar.there (nb090_alphaDummy_503_ne_545 A) (nb090_alphaDummy_505_ne_547 h) <|
          TAlphaVar.there (nb090_alphaDummy_503_ne_575 A) (nb090_alphaDummy_505_ne_576 h) <|
          TAlphaVar.there (nb090_alphaDummy_503_ne_549 A) (nb090_alphaDummy_505_ne_550 h) <|
          TAlphaVar.there
            (freshVar_injective (((synCcnv (Class.cv (nb090AlphaDummy000 A)))).fv) (by decide))
            (freshVar_injective (((synCcnv (Class.cv h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy504 A))).fv ∪ ((Class.cv
                (nb090AlphaDummy503 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy506 h))).fv ∪ ((Class.cv
                (nb090AlphaDummy505 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0065 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cab <|
  TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb090_alphaDummy_130_ne_133 A))
            (Ne.symm (nb090_alphaDummy_132_ne_134 h)) <| TAlphaVar.there
            (Ne.symm (nb090_alphaDummy_129_ne_133 A)) (Ne.symm (nb090_alphaDummy_131_ne_134 h)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0066 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_130_ne_136 A) (nb090_alphaDummy_132_ne_138 h) <|
          TAlphaVar.there (nb090_alphaDummy_130_ne_135 A) (nb090_alphaDummy_132_ne_137 h) <|
          TAlphaVar.there (nb090_alphaDummy_130_ne_165 A) (nb090_alphaDummy_132_ne_166 h) <|
          TAlphaVar.there (nb090_alphaDummy_130_ne_139 A) (nb090_alphaDummy_132_ne_140 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy129 A))).fv ∪ ((Class.cv
                (nb090AlphaDummy130 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy131 h))).fv ∪ ((Class.cv
                (nb090AlphaDummy132 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0067 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0068 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_129_ne_172 A) (nb090_alphaDummy_131_ne_174 h) <|
          TAlphaVar.there (nb090_alphaDummy_129_ne_171 A) (nb090_alphaDummy_131_ne_173 h) <|
          TAlphaVar.there (nb090_alphaDummy_129_ne_201 A) (nb090_alphaDummy_131_ne_202 h) <|
          TAlphaVar.there (nb090_alphaDummy_129_ne_175 A) (nb090_alphaDummy_131_ne_176 h) <|
          TAlphaVar.there (freshVar_injective (((Class.cv (nb090AlphaDummy000 A))).fv) (by decide))
            (freshVar_injective (((Class.cv h)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy130 A))).fv ∪ ((Class.cv
                (nb090AlphaDummy129 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy132 h))).fv ∪ ((Class.cv
                (nb090AlphaDummy131 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0069 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_130 A) (nb090_alphaDummy_h_ne_132 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_129 A) (nb090_alphaDummy_h_ne_131 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_133 A) (nb090_alphaDummy_h_ne_134 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_504 A) (nb090_alphaDummy_h_ne_506 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_503 A) (nb090_alphaDummy_h_ne_505 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_507 A) (nb090_alphaDummy_h_ne_508 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_425 A) (nb090_alphaDummy_h_ne_428 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_424 A) (nb090_alphaDummy_h_ne_427 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_423 A) (nb090_alphaDummy_h_ne_426 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_429 A) (nb090_alphaDummy_h_ne_430 h) <|
  TAlphaVar.here _ _ _


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part093`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0071`. -/
@[expose]
noncomputable def nb090SplitAlpha0071 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy587 A), (nb090AlphaDummy588 h)),
        ((nb090AlphaDummy585 A), (nb090AlphaDummy586 h)),
        ((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy587 A))
          (Class.cab (nb090AlphaDummy581 A)
            (synWrex (nb090AlphaDummy582 A) (Class.cv (nb090AlphaDummy425 A))
              (Wff.classEq (Class.cv (nb090AlphaDummy581 A))
                (synCphi (Class.cv (nb090AlphaDummy582 A))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy587 A))
            (Class.cab (nb090AlphaDummy581 A)
              (synWrex (nb090AlphaDummy582 A) (Class.cv (nb090AlphaDummy425 A))
                (Wff.classEq (Class.cv (nb090AlphaDummy581 A))
                  (synCphi (Class.cv (nb090AlphaDummy582 A)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy588 h))
          (Class.cab (nb090AlphaDummy583 h)
            (synWrex (nb090AlphaDummy584 h) (Class.cv (nb090AlphaDummy428 h))
              (Wff.classEq (Class.cv (nb090AlphaDummy583 h))
                (synCphi (Class.cv (nb090AlphaDummy584 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy588 h))
            (Class.cab (nb090AlphaDummy583 h)
              (synWrex (nb090AlphaDummy584 h) (Class.cv (nb090AlphaDummy428 h))
                (Wff.classEq (Class.cv (nb090AlphaDummy583 h))
                  (synCphi (Class.cv (nb090AlphaDummy584 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_425_ne_582 A) (nb090_alphaDummy_428_ne_584 h) <|
      TAlphaVar.there (nb090_alphaDummy_425_ne_581 A) (nb090_alphaDummy_428_ne_583 h) <|
      TAlphaVar.there (nb090_alphaDummy_425_ne_587 A) (nb090_alphaDummy_428_ne_588 h) <|
      TAlphaVar.there (nb090_alphaDummy_425_ne_585 A) (nb090_alphaDummy_428_ne_586 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy425 A))).fv ∪ ((Class.cv (nb090AlphaDummy424
            A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy428 h))).fv ∪ ((Class.cv (nb090AlphaDummy427
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_582_ne_589 A) (nb090_alphaDummy_584_ne_591 h) <|
      TAlphaVar.there (nb090_alphaDummy_582_ne_590 A) (nb090_alphaDummy_584_ne_592 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy582 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy584 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_589_ne_596 A) (nb090_alphaDummy_591_ne_599 h) <|
              TAlphaVar.there (nb090_alphaDummy_589_ne_595 A) (nb090_alphaDummy_591_ne_598 h) <|
              TAlphaVar.there (nb090_alphaDummy_589_ne_593 A) (nb090_alphaDummy_591_ne_594 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_596_ne_603 A)
                        (nb090_alphaDummy_599_ne_604 h) <| TAlphaVar.there
                        (nb090_alphaDummy_596_ne_601 A) (nb090_alphaDummy_599_ne_602 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy589 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy591 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_597_ne_603 A) (nb090_alphaDummy_600_ne_604 h) <|
                  TAlphaVar.there (nb090_alphaDummy_597_ne_601 A) (nb090_alphaDummy_600_ne_602 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy589 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy591 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy589 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy591 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_596_ne_607 A) (nb090_alphaDummy_599_ne_608 h) <|
              TAlphaVar.there (nb090_alphaDummy_596_ne_605 A) (nb090_alphaDummy_599_ne_606 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy589 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy591 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_597_ne_609 A) (nb090_alphaDummy_600_ne_610 h) <|
          TAlphaVar.there (nb090_alphaDummy_597_ne_605 A) (nb090_alphaDummy_600_ne_606 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_589_ne_593 A) (nb090_alphaDummy_591_ne_594 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_589_ne_593 A) (nb090_alphaDummy_591_ne_594 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_589_ne_593 A) (nb090_alphaDummy_591_ne_594 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part094`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0072`. -/
@[expose]
noncomputable def nb090SplitAlpha0072 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy613 A), (nb090AlphaDummy614 h)),
        ((nb090AlphaDummy582 A), (nb090AlphaDummy584 h)),
        ((nb090AlphaDummy581 A), (nb090AlphaDummy583 h)),
        ((nb090AlphaDummy611 A), (nb090AlphaDummy612 h)),
        ((nb090AlphaDummy585 A), (nb090AlphaDummy586 h)),
        ((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy613 A))
          (synCcompl (synCphi (Class.cv (nb090AlphaDummy582 A))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy613 A)) (synCcompl (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy614 h))
          (synCcompl (synCphi (Class.cv (nb090AlphaDummy584 h))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy614 h))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_582_ne_589 A) (nb090_alphaDummy_584_ne_591 h) <|
          TAlphaVar.there (nb090_alphaDummy_582_ne_590 A) (nb090_alphaDummy_584_ne_592 h) <|
          TAlphaVar.there (nb090_alphaDummy_582_ne_615 A) (nb090_alphaDummy_584_ne_616 h) <|
          TAlphaVar.there (nb090_alphaDummy_582_ne_613 A) (nb090_alphaDummy_584_ne_614 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy582 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy584 h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_589_ne_596 A) (nb090_alphaDummy_591_ne_599 h) <|
                  TAlphaVar.there (nb090_alphaDummy_589_ne_595 A) (nb090_alphaDummy_591_ne_598 h) <|
                  TAlphaVar.there (nb090_alphaDummy_589_ne_593 A) (nb090_alphaDummy_591_ne_594 h) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_596_ne_603 A)
                            (nb090_alphaDummy_599_ne_604 h) <| TAlphaVar.there
                            (nb090_alphaDummy_596_ne_601 A) (nb090_alphaDummy_599_ne_602 h) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb090AlphaDummy589 A))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb090AlphaDummy591 h))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_597_ne_603 A)
                        (nb090_alphaDummy_600_ne_604 h) <| TAlphaVar.there
                        (nb090_alphaDummy_597_ne_601 A) (nb090_alphaDummy_600_ne_602 h) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy589 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb090AlphaDummy591 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy589 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb090AlphaDummy591 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_596_ne_607 A) (nb090_alphaDummy_599_ne_608 h) <|
                  TAlphaVar.there (nb090_alphaDummy_596_ne_605 A) (nb090_alphaDummy_599_ne_606 h) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy589 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb090AlphaDummy591 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_597_ne_609 A) (nb090_alphaDummy_600_ne_610 h) <|
              TAlphaVar.there (nb090_alphaDummy_597_ne_605 A) (nb090_alphaDummy_600_ne_606 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_589_ne_593 A) (nb090_alphaDummy_591_ne_594 h) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_589_ne_593 A) (nb090_alphaDummy_591_ne_594 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_589_ne_593 A) (nb090_alphaDummy_591_ne_594 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
