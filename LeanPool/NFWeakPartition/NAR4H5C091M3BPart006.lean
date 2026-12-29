/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4H5C091M3BPart006Block001


/-! NF weak partition development: NAR4H5C091M3BPart006. -/


public section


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

/-- Checked nominal proof certificate identified upstream as `nb091_split_alpha_0009`. -/
@[expose]
noncomputable def nb091SplitAlpha0009 (D : Class) (R : Class) (p : Var) :
    TAlphaWff
      [((nb091AlphaDummy125 D R), (nb091AlphaDummy126 R p)),
        ((nb091AlphaDummy123 D R), (nb091AlphaDummy124 R p)),
        ((nb091AlphaDummy106 D R), (nb091AlphaDummy108 R p)),
        ((nb091AlphaDummy105 D R), (nb091AlphaDummy107 R p)),
        ((nb091AlphaDummy103 D R), (nb091AlphaDummy104 D R p)),
        ((nb091AlphaDummy101 D R), (nb091AlphaDummy102 D R p)),
        ((nb091AlphaDummy048 D R), (nb091AlphaDummy050 D R p)),
        ((nb091AlphaDummy047 D R), (nb091AlphaDummy049 D R p)),
        ((nb091AlphaDummy177 D R), (nb091AlphaDummy178 D R p)),
        ((nb091AlphaDummy051 D R), (nb091AlphaDummy052 D R p)),
        ((nb091AlphaDummy045 D R), (nb091AlphaDummy046 D R p)),
        ((nb091AlphaDummy042 D R), (nb091AlphaDummy044 D R p)),
        ((nb091AlphaDummy041 D R), (nb091AlphaDummy043 D R p)),
        ((nb091AlphaDummy001 D R), (nb091AlphaDummy002 D R p)),
        ((nb091AlphaDummy000 D R), p),
        ((nb091AlphaDummy003 D R), (nb091AlphaDummy004 D R p))]
      (Wff.imp (Wff.classMem (Class.cv (nb091AlphaDummy125 D R))
          (Class.cab (nb091AlphaDummy119 D R)
            (synWrex (nb091AlphaDummy120 D R) (Class.cv (nb091AlphaDummy106 D R))
              (Wff.classEq (Class.cv (nb091AlphaDummy119 D R))
                (synCphi (Class.cv (nb091AlphaDummy120 D R))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb091AlphaDummy125 D R))
            (Class.cab (nb091AlphaDummy119 D R)
              (synWrex (nb091AlphaDummy120 D R) (Class.cv (nb091AlphaDummy106 D R))
                (Wff.classEq (Class.cv (nb091AlphaDummy119 D R))
                  (synCphi (Class.cv (nb091AlphaDummy120 D R)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb091AlphaDummy126 R p))
          (Class.cab (nb091AlphaDummy121 R p)
            (synWrex (nb091AlphaDummy122 R p) (Class.cv (nb091AlphaDummy108 R p))
              (Wff.classEq (Class.cv (nb091AlphaDummy121 R p))
                (synCphi (Class.cv (nb091AlphaDummy122 R p))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb091AlphaDummy126 R p))
            (Class.cab (nb091AlphaDummy121 R p)
              (synWrex (nb091AlphaDummy122 R p) (Class.cv (nb091AlphaDummy108 R p))
                (Wff.classEq (Class.cv (nb091AlphaDummy121 R p))
                  (synCphi (Class.cv (nb091AlphaDummy122 R p))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb091_alphaDummy_106_ne_120 D R) (nb091_alphaDummy_108_ne_122 R p) <|
      TAlphaVar.there (nb091_alphaDummy_106_ne_119 D R) (nb091_alphaDummy_108_ne_121 R p) <|
      TAlphaVar.there (nb091_alphaDummy_106_ne_125 D R) (nb091_alphaDummy_108_ne_126 R p) <|
      TAlphaVar.there (nb091_alphaDummy_106_ne_123 D R) (nb091_alphaDummy_108_ne_124 R p) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb091AlphaDummy106 D R))).fv ∪ ((Class.cv
            (nb091AlphaDummy105 D R))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb091AlphaDummy108 R p))).fv ∪ ((Class.cv
            (nb091AlphaDummy107 R p))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb091_alphaDummy_120_ne_127 D R) (nb091_alphaDummy_122_ne_129 R p) <|
      TAlphaVar.there (nb091_alphaDummy_120_ne_128 D R) (nb091_alphaDummy_122_ne_130 R p) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb091AlphaDummy120 D R))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb091AlphaDummy122 R p))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb091_alphaDummy_127_ne_134 D R) (nb091_alphaDummy_129_ne_137 R p) <|
              TAlphaVar.there (nb091_alphaDummy_127_ne_133 D R) (nb091_alphaDummy_129_ne_136 R p) <|
              TAlphaVar.there (nb091_alphaDummy_127_ne_131 D R) (nb091_alphaDummy_129_ne_132 R p) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb091_alphaDummy_134_ne_141 D R)
                        (nb091_alphaDummy_137_ne_142 R p) <| TAlphaVar.there
                        (nb091_alphaDummy_134_ne_139 D R) (nb091_alphaDummy_137_ne_140 R p) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb091AlphaDummy127 D R))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb091AlphaDummy129 R p))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb091_alphaDummy_135_ne_141 D R)
                    (nb091_alphaDummy_138_ne_142 R p) <| TAlphaVar.there
                    (nb091_alphaDummy_135_ne_139 D R) (nb091_alphaDummy_138_ne_140 R p) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb091AlphaDummy127 D R))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb091AlphaDummy129 R p))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb091AlphaDummy127 D R))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb091AlphaDummy129 R p))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb091_alphaDummy_134_ne_145 D R) (nb091_alphaDummy_137_ne_146 R p) <|
              TAlphaVar.there (nb091_alphaDummy_134_ne_143 D R) (nb091_alphaDummy_137_ne_144 R p) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb091AlphaDummy127 D R))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb091AlphaDummy129 R p))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb091_alphaDummy_135_ne_147 D R) (nb091_alphaDummy_138_ne_148 R p) <|
          TAlphaVar.there (nb091_alphaDummy_135_ne_143 D R) (nb091_alphaDummy_138_ne_144 R p) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb091_alphaDummy_127_ne_131 D R) (nb091_alphaDummy_129_ne_132 R p) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb091_alphaDummy_127_ne_131 D R) (nb091_alphaDummy_129_ne_132 R p) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb091_alphaDummy_127_ne_131 D R) (nb091_alphaDummy_129_ne_132 R p) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
