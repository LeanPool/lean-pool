/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C090C001Block025

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C090C001Part075`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0053`. -/
@[expose]
noncomputable def nb090SplitAlpha0053 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy141 A), (nb090AlphaDummy142 h)),
        ((nb090AlphaDummy139 A), (nb090AlphaDummy140 h)),
        ((nb090AlphaDummy130 A), (nb090AlphaDummy132 h)),
        ((nb090AlphaDummy129 A), (nb090AlphaDummy131 h)),
        ((nb090AlphaDummy133 A), (nb090AlphaDummy134 h)),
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

/-! Certificates from `NAR4C090C001Part076`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0054`. -/
@[expose]
noncomputable def nb090SplitAlpha0054 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy169 A), (nb090AlphaDummy170 h)),
        ((nb090AlphaDummy167 A), (nb090AlphaDummy168 h)),
        ((nb090AlphaDummy136 A), (nb090AlphaDummy138 h)),
        ((nb090AlphaDummy135 A), (nb090AlphaDummy137 h)),
        ((nb090AlphaDummy165 A), (nb090AlphaDummy166 h)),
        ((nb090AlphaDummy139 A), (nb090AlphaDummy140 h)),
        ((nb090AlphaDummy130 A), (nb090AlphaDummy132 h)),
        ((nb090AlphaDummy129 A), (nb090AlphaDummy131 h)),
        ((nb090AlphaDummy133 A), (nb090AlphaDummy134 h)),
        ((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy421 A), (nb090AlphaDummy422 h)),
        ((nb090AlphaDummy419 A), (nb090AlphaDummy420 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy169 A))
          (synCphi (Class.cv (nb090AlphaDummy136 A)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy169 A))
            (synCphi (Class.cv (nb090AlphaDummy136 A))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy170 h))
          (synCphi (Class.cv (nb090AlphaDummy138 h)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy170 h))
            (synCphi (Class.cv (nb090AlphaDummy138 h)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_136_ne_143 A) (nb090_alphaDummy_138_ne_145 h) <|
      TAlphaVar.there (nb090_alphaDummy_136_ne_144 A) (nb090_alphaDummy_138_ne_146 h) <|
      TAlphaVar.there (nb090_alphaDummy_136_ne_169 A) (nb090_alphaDummy_138_ne_170 h) <|
      TAlphaVar.there (nb090_alphaDummy_136_ne_167 A) (nb090_alphaDummy_138_ne_168 h) <|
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

/-! Certificates from `NAR4C090C001Part077`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0055`. -/
@[expose]
noncomputable def nb090SplitAlpha0055 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy177 A), (nb090AlphaDummy178 h)),
        ((nb090AlphaDummy175 A), (nb090AlphaDummy176 h)),
        ((nb090AlphaDummy130 A), (nb090AlphaDummy132 h)),
        ((nb090AlphaDummy129 A), (nb090AlphaDummy131 h)),
        ((nb090AlphaDummy133 A), (nb090AlphaDummy134 h)),
        ((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy421 A), (nb090AlphaDummy422 h)),
        ((nb090AlphaDummy419 A), (nb090AlphaDummy420 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy177 A))
          (Class.cab (nb090AlphaDummy171 A)
            (synWrex (nb090AlphaDummy172 A) (Class.cv (nb090AlphaDummy130 A))
              (Wff.classEq (Class.cv (nb090AlphaDummy171 A))
                (synCphi (Class.cv (nb090AlphaDummy172 A))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy177 A))
            (Class.cab (nb090AlphaDummy171 A)
              (synWrex (nb090AlphaDummy172 A) (Class.cv (nb090AlphaDummy130 A))
                (Wff.classEq (Class.cv (nb090AlphaDummy171 A))
                  (synCphi (Class.cv (nb090AlphaDummy172 A)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy178 h))
          (Class.cab (nb090AlphaDummy173 h)
            (synWrex (nb090AlphaDummy174 h) (Class.cv (nb090AlphaDummy132 h))
              (Wff.classEq (Class.cv (nb090AlphaDummy173 h))
                (synCphi (Class.cv (nb090AlphaDummy174 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy178 h))
            (Class.cab (nb090AlphaDummy173 h)
              (synWrex (nb090AlphaDummy174 h) (Class.cv (nb090AlphaDummy132 h))
                (Wff.classEq (Class.cv (nb090AlphaDummy173 h))
                  (synCphi (Class.cv (nb090AlphaDummy174 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_130_ne_172 A) (nb090_alphaDummy_132_ne_174 h) <|
      TAlphaVar.there (nb090_alphaDummy_130_ne_171 A) (nb090_alphaDummy_132_ne_173 h) <|
      TAlphaVar.there (nb090_alphaDummy_130_ne_177 A) (nb090_alphaDummy_132_ne_178 h) <|
      TAlphaVar.there (nb090_alphaDummy_130_ne_175 A) (nb090_alphaDummy_132_ne_176 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy130 A))).fv ∪ ((Class.cv (nb090AlphaDummy129
            A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy132 h))).fv ∪ ((Class.cv (nb090AlphaDummy131
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_172_ne_179 A) (nb090_alphaDummy_174_ne_181 h) <|
      TAlphaVar.there (nb090_alphaDummy_172_ne_180 A) (nb090_alphaDummy_174_ne_182 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy172 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy174 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_179_ne_186 A) (nb090_alphaDummy_181_ne_189 h) <|
              TAlphaVar.there (nb090_alphaDummy_179_ne_185 A) (nb090_alphaDummy_181_ne_188 h) <|
              TAlphaVar.there (nb090_alphaDummy_179_ne_183 A) (nb090_alphaDummy_181_ne_184 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_186_ne_193 A)
                        (nb090_alphaDummy_189_ne_194 h) <| TAlphaVar.there
                        (nb090_alphaDummy_186_ne_191 A) (nb090_alphaDummy_189_ne_192 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy179 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy181 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_187_ne_193 A) (nb090_alphaDummy_190_ne_194 h) <|
                  TAlphaVar.there (nb090_alphaDummy_187_ne_191 A) (nb090_alphaDummy_190_ne_192 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy179 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy181 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy179 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy181 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_186_ne_197 A) (nb090_alphaDummy_189_ne_198 h) <|
              TAlphaVar.there (nb090_alphaDummy_186_ne_195 A) (nb090_alphaDummy_189_ne_196 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy179 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy181 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_187_ne_199 A) (nb090_alphaDummy_190_ne_200 h) <|
          TAlphaVar.there (nb090_alphaDummy_187_ne_195 A) (nb090_alphaDummy_190_ne_196 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_179_ne_183 A) (nb090_alphaDummy_181_ne_184 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_179_ne_183 A) (nb090_alphaDummy_181_ne_184 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_179_ne_183 A) (nb090_alphaDummy_181_ne_184 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
