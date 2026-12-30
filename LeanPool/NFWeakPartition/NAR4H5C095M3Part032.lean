/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C095M3Part031

/-! NF weak partition development: NAR4H5C095M3Part032. -/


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

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0067`. -/
@[expose]
noncomputable def nb095SplitAlpha0067 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy139 D R S_cls E), (nb095AlphaDummy140 f)),
        ((nb095AlphaDummy137 D R S_cls E), (nb095AlphaDummy138 f)),
        ((nb095AlphaDummy092 D R S_cls E), (nb095AlphaDummy094 f)),
        ((nb095AlphaDummy091 D R S_cls E), (nb095AlphaDummy093 f)),
        ((nb095AlphaDummy095 D R S_cls E), (nb095AlphaDummy096 f)),
        ((nb095AlphaDummy466 D R S_cls E), (nb095AlphaDummy468 f)),
        ((nb095AlphaDummy465 D R S_cls E), (nb095AlphaDummy467 f)),
        ((nb095AlphaDummy469 D R S_cls E), (nb095AlphaDummy470 f)),
        ((nb095AlphaDummy387 D R S_cls E), (nb095AlphaDummy390 f)),
        ((nb095AlphaDummy386 D R S_cls E), (nb095AlphaDummy389 f)),
        ((nb095AlphaDummy385 D R S_cls E), (nb095AlphaDummy388 f)),
        ((nb095AlphaDummy391 D R S_cls E), (nb095AlphaDummy392 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy139 D R S_cls E))
          (Class.cab (nb095AlphaDummy133 D R S_cls E)
            (synWrex (nb095AlphaDummy134 D R S_cls E)
              (Class.cv (nb095AlphaDummy092 D R S_cls E))
              (Wff.classEq (Class.cv (nb095AlphaDummy133 D R S_cls E))
                (synCphi (Class.cv (nb095AlphaDummy134 D R S_cls E))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy139 D R S_cls E))
            (Class.cab (nb095AlphaDummy133 D R S_cls E)
              (synWrex (nb095AlphaDummy134 D R S_cls E)
                (Class.cv (nb095AlphaDummy092 D R S_cls E))
                (Wff.classEq (Class.cv (nb095AlphaDummy133 D R S_cls E))
                  (synCphi (Class.cv (nb095AlphaDummy134 D R S_cls E)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy140 f))
          (Class.cab (nb095AlphaDummy135 f)
            (synWrex (nb095AlphaDummy136 f) (Class.cv (nb095AlphaDummy094 f))
              (Wff.classEq (Class.cv (nb095AlphaDummy135 f))
                (synCphi (Class.cv (nb095AlphaDummy136 f))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy140 f))
            (Class.cab (nb095AlphaDummy135 f)
              (synWrex (nb095AlphaDummy136 f) (Class.cv (nb095AlphaDummy094 f))
                (Wff.classEq (Class.cv (nb095AlphaDummy135 f))
                  (synCphi (Class.cv (nb095AlphaDummy136 f))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_092_ne_134 D R S_cls E) (nb095_alphaDummy_094_ne_136 f) <|
      TAlphaVar.there (nb095_alphaDummy_092_ne_133 D R S_cls E) (nb095_alphaDummy_094_ne_135 f) <|
      TAlphaVar.there (nb095_alphaDummy_092_ne_139 D R S_cls E) (nb095_alphaDummy_094_ne_140 f) <|
      TAlphaVar.there (nb095_alphaDummy_092_ne_137 D R S_cls E) (nb095_alphaDummy_094_ne_138 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy092 D R S_cls E))).fv ∪ ((Class.cv
            (nb095AlphaDummy091 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy094 f))).fv ∪ ((Class.cv (nb095AlphaDummy093
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_134_ne_141 D R S_cls E) (nb095_alphaDummy_136_ne_143 f) <|
      TAlphaVar.there (nb095_alphaDummy_134_ne_142 D R S_cls E) (nb095_alphaDummy_136_ne_144 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy134 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy136 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_141_ne_148 D R S_cls E)
                (nb095_alphaDummy_143_ne_151 f) <| TAlphaVar.there
                (nb095_alphaDummy_141_ne_147 D R S_cls E) (nb095_alphaDummy_143_ne_150 f) <|
              TAlphaVar.there (nb095_alphaDummy_141_ne_145 D R S_cls E)
                (nb095_alphaDummy_143_ne_146 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb095_alphaDummy_148_ne_155 D R S_cls E)
                        (nb095_alphaDummy_151_ne_156 f) <| TAlphaVar.there
                        (nb095_alphaDummy_148_ne_153 D R S_cls E) (nb095_alphaDummy_151_ne_154 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb095AlphaDummy141 D R S_cls E))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb095AlphaDummy143 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_149_ne_155 D R S_cls E)
                    (nb095_alphaDummy_152_ne_156 f) <| TAlphaVar.there
                    (nb095_alphaDummy_149_ne_153 D R S_cls E) (nb095_alphaDummy_152_ne_154 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy141 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy143 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy141 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy143 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_148_ne_159 D R S_cls E)
                (nb095_alphaDummy_151_ne_160 f) <| TAlphaVar.there
                (nb095_alphaDummy_148_ne_157 D R S_cls E) (nb095_alphaDummy_151_ne_158 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy141 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy143 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_149_ne_161 D R S_cls E)
            (nb095_alphaDummy_152_ne_162 f) <| TAlphaVar.there
            (nb095_alphaDummy_149_ne_157 D R S_cls E) (nb095_alphaDummy_152_ne_158 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_141_ne_145 D R S_cls E)
            (nb095_alphaDummy_143_ne_146 f) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_141_ne_145 D R S_cls E) (nb095_alphaDummy_143_ne_146 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_141_ne_145 D R S_cls E) (nb095_alphaDummy_143_ne_146 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0068`. -/
@[expose]
noncomputable def nb095SplitAlpha0068 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy167 D R S_cls E), (nb095AlphaDummy168 f)),
        ((nb095AlphaDummy165 D R S_cls E), (nb095AlphaDummy166 f)),
        ((nb095AlphaDummy134 D R S_cls E), (nb095AlphaDummy136 f)),
        ((nb095AlphaDummy133 D R S_cls E), (nb095AlphaDummy135 f)),
        ((nb095AlphaDummy163 D R S_cls E), (nb095AlphaDummy164 f)),
        ((nb095AlphaDummy137 D R S_cls E), (nb095AlphaDummy138 f)),
        ((nb095AlphaDummy092 D R S_cls E), (nb095AlphaDummy094 f)),
        ((nb095AlphaDummy091 D R S_cls E), (nb095AlphaDummy093 f)),
        ((nb095AlphaDummy095 D R S_cls E), (nb095AlphaDummy096 f)),
        ((nb095AlphaDummy466 D R S_cls E), (nb095AlphaDummy468 f)),
        ((nb095AlphaDummy465 D R S_cls E), (nb095AlphaDummy467 f)),
        ((nb095AlphaDummy469 D R S_cls E), (nb095AlphaDummy470 f)),
        ((nb095AlphaDummy387 D R S_cls E), (nb095AlphaDummy390 f)),
        ((nb095AlphaDummy386 D R S_cls E), (nb095AlphaDummy389 f)),
        ((nb095AlphaDummy385 D R S_cls E), (nb095AlphaDummy388 f)),
        ((nb095AlphaDummy391 D R S_cls E), (nb095AlphaDummy392 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy167 D R S_cls E))
          (synCphi (Class.cv (nb095AlphaDummy134 D R S_cls E)))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy167 D R S_cls E))
            (synCphi (Class.cv (nb095AlphaDummy134 D R S_cls E))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy168 f))
          (synCphi (Class.cv (nb095AlphaDummy136 f)))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy168 f))
            (synCphi (Class.cv (nb095AlphaDummy136 f)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_134_ne_141 D R S_cls E) (nb095_alphaDummy_136_ne_143 f) <|
      TAlphaVar.there (nb095_alphaDummy_134_ne_142 D R S_cls E) (nb095_alphaDummy_136_ne_144 f) <|
      TAlphaVar.there (nb095_alphaDummy_134_ne_167 D R S_cls E) (nb095_alphaDummy_136_ne_168 f) <|
      TAlphaVar.there (nb095_alphaDummy_134_ne_165 D R S_cls E) (nb095_alphaDummy_136_ne_166 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy134 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy136 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_141_ne_148 D R S_cls E)
                (nb095_alphaDummy_143_ne_151 f) <| TAlphaVar.there
                (nb095_alphaDummy_141_ne_147 D R S_cls E) (nb095_alphaDummy_143_ne_150 f) <|
              TAlphaVar.there (nb095_alphaDummy_141_ne_145 D R S_cls E)
                (nb095_alphaDummy_143_ne_146 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb095_alphaDummy_148_ne_155 D R S_cls E)
                        (nb095_alphaDummy_151_ne_156 f) <| TAlphaVar.there
                        (nb095_alphaDummy_148_ne_153 D R S_cls E) (nb095_alphaDummy_151_ne_154 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb095AlphaDummy141 D R S_cls E))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb095AlphaDummy143 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_149_ne_155 D R S_cls E)
                    (nb095_alphaDummy_152_ne_156 f) <| TAlphaVar.there
                    (nb095_alphaDummy_149_ne_153 D R S_cls E) (nb095_alphaDummy_152_ne_154 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy141 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy143 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy141 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy143 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_148_ne_159 D R S_cls E)
                (nb095_alphaDummy_151_ne_160 f) <| TAlphaVar.there
                (nb095_alphaDummy_148_ne_157 D R S_cls E) (nb095_alphaDummy_151_ne_158 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy141 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy143 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_149_ne_161 D R S_cls E)
            (nb095_alphaDummy_152_ne_162 f) <| TAlphaVar.there
            (nb095_alphaDummy_149_ne_157 D R S_cls E) (nb095_alphaDummy_152_ne_158 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_141_ne_145 D R S_cls E)
            (nb095_alphaDummy_143_ne_146 f) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_141_ne_145 D R S_cls E) (nb095_alphaDummy_143_ne_146 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_141_ne_145 D R S_cls E) (nb095_alphaDummy_143_ne_146 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0069`. -/
@[expose]
noncomputable def nb095SplitAlpha0069 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) (dv_f_u : f ≠ u) (dv_f_x : f ≠ x) :
    TAlphaWff
      [((nb095AlphaDummy387 D R S_cls E), (nb095AlphaDummy390 f)),
        ((nb095AlphaDummy386 D R S_cls E), (nb095AlphaDummy389 f)),
        ((nb095AlphaDummy385 D R S_cls E), (nb095AlphaDummy388 f)),
        ((nb095AlphaDummy391 D R S_cls E), (nb095AlphaDummy392 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.classMem (synCop (Class.cv (nb095AlphaDummy385 D R S_cls E))
          (Class.cv (nb095AlphaDummy387 D R S_cls E)))
        (synCcnv (synCcnv (Class.cv (nb095AlphaDummy000 D R S_cls E)))))
      (Wff.classMem (synCop (Class.cv (nb095AlphaDummy388 f))
          (Class.cv (nb095AlphaDummy390 f))) (synCcnv (synCcnv (Class.cv f)))) :=
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0059 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_387_ne_430 D R S_cls E)
            (nb095_alphaDummy_390_ne_432 f) <| TAlphaVar.there
            (nb095_alphaDummy_387_ne_429 D R S_cls E) (nb095_alphaDummy_390_ne_431 f) <|
          TAlphaVar.there (nb095_alphaDummy_387_ne_459 D R S_cls E)
            (nb095_alphaDummy_390_ne_460 f) <| TAlphaVar.there
            (nb095_alphaDummy_387_ne_433 D R S_cls E) (nb095_alphaDummy_390_ne_434 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb095AlphaDummy385 D R S_cls E))).fv ∪ ((Class.cv
                (nb095AlphaDummy387 D R S_cls E))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb095AlphaDummy388 f))).fv ∪ ((Class.cv
                (nb095AlphaDummy390 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab (nb095SplitAlpha0060 x u D R S_cls f E)) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb095_alphaDummy_466_ne_469 D R S_cls E))
            (Ne.symm (nb095_alphaDummy_468_ne_470 f)) <| TAlphaVar.there
            (Ne.symm (nb095_alphaDummy_465_ne_469 D R S_cls E))
            (Ne.symm (nb095_alphaDummy_467_ne_470 f)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0061 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_466_ne_472 D R S_cls E)
            (nb095_alphaDummy_468_ne_474 f) <| TAlphaVar.there
            (nb095_alphaDummy_466_ne_471 D R S_cls E) (nb095_alphaDummy_468_ne_473 f) <|
          TAlphaVar.there (nb095_alphaDummy_466_ne_501 D R S_cls E)
            (nb095_alphaDummy_468_ne_502 f) <| TAlphaVar.there
            (nb095_alphaDummy_466_ne_475 D R S_cls E) (nb095_alphaDummy_468_ne_476 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb095AlphaDummy465 D R S_cls E))).fv ∪ ((Class.cv
                (nb095AlphaDummy466 D R S_cls E))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb095AlphaDummy467 f))).fv ∪ ((Class.cv
                (nb095AlphaDummy468 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0062 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0063 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_465_ne_508 D R S_cls E)
            (nb095_alphaDummy_467_ne_510 f) <| TAlphaVar.there
            (nb095_alphaDummy_465_ne_507 D R S_cls E) (nb095_alphaDummy_467_ne_509 f) <|
          TAlphaVar.there (nb095_alphaDummy_465_ne_537 D R S_cls E)
            (nb095_alphaDummy_467_ne_538 f) <| TAlphaVar.there
            (nb095_alphaDummy_465_ne_511 D R S_cls E) (nb095_alphaDummy_467_ne_512 f) <|
          TAlphaVar.there
            (freshVar_injective (((synCcnv (Class.cv (nb095AlphaDummy000 D R S_cls E)))).fv) (by
                decide))
            (freshVar_injective (((synCcnv (Class.cv f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb095AlphaDummy466 D R S_cls E))).fv ∪ ((Class.cv
                (nb095AlphaDummy465 D R S_cls E))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb095AlphaDummy468 f))).fv ∪ ((Class.cv
                (nb095AlphaDummy467 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0064 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cab <|
  TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb095_alphaDummy_092_ne_095 D R S_cls E))
            (Ne.symm (nb095_alphaDummy_094_ne_096 f)) <| TAlphaVar.there
            (Ne.symm (nb095_alphaDummy_091_ne_095 D R S_cls E))
            (Ne.symm (nb095_alphaDummy_093_ne_096 f)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0065 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_092_ne_098 D R S_cls E)
            (nb095_alphaDummy_094_ne_100 f) <| TAlphaVar.there
            (nb095_alphaDummy_092_ne_097 D R S_cls E) (nb095_alphaDummy_094_ne_099 f) <|
          TAlphaVar.there (nb095_alphaDummy_092_ne_127 D R S_cls E)
            (nb095_alphaDummy_094_ne_128 f) <| TAlphaVar.there
            (nb095_alphaDummy_092_ne_101 D R S_cls E) (nb095_alphaDummy_094_ne_102 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb095AlphaDummy091 D R S_cls E))).fv ∪ ((Class.cv
                (nb095AlphaDummy092 D R S_cls E))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb095AlphaDummy093 f))).fv ∪ ((Class.cv
                (nb095AlphaDummy094 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0066 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0067 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_091_ne_134 D R S_cls E)
            (nb095_alphaDummy_093_ne_136 f) <| TAlphaVar.there
            (nb095_alphaDummy_091_ne_133 D R S_cls E) (nb095_alphaDummy_093_ne_135 f) <|
          TAlphaVar.there (nb095_alphaDummy_091_ne_163 D R S_cls E)
            (nb095_alphaDummy_093_ne_164 f) <| TAlphaVar.there
            (nb095_alphaDummy_091_ne_137 D R S_cls E) (nb095_alphaDummy_093_ne_138 f) <|
          TAlphaVar.there
            (freshVar_injective (((Class.cv (nb095AlphaDummy000 D R S_cls E))).fv) (by decide))
            (freshVar_injective (((Class.cv f)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb095AlphaDummy092 D R S_cls E))).fv ∪ ((Class.cv
                (nb095AlphaDummy091 D R S_cls E))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb095AlphaDummy094 f))).fv ∪ ((Class.cv
                (nb095AlphaDummy093 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0068 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_092 D R S_cls E) (nb095_alphaDummy_f_ne_094 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_091 D R S_cls E) (nb095_alphaDummy_f_ne_093 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_095 D R S_cls E) (nb095_alphaDummy_f_ne_096 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_466 D R S_cls E) (nb095_alphaDummy_f_ne_468 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_465 D R S_cls E) (nb095_alphaDummy_f_ne_467 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_469 D R S_cls E) (nb095_alphaDummy_f_ne_470 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_387 D R S_cls E) (nb095_alphaDummy_f_ne_390 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_386 D R S_cls E) (nb095_alphaDummy_f_ne_389 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_385 D R S_cls E) (nb095_alphaDummy_f_ne_388 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_391 D R S_cls E) (nb095_alphaDummy_f_ne_392 f) <|
  TAlphaVar.there (freshVar_injective ((R).fv ∪ (D).fv ∪ (S_cls).fv ∪ (E).fv) (by decide)) dv_f_u <|
  TAlphaVar.there (freshVar_injective ((R).fv ∪ (D).fv ∪ (S_cls).fv ∪ (E).fv) (by decide)) dv_f_x <|
  TAlphaVar.here _ _ _


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
