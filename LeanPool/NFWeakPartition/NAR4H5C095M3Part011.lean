/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C095M3Part010

/-! NF weak partition development: NAR4H5C095M3Part011. -/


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

theorem nb095_alphaDummy_092_ne_134 (D R S_cls E : Class) :
    (nb095AlphaDummy092 D R S_cls E) ≠ (nb095AlphaDummy134 D R S_cls E) := by
  unfold nb095AlphaDummy134
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0122 D R S_cls E) 1)

theorem nb095_alphaDummy_094_ne_136 (f : Var) :
    (nb095AlphaDummy094 f) ≠ (nb095AlphaDummy136 f) := by
  unfold nb095AlphaDummy136
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0124 f) 1)

theorem nb095_alphaDummy_092_ne_133 (D R S_cls E : Class) :
    (nb095AlphaDummy092 D R S_cls E) ≠ (nb095AlphaDummy133 D R S_cls E) := by
  unfold nb095AlphaDummy133
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0122 D R S_cls E) 0)

theorem nb095_alphaDummy_094_ne_135 (f : Var) :
    (nb095AlphaDummy094 f) ≠ (nb095AlphaDummy135 f) := by
  unfold nb095AlphaDummy135
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0124 f) 0)

theorem nb095_alphaDummy_092_ne_139 (D R S_cls E : Class) :
    (nb095AlphaDummy092 D R S_cls E) ≠ (nb095AlphaDummy139 D R S_cls E) := by
  unfold nb095AlphaDummy139
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0126 D R S_cls E) 0)

theorem nb095_alphaDummy_094_ne_140 (f : Var) :
    (nb095AlphaDummy094 f) ≠ (nb095AlphaDummy140 f) := by
  unfold nb095AlphaDummy140
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0127 f) 0)

theorem nb095_alphaDummy_092_ne_137 (D R S_cls E : Class) :
    (nb095AlphaDummy092 D R S_cls E) ≠ (nb095AlphaDummy137 D R S_cls E) := by
  unfold nb095AlphaDummy137
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0123 D R S_cls E) 0)

theorem nb095_alphaDummy_094_ne_138 (f : Var) :
    (nb095AlphaDummy094 f) ≠ (nb095AlphaDummy138 f) := by
  unfold nb095AlphaDummy138
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0125 f) 0)

theorem nb095_alphaDummy_134_ne_141 (D R S_cls E : Class) :
    (nb095AlphaDummy134 D R S_cls E) ≠ (nb095AlphaDummy141 D R S_cls E) := by
  unfold nb095AlphaDummy141
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0128 D R S_cls E) 0)

theorem nb095_alphaDummy_136_ne_143 (f : Var) :
    (nb095AlphaDummy136 f) ≠ (nb095AlphaDummy143 f) := by
  unfold nb095AlphaDummy143
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0129 f) 0)

theorem nb095_alphaDummy_134_ne_142 (D R S_cls E : Class) :
    (nb095AlphaDummy134 D R S_cls E) ≠ (nb095AlphaDummy142 D R S_cls E) := by
  unfold nb095AlphaDummy142
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0128 D R S_cls E) 1)

theorem nb095_alphaDummy_136_ne_144 (f : Var) :
    (nb095AlphaDummy136 f) ≠ (nb095AlphaDummy144 f) := by
  unfold nb095AlphaDummy144
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0129 f) 1)

theorem nb095_alphaDummy_141_ne_148 (D R S_cls E : Class) :
    (nb095AlphaDummy141 D R S_cls E) ≠ (nb095AlphaDummy148 D R S_cls E) := by
  unfold nb095AlphaDummy148
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0132 D R S_cls E) 1)

theorem nb095_alphaDummy_143_ne_151 (f : Var) :
    (nb095AlphaDummy143 f) ≠ (nb095AlphaDummy151 f) := by
  unfold nb095AlphaDummy151
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0133 f) 1)

theorem nb095_alphaDummy_141_ne_147 (D R S_cls E : Class) :
    (nb095AlphaDummy141 D R S_cls E) ≠ (nb095AlphaDummy147 D R S_cls E) := by
  unfold nb095AlphaDummy147
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0132 D R S_cls E) 0)

theorem nb095_alphaDummy_143_ne_150 (f : Var) :
    (nb095AlphaDummy143 f) ≠ (nb095AlphaDummy150 f) := by
  unfold nb095AlphaDummy150
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0133 f) 0)

theorem nb095_alphaDummy_141_ne_145 (D R S_cls E : Class) :
    (nb095AlphaDummy141 D R S_cls E) ≠ (nb095AlphaDummy145 D R S_cls E) := by
  unfold nb095AlphaDummy145
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0130 D R S_cls E) 0)

theorem nb095_alphaDummy_143_ne_146 (f : Var) :
    (nb095AlphaDummy143 f) ≠ (nb095AlphaDummy146 f) := by
  unfold nb095AlphaDummy146
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0131 f) 0)

theorem nb095_alphaDummy_148_ne_155 (D R S_cls E : Class) :
    (nb095AlphaDummy148 D R S_cls E) ≠ (nb095AlphaDummy155 D R S_cls E) := by
  unfold nb095AlphaDummy155
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0136 D R S_cls E) 0)

theorem nb095_alphaDummy_151_ne_156 (f : Var) :
    (nb095AlphaDummy151 f) ≠ (nb095AlphaDummy156 f) := by
  unfold nb095AlphaDummy156
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0137 f) 0)

theorem nb095_alphaDummy_148_ne_153 (D R S_cls E : Class) :
    (nb095AlphaDummy148 D R S_cls E) ≠ (nb095AlphaDummy153 D R S_cls E) := by
  unfold nb095AlphaDummy153
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0134 D R S_cls E) 0)

theorem nb095_alphaDummy_151_ne_154 (f : Var) :
    (nb095AlphaDummy151 f) ≠ (nb095AlphaDummy154 f) := by
  unfold nb095AlphaDummy154
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0135 f) 0)

theorem nb095_alphaDummy_149_ne_155 (D R S_cls E : Class) :
    (nb095AlphaDummy149 D R S_cls E) ≠ (nb095AlphaDummy155 D R S_cls E) := by
  unfold nb095AlphaDummy155
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0140 D R S_cls E) 0)

theorem nb095_alphaDummy_152_ne_156 (f : Var) :
    (nb095AlphaDummy152 f) ≠ (nb095AlphaDummy156 f) := by
  unfold nb095AlphaDummy156
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0141 f) 0)

theorem nb095_alphaDummy_149_ne_153 (D R S_cls E : Class) :
    (nb095AlphaDummy149 D R S_cls E) ≠ (nb095AlphaDummy153 D R S_cls E) := by
  unfold nb095AlphaDummy153
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0138 D R S_cls E) 0)

theorem nb095_alphaDummy_152_ne_154 (f : Var) :
    (nb095AlphaDummy152 f) ≠ (nb095AlphaDummy154 f) := by
  unfold nb095AlphaDummy154
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0139 f) 0)

theorem nb095_alphaDummy_148_ne_159 (D R S_cls E : Class) :
    (nb095AlphaDummy148 D R S_cls E) ≠ (nb095AlphaDummy159 D R S_cls E) := by
  unfold nb095AlphaDummy159
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0144 D R S_cls E) 0)

theorem nb095_alphaDummy_151_ne_160 (f : Var) :
    (nb095AlphaDummy151 f) ≠ (nb095AlphaDummy160 f) := by
  unfold nb095AlphaDummy160
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0145 f) 0)

theorem nb095_alphaDummy_148_ne_157 (D R S_cls E : Class) :
    (nb095AlphaDummy148 D R S_cls E) ≠ (nb095AlphaDummy157 D R S_cls E) := by
  unfold nb095AlphaDummy157
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0142 D R S_cls E) 0)

theorem nb095_alphaDummy_151_ne_158 (f : Var) :
    (nb095AlphaDummy151 f) ≠ (nb095AlphaDummy158 f) := by
  unfold nb095AlphaDummy158
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0143 f) 0)

theorem nb095_alphaDummy_149_ne_161 (D R S_cls E : Class) :
    (nb095AlphaDummy149 D R S_cls E) ≠ (nb095AlphaDummy161 D R S_cls E) := by
  unfold nb095AlphaDummy161
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0148 D R S_cls E) 0)

theorem nb095_alphaDummy_152_ne_162 (f : Var) :
    (nb095AlphaDummy152 f) ≠ (nb095AlphaDummy162 f) := by
  unfold nb095AlphaDummy162
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0149 f) 0)

theorem nb095_alphaDummy_149_ne_157 (D R S_cls E : Class) :
    (nb095AlphaDummy149 D R S_cls E) ≠ (nb095AlphaDummy157 D R S_cls E) := by
  unfold nb095AlphaDummy157
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0146 D R S_cls E) 0)

theorem nb095_alphaDummy_152_ne_158 (f : Var) :
    (nb095AlphaDummy152 f) ≠ (nb095AlphaDummy158 f) := by
  unfold nb095AlphaDummy158
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0147 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0006`. -/
@[expose]
noncomputable def nb095SplitAlpha0006 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy139 D R S_cls E), (nb095AlphaDummy140 f)),
        ((nb095AlphaDummy137 D R S_cls E), (nb095AlphaDummy138 f)),
        ((nb095AlphaDummy092 D R S_cls E), (nb095AlphaDummy094 f)),
        ((nb095AlphaDummy091 D R S_cls E), (nb095AlphaDummy093 f)),
        ((nb095AlphaDummy095 D R S_cls E), (nb095AlphaDummy096 f)),
        ((nb095AlphaDummy013 D R S_cls E), (nb095AlphaDummy016 f)),
        ((nb095AlphaDummy012 D R S_cls E), (nb095AlphaDummy015 f)),
        ((nb095AlphaDummy011 D R S_cls E), (nb095AlphaDummy014 f)),
        ((nb095AlphaDummy017 D R S_cls E), (nb095AlphaDummy018 f)),
        ((nb095AlphaDummy009 D R S_cls E), (nb095AlphaDummy010 f)),
        ((nb095AlphaDummy007 D R S_cls E), (nb095AlphaDummy008 f)),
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

theorem nb095_alphaDummy_134_ne_167 (D R S_cls E : Class) :
    (nb095AlphaDummy134 D R S_cls E) ≠ (nb095AlphaDummy167 D R S_cls E) := by
  unfold nb095AlphaDummy167
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0158 D R S_cls E) 0)

theorem nb095_alphaDummy_136_ne_168 (f : Var) :
    (nb095AlphaDummy136 f) ≠ (nb095AlphaDummy168 f) := by
  unfold nb095AlphaDummy168
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0159 f) 0)

theorem nb095_alphaDummy_134_ne_165 (D R S_cls E : Class) :
    (nb095AlphaDummy134 D R S_cls E) ≠ (nb095AlphaDummy165 D R S_cls E) := by
  unfold nb095AlphaDummy165
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0156 D R S_cls E) 0)

theorem nb095_alphaDummy_136_ne_166 (f : Var) :
    (nb095AlphaDummy136 f) ≠ (nb095AlphaDummy166 f) := by
  unfold nb095AlphaDummy166
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0157 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0007`. -/
@[expose]
noncomputable def nb095SplitAlpha0007 (x : Var) (u : Var) (D : Class) (R : Class)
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
        ((nb095AlphaDummy013 D R S_cls E), (nb095AlphaDummy016 f)),
        ((nb095AlphaDummy012 D R S_cls E), (nb095AlphaDummy015 f)),
        ((nb095AlphaDummy011 D R S_cls E), (nb095AlphaDummy014 f)),
        ((nb095AlphaDummy017 D R S_cls E), (nb095AlphaDummy018 f)),
        ((nb095AlphaDummy009 D R S_cls E), (nb095AlphaDummy010 f)),
        ((nb095AlphaDummy007 D R S_cls E), (nb095AlphaDummy008 f)),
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


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
