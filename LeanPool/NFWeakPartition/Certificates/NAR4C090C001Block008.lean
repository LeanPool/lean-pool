/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C090C001Block007

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C090C001Part028`. -/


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

theorem nb090_alphaDummy_094_ne_127 (A : Class) :
    (nb090AlphaDummy094 A) ≠ (nb090AlphaDummy127 A) := by
  unfold nb090AlphaDummy127
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0120 A) 0)

theorem nb090_alphaDummy_096_ne_128 (h : Var) :
    (nb090AlphaDummy096 h) ≠ (nb090AlphaDummy128 h) := by
  unfold nb090AlphaDummy128
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0121 h) 0)

theorem nb090_alphaDummy_094_ne_125 (A : Class) :
    (nb090AlphaDummy094 A) ≠ (nb090AlphaDummy125 A) := by
  unfold nb090AlphaDummy125
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0118 A) 0)

theorem nb090_alphaDummy_096_ne_126 (h : Var) :
    (nb090AlphaDummy096 h) ≠ (nb090AlphaDummy126 h) := by
  unfold nb090AlphaDummy126
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0119 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0004`. -/
@[expose]
noncomputable def nb090SplitAlpha0004 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy127 A), (nb090AlphaDummy128 h)),
        ((nb090AlphaDummy125 A), (nb090AlphaDummy126 h)),
        ((nb090AlphaDummy094 A), (nb090AlphaDummy096 h)),
        ((nb090AlphaDummy093 A), (nb090AlphaDummy095 h)),
        ((nb090AlphaDummy123 A), (nb090AlphaDummy124 h)),
        ((nb090AlphaDummy097 A), (nb090AlphaDummy098 h)),
        ((nb090AlphaDummy051 A), (nb090AlphaDummy054 h)),
        ((nb090AlphaDummy050 A), (nb090AlphaDummy053 h)),
        ((nb090AlphaDummy049 A), (nb090AlphaDummy052 h)),
        ((nb090AlphaDummy055 A), (nb090AlphaDummy056 h)),
        ((nb090AlphaDummy047 A), (nb090AlphaDummy048 h)),
        ((nb090AlphaDummy045 A), (nb090AlphaDummy046 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy127 A))
          (synCphi (Class.cv (nb090AlphaDummy094 A)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy127 A))
            (synCphi (Class.cv (nb090AlphaDummy094 A))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy128 h))
          (synCphi (Class.cv (nb090AlphaDummy096 h)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy128 h))
            (synCphi (Class.cv (nb090AlphaDummy096 h)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_094_ne_101 A) (nb090_alphaDummy_096_ne_103 h) <|
      TAlphaVar.there (nb090_alphaDummy_094_ne_102 A) (nb090_alphaDummy_096_ne_104 h) <|
      TAlphaVar.there (nb090_alphaDummy_094_ne_127 A) (nb090_alphaDummy_096_ne_128 h) <|
      TAlphaVar.there (nb090_alphaDummy_094_ne_125 A) (nb090_alphaDummy_096_ne_126 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy094 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy096 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_101_ne_108 A) (nb090_alphaDummy_103_ne_111 h) <|
              TAlphaVar.there (nb090_alphaDummy_101_ne_107 A) (nb090_alphaDummy_103_ne_110 h) <|
              TAlphaVar.there (nb090_alphaDummy_101_ne_105 A) (nb090_alphaDummy_103_ne_106 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_108_ne_115 A)
                        (nb090_alphaDummy_111_ne_116 h) <| TAlphaVar.there
                        (nb090_alphaDummy_108_ne_113 A) (nb090_alphaDummy_111_ne_114 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy101 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy103 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_109_ne_115 A) (nb090_alphaDummy_112_ne_116 h) <|
                  TAlphaVar.there (nb090_alphaDummy_109_ne_113 A) (nb090_alphaDummy_112_ne_114 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy101 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy103 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy101 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy103 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_108_ne_119 A) (nb090_alphaDummy_111_ne_120 h) <|
              TAlphaVar.there (nb090_alphaDummy_108_ne_117 A) (nb090_alphaDummy_111_ne_118 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy101 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy103 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_109_ne_121 A) (nb090_alphaDummy_112_ne_122 h) <|
          TAlphaVar.there (nb090_alphaDummy_109_ne_117 A) (nb090_alphaDummy_112_ne_118 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_101_ne_105 A) (nb090_alphaDummy_103_ne_106 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_101_ne_105 A) (nb090_alphaDummy_103_ne_106 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_101_ne_105 A) (nb090_alphaDummy_103_ne_106 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part029`. -/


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

theorem nb090_alphaDummy_129_ne_136 (A : Class) :
    (nb090AlphaDummy129 A) ≠ (nb090AlphaDummy136 A) := by
  unfold nb090AlphaDummy136
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0126 A) 1)

theorem nb090_alphaDummy_131_ne_138 (h : Var) :
    (nb090AlphaDummy131 h) ≠ (nb090AlphaDummy138 h) := by
  unfold nb090AlphaDummy138
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0128 h) 1)

theorem nb090_alphaDummy_129_ne_135 (A : Class) :
    (nb090AlphaDummy129 A) ≠ (nb090AlphaDummy135 A) := by
  unfold nb090AlphaDummy135
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0126 A) 0)

theorem nb090_alphaDummy_131_ne_137 (h : Var) :
    (nb090AlphaDummy131 h) ≠ (nb090AlphaDummy137 h) := by
  unfold nb090AlphaDummy137
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0128 h) 0)

theorem nb090_alphaDummy_129_ne_141 (A : Class) :
    (nb090AlphaDummy129 A) ≠ (nb090AlphaDummy141 A) := by
  unfold nb090AlphaDummy141
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0130 A) 0)

theorem nb090_alphaDummy_131_ne_142 (h : Var) :
    (nb090AlphaDummy131 h) ≠ (nb090AlphaDummy142 h) := by
  unfold nb090AlphaDummy142
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0131 h) 0)

theorem nb090_alphaDummy_129_ne_139 (A : Class) :
    (nb090AlphaDummy129 A) ≠ (nb090AlphaDummy139 A) := by
  unfold nb090AlphaDummy139
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0127 A) 0)

theorem nb090_alphaDummy_131_ne_140 (h : Var) :
    (nb090AlphaDummy131 h) ≠ (nb090AlphaDummy140 h) := by
  unfold nb090AlphaDummy140
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0129 h) 0)

theorem nb090_alphaDummy_136_ne_143 (A : Class) :
    (nb090AlphaDummy136 A) ≠ (nb090AlphaDummy143 A) := by
  unfold nb090AlphaDummy143
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0132 A) 0)

theorem nb090_alphaDummy_138_ne_145 (h : Var) :
    (nb090AlphaDummy138 h) ≠ (nb090AlphaDummy145 h) := by
  unfold nb090AlphaDummy145
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0133 h) 0)

theorem nb090_alphaDummy_136_ne_144 (A : Class) :
    (nb090AlphaDummy136 A) ≠ (nb090AlphaDummy144 A) := by
  unfold nb090AlphaDummy144
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0132 A) 1)

theorem nb090_alphaDummy_138_ne_146 (h : Var) :
    (nb090AlphaDummy138 h) ≠ (nb090AlphaDummy146 h) := by
  unfold nb090AlphaDummy146
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0133 h) 1)

theorem nb090_alphaDummy_143_ne_150 (A : Class) :
    (nb090AlphaDummy143 A) ≠ (nb090AlphaDummy150 A) := by
  unfold nb090AlphaDummy150
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0136 A) 1)

theorem nb090_alphaDummy_145_ne_153 (h : Var) :
    (nb090AlphaDummy145 h) ≠ (nb090AlphaDummy153 h) := by
  unfold nb090AlphaDummy153
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0137 h) 1)

theorem nb090_alphaDummy_143_ne_149 (A : Class) :
    (nb090AlphaDummy143 A) ≠ (nb090AlphaDummy149 A) := by
  unfold nb090AlphaDummy149
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0136 A) 0)

theorem nb090_alphaDummy_145_ne_152 (h : Var) :
    (nb090AlphaDummy145 h) ≠ (nb090AlphaDummy152 h) := by
  unfold nb090AlphaDummy152
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0137 h) 0)

theorem nb090_alphaDummy_143_ne_147 (A : Class) :
    (nb090AlphaDummy143 A) ≠ (nb090AlphaDummy147 A) := by
  unfold nb090AlphaDummy147
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0134 A) 0)

theorem nb090_alphaDummy_145_ne_148 (h : Var) :
    (nb090AlphaDummy145 h) ≠ (nb090AlphaDummy148 h) := by
  unfold nb090AlphaDummy148
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0135 h) 0)

theorem nb090_alphaDummy_150_ne_157 (A : Class) :
    (nb090AlphaDummy150 A) ≠ (nb090AlphaDummy157 A) := by
  unfold nb090AlphaDummy157
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0140 A) 0)

theorem nb090_alphaDummy_153_ne_158 (h : Var) :
    (nb090AlphaDummy153 h) ≠ (nb090AlphaDummy158 h) := by
  unfold nb090AlphaDummy158
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0141 h) 0)

theorem nb090_alphaDummy_150_ne_155 (A : Class) :
    (nb090AlphaDummy150 A) ≠ (nb090AlphaDummy155 A) := by
  unfold nb090AlphaDummy155
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0138 A) 0)

theorem nb090_alphaDummy_153_ne_156 (h : Var) :
    (nb090AlphaDummy153 h) ≠ (nb090AlphaDummy156 h) := by
  unfold nb090AlphaDummy156
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0139 h) 0)

theorem nb090_alphaDummy_151_ne_157 (A : Class) :
    (nb090AlphaDummy151 A) ≠ (nb090AlphaDummy157 A) := by
  unfold nb090AlphaDummy157
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0144 A) 0)

theorem nb090_alphaDummy_154_ne_158 (h : Var) :
    (nb090AlphaDummy154 h) ≠ (nb090AlphaDummy158 h) := by
  unfold nb090AlphaDummy158
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0145 h) 0)

theorem nb090_alphaDummy_151_ne_155 (A : Class) :
    (nb090AlphaDummy151 A) ≠ (nb090AlphaDummy155 A) := by
  unfold nb090AlphaDummy155
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0142 A) 0)

theorem nb090_alphaDummy_154_ne_156 (h : Var) :
    (nb090AlphaDummy154 h) ≠ (nb090AlphaDummy156 h) := by
  unfold nb090AlphaDummy156
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0143 h) 0)

theorem nb090_alphaDummy_150_ne_161 (A : Class) :
    (nb090AlphaDummy150 A) ≠ (nb090AlphaDummy161 A) := by
  unfold nb090AlphaDummy161
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0148 A) 0)

theorem nb090_alphaDummy_153_ne_162 (h : Var) :
    (nb090AlphaDummy153 h) ≠ (nb090AlphaDummy162 h) := by
  unfold nb090AlphaDummy162
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0149 h) 0)

theorem nb090_alphaDummy_150_ne_159 (A : Class) :
    (nb090AlphaDummy150 A) ≠ (nb090AlphaDummy159 A) := by
  unfold nb090AlphaDummy159
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0146 A) 0)

theorem nb090_alphaDummy_153_ne_160 (h : Var) :
    (nb090AlphaDummy153 h) ≠ (nb090AlphaDummy160 h) := by
  unfold nb090AlphaDummy160
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0147 h) 0)

theorem nb090_alphaDummy_151_ne_163 (A : Class) :
    (nb090AlphaDummy151 A) ≠ (nb090AlphaDummy163 A) := by
  unfold nb090AlphaDummy163
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0152 A) 0)

theorem nb090_alphaDummy_154_ne_164 (h : Var) :
    (nb090AlphaDummy154 h) ≠ (nb090AlphaDummy164 h) := by
  unfold nb090AlphaDummy164
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0153 h) 0)

theorem nb090_alphaDummy_151_ne_159 (A : Class) :
    (nb090AlphaDummy151 A) ≠ (nb090AlphaDummy159 A) := by
  unfold nb090AlphaDummy159
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0150 A) 0)

theorem nb090_alphaDummy_154_ne_160 (h : Var) :
    (nb090AlphaDummy154 h) ≠ (nb090AlphaDummy160 h) := by
  unfold nb090AlphaDummy160
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0151 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0005`. -/
@[expose]
noncomputable def nb090SplitAlpha0005 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy141 A), (nb090AlphaDummy142 h)),
        ((nb090AlphaDummy139 A), (nb090AlphaDummy140 h)),
        ((nb090AlphaDummy130 A), (nb090AlphaDummy132 h)),
        ((nb090AlphaDummy129 A), (nb090AlphaDummy131 h)),
        ((nb090AlphaDummy133 A), (nb090AlphaDummy134 h)),
        ((nb090AlphaDummy051 A), (nb090AlphaDummy054 h)),
        ((nb090AlphaDummy050 A), (nb090AlphaDummy053 h)),
        ((nb090AlphaDummy049 A), (nb090AlphaDummy052 h)),
        ((nb090AlphaDummy055 A), (nb090AlphaDummy056 h)),
        ((nb090AlphaDummy047 A), (nb090AlphaDummy048 h)),
        ((nb090AlphaDummy045 A), (nb090AlphaDummy046 h)),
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

/-! Certificates from `NAR4C090C001Part030`. -/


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

theorem nb090_alphaDummy_136_ne_169 (A : Class) :
    (nb090AlphaDummy136 A) ≠ (nb090AlphaDummy169 A) := by
  unfold nb090AlphaDummy169
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0162 A) 0)

theorem nb090_alphaDummy_138_ne_170 (h : Var) :
    (nb090AlphaDummy138 h) ≠ (nb090AlphaDummy170 h) := by
  unfold nb090AlphaDummy170
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0163 h) 0)

theorem nb090_alphaDummy_136_ne_167 (A : Class) :
    (nb090AlphaDummy136 A) ≠ (nb090AlphaDummy167 A) := by
  unfold nb090AlphaDummy167
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0160 A) 0)

theorem nb090_alphaDummy_138_ne_168 (h : Var) :
    (nb090AlphaDummy138 h) ≠ (nb090AlphaDummy168 h) := by
  unfold nb090AlphaDummy168
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0161 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0006`. -/
@[expose]
noncomputable def nb090SplitAlpha0006 (v : Var) (u : Var) (A : Class) (h : Var) :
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
        ((nb090AlphaDummy051 A), (nb090AlphaDummy054 h)),
        ((nb090AlphaDummy050 A), (nb090AlphaDummy053 h)),
        ((nb090AlphaDummy049 A), (nb090AlphaDummy052 h)),
        ((nb090AlphaDummy055 A), (nb090AlphaDummy056 h)),
        ((nb090AlphaDummy047 A), (nb090AlphaDummy048 h)),
        ((nb090AlphaDummy045 A), (nb090AlphaDummy046 h)),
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
