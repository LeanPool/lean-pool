/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C093M3Part004

/-! NF weak partition development: NAR4H5C093M3Part005. -/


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

theorem nb093_alphaDummy_045_ne_136 (A : Class) :
    (nb093AlphaDummy045 A) ≠ (nb093AlphaDummy136 A) := by
  unfold nb093AlphaDummy136
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0138 A) 0)

theorem nb093_alphaDummy_047_ne_138 (r d : Var) :
    (nb093AlphaDummy047 r d) ≠ (nb093AlphaDummy138 r d) := by
  unfold nb093AlphaDummy138
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0139 r d) 0)

theorem nb093_alphaDummy_045_ne_137 (A : Class) :
    (nb093AlphaDummy045 A) ≠ (nb093AlphaDummy137 A) := by
  unfold nb093AlphaDummy137
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0138 A) 1)

theorem nb093_alphaDummy_047_ne_139 (r d : Var) :
    (nb093AlphaDummy047 r d) ≠ (nb093AlphaDummy139 r d) := by
  unfold nb093AlphaDummy139
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0139 r d) 1)

theorem nb093_alphaDummy_136_ne_143 (A : Class) :
    (nb093AlphaDummy136 A) ≠ (nb093AlphaDummy143 A) := by
  unfold nb093AlphaDummy143
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0142 A) 1)

theorem nb093_alphaDummy_138_ne_146 (r d : Var) :
    (nb093AlphaDummy138 r d) ≠ (nb093AlphaDummy146 r d) := by
  unfold nb093AlphaDummy146
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0143 r d) 1)

theorem nb093_alphaDummy_136_ne_142 (A : Class) :
    (nb093AlphaDummy136 A) ≠ (nb093AlphaDummy142 A) := by
  unfold nb093AlphaDummy142
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0142 A) 0)

theorem nb093_alphaDummy_138_ne_145 (r d : Var) :
    (nb093AlphaDummy138 r d) ≠ (nb093AlphaDummy145 r d) := by
  unfold nb093AlphaDummy145
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0143 r d) 0)

theorem nb093_alphaDummy_136_ne_140 (A : Class) :
    (nb093AlphaDummy136 A) ≠ (nb093AlphaDummy140 A) := by
  unfold nb093AlphaDummy140
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0140 A) 0)

theorem nb093_alphaDummy_138_ne_141 (r d : Var) :
    (nb093AlphaDummy138 r d) ≠ (nb093AlphaDummy141 r d) := by
  unfold nb093AlphaDummy141
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0141 r d) 0)

theorem nb093_alphaDummy_143_ne_150 (A : Class) :
    (nb093AlphaDummy143 A) ≠ (nb093AlphaDummy150 A) := by
  unfold nb093AlphaDummy150
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0146 A) 0)

theorem nb093_alphaDummy_146_ne_151 (r d : Var) :
    (nb093AlphaDummy146 r d) ≠ (nb093AlphaDummy151 r d) := by
  unfold nb093AlphaDummy151
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0147 r d) 0)

theorem nb093_alphaDummy_143_ne_148 (A : Class) :
    (nb093AlphaDummy143 A) ≠ (nb093AlphaDummy148 A) := by
  unfold nb093AlphaDummy148
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0144 A) 0)

theorem nb093_alphaDummy_146_ne_149 (r d : Var) :
    (nb093AlphaDummy146 r d) ≠ (nb093AlphaDummy149 r d) := by
  unfold nb093AlphaDummy149
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0145 r d) 0)

theorem nb093_alphaDummy_144_ne_150 (A : Class) :
    (nb093AlphaDummy144 A) ≠ (nb093AlphaDummy150 A) := by
  unfold nb093AlphaDummy150
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0150 A) 0)

theorem nb093_alphaDummy_147_ne_151 (r d : Var) :
    (nb093AlphaDummy147 r d) ≠ (nb093AlphaDummy151 r d) := by
  unfold nb093AlphaDummy151
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0151 r d) 0)

theorem nb093_alphaDummy_144_ne_148 (A : Class) :
    (nb093AlphaDummy144 A) ≠ (nb093AlphaDummy148 A) := by
  unfold nb093AlphaDummy148
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0148 A) 0)

theorem nb093_alphaDummy_147_ne_149 (r d : Var) :
    (nb093AlphaDummy147 r d) ≠ (nb093AlphaDummy149 r d) := by
  unfold nb093AlphaDummy149
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0149 r d) 0)

theorem nb093_alphaDummy_143_ne_154 (A : Class) :
    (nb093AlphaDummy143 A) ≠ (nb093AlphaDummy154 A) := by
  unfold nb093AlphaDummy154
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0154 A) 0)

theorem nb093_alphaDummy_146_ne_155 (r d : Var) :
    (nb093AlphaDummy146 r d) ≠ (nb093AlphaDummy155 r d) := by
  unfold nb093AlphaDummy155
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0155 r d) 0)

theorem nb093_alphaDummy_143_ne_152 (A : Class) :
    (nb093AlphaDummy143 A) ≠ (nb093AlphaDummy152 A) := by
  unfold nb093AlphaDummy152
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0152 A) 0)

theorem nb093_alphaDummy_146_ne_153 (r d : Var) :
    (nb093AlphaDummy146 r d) ≠ (nb093AlphaDummy153 r d) := by
  unfold nb093AlphaDummy153
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0153 r d) 0)

theorem nb093_alphaDummy_144_ne_156 (A : Class) :
    (nb093AlphaDummy144 A) ≠ (nb093AlphaDummy156 A) := by
  unfold nb093AlphaDummy156
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0158 A) 0)

theorem nb093_alphaDummy_147_ne_157 (r d : Var) :
    (nb093AlphaDummy147 r d) ≠ (nb093AlphaDummy157 r d) := by
  unfold nb093AlphaDummy157
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0159 r d) 0)

theorem nb093_alphaDummy_144_ne_152 (A : Class) :
    (nb093AlphaDummy144 A) ≠ (nb093AlphaDummy152 A) := by
  unfold nb093AlphaDummy152
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0156 A) 0)

theorem nb093_alphaDummy_147_ne_153 (r d : Var) :
    (nb093AlphaDummy147 r d) ≠ (nb093AlphaDummy153 r d) := by
  unfold nb093AlphaDummy153
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0157 r d) 0)

/-- Checked nominal proof certificate identified upstream as `nb093_split_alpha_0007`. -/
@[expose]
noncomputable def nb093SplitAlpha0007 (A : Class) (r : Var) (d : Var)
    (dv_d_r : d ≠ r) :
    TAlphaWff
      [((nb093AlphaDummy050 A), (nb093AlphaDummy051 r d)),
        ((nb093AlphaDummy048 A), (nb093AlphaDummy049 r d)),
        ((nb093AlphaDummy000 A), d), ((nb093AlphaDummy001 A), r),
        ((nb093AlphaDummy006 A), (nb093AlphaDummy007 r d)),
        ((nb093AlphaDummy004 A), (nb093AlphaDummy005 A r d)),
        ((nb093AlphaDummy002 A), (nb093AlphaDummy003 A r d))]
      (Wff.imp (Wff.classMem (Class.cv (nb093AlphaDummy050 A))
          (Class.cab (nb093AlphaDummy044 A) (synWrex (nb093AlphaDummy045 A)
              (synCdif (Class.cv (nb093AlphaDummy001 A))
                (synCcnv (Class.cv (nb093AlphaDummy001 A))))
              (Wff.classEq (Class.cv (nb093AlphaDummy044 A))
                (synCphi (Class.cv (nb093AlphaDummy045 A))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb093AlphaDummy050 A))
            (Class.cab (nb093AlphaDummy044 A) (synWrex (nb093AlphaDummy045 A)
                (synCdif (Class.cv (nb093AlphaDummy001 A))
                  (synCcnv (Class.cv (nb093AlphaDummy001 A))))
                (Wff.classEq (Class.cv (nb093AlphaDummy044 A))
                  (synCphi (Class.cv (nb093AlphaDummy045 A)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb093AlphaDummy051 r d))
          (Class.cab (nb093AlphaDummy046 r d) (synWrex (nb093AlphaDummy047 r d)
              (synCdif (Class.cv r) (synCcnv (Class.cv r)))
              (Wff.classEq (Class.cv (nb093AlphaDummy046 r d))
                (synCphi (Class.cv (nb093AlphaDummy047 r d))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb093AlphaDummy051 r d))
            (Class.cab (nb093AlphaDummy046 r d) (synWrex (nb093AlphaDummy047 r d)
                (synCdif (Class.cv r) (synCcnv (Class.cv r)))
                (Wff.classEq (Class.cv (nb093AlphaDummy046 r d))
                  (synCphi (Class.cv (nb093AlphaDummy047 r d))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_001_ne_054 A) (nb093_alphaDummy_r_ne_055 r) <|
          TAlphaVar.there (nb093_alphaDummy_001_ne_052 A) (nb093_alphaDummy_r_ne_053 r) <|
          TAlphaVar.there (nb093_alphaDummy_001_ne_045 A) (nb093_alphaDummy_r_ne_047 r d) <|
          TAlphaVar.there (nb093_alphaDummy_001_ne_044 A) (nb093_alphaDummy_r_ne_046 r d) <|
          TAlphaVar.there (nb093_alphaDummy_001_ne_050 A) (nb093_alphaDummy_r_ne_051 r d) <|
          TAlphaVar.there (nb093_alphaDummy_001_ne_048 A) (nb093_alphaDummy_r_ne_049 r d) <|
          TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) (Ne.symm dv_d_r) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb093SplitAlpha0006 A r d dv_d_r)))) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((synCdif (Class.cv (nb093AlphaDummy001 A)) (synCcnv (Class.cv
            (nb093AlphaDummy001 A))))).fv ∪ ((Class.cv (nb093AlphaDummy000 A))).fv) (by decide))
        (freshVar_injective (((synCdif (Class.cv r) (synCcnv (Class.cv r)))).fv ∪ ((Class.cv d)).fv)
            (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb093_alphaDummy_045_ne_136 A) (nb093_alphaDummy_047_ne_138 r d) <|
      TAlphaVar.there (nb093_alphaDummy_045_ne_137 A) (nb093_alphaDummy_047_ne_139 r d) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb093AlphaDummy045 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb093AlphaDummy047 r d))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb093_alphaDummy_136_ne_143 A) (nb093_alphaDummy_138_ne_146 r d) <|
              TAlphaVar.there (nb093_alphaDummy_136_ne_142 A) (nb093_alphaDummy_138_ne_145 r d) <|
              TAlphaVar.there (nb093_alphaDummy_136_ne_140 A) (nb093_alphaDummy_138_ne_141 r d) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb093_alphaDummy_143_ne_150 A)
                        (nb093_alphaDummy_146_ne_151 r d) <| TAlphaVar.there
                        (nb093_alphaDummy_143_ne_148 A) (nb093_alphaDummy_146_ne_149 r d) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb093AlphaDummy136 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb093AlphaDummy138 r d))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb093_alphaDummy_144_ne_150 A)
                    (nb093_alphaDummy_147_ne_151 r d) <| TAlphaVar.there
                    (nb093_alphaDummy_144_ne_148 A) (nb093_alphaDummy_147_ne_149 r d) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb093AlphaDummy136 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb093AlphaDummy138 r d))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb093AlphaDummy136 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb093AlphaDummy138 r d))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb093_alphaDummy_143_ne_154 A) (nb093_alphaDummy_146_ne_155 r d) <|
              TAlphaVar.there (nb093_alphaDummy_143_ne_152 A) (nb093_alphaDummy_146_ne_153 r d) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb093AlphaDummy136 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb093AlphaDummy138 r d))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_144_ne_156 A) (nb093_alphaDummy_147_ne_157 r d) <|
          TAlphaVar.there (nb093_alphaDummy_144_ne_152 A) (nb093_alphaDummy_147_ne_153 r d) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_136_ne_140 A) (nb093_alphaDummy_138_ne_141 r d) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb093_alphaDummy_136_ne_140 A) (nb093_alphaDummy_138_ne_141 r d) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb093_alphaDummy_136_ne_140 A) (nb093_alphaDummy_138_ne_141 r d) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb093_alphaDummy_000_ne_045 (A : Class) :
    (nb093AlphaDummy000 A) ≠ (nb093AlphaDummy045 A) := by
  unfold nb093AlphaDummy045
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0160 A) 1)

theorem nb093_alphaDummy_d_ne_047 (r d : Var) : d ≠ (nb093AlphaDummy047 r d) := by
  unfold nb093AlphaDummy047
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0162 r d) 1)

theorem nb093_alphaDummy_000_ne_044 (A : Class) :
    (nb093AlphaDummy000 A) ≠ (nb093AlphaDummy044 A) := by
  unfold nb093AlphaDummy044
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0160 A) 0)

theorem nb093_alphaDummy_d_ne_046 (r d : Var) : d ≠ (nb093AlphaDummy046 r d) := by
  unfold nb093AlphaDummy046
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0162 r d) 0)

theorem nb093_alphaDummy_000_ne_158 (A : Class) :
    (nb093AlphaDummy000 A) ≠ (nb093AlphaDummy158 A) := by
  unfold nb093AlphaDummy158
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0164 A) 0)

theorem nb093_alphaDummy_d_ne_159 (r d : Var) : d ≠ (nb093AlphaDummy159 r d) := by
  unfold nb093AlphaDummy159
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0165 r d) 0)

theorem nb093_alphaDummy_000_ne_048 (A : Class) :
    (nb093AlphaDummy000 A) ≠ (nb093AlphaDummy048 A) := by
  unfold nb093AlphaDummy048
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0161 A) 0)

theorem nb093_alphaDummy_d_ne_049 (r d : Var) : d ≠ (nb093AlphaDummy049 r d) := by
  unfold nb093AlphaDummy049
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0163 r d) 0)

theorem nb093_alphaDummy_045_ne_162 (A : Class) :
    (nb093AlphaDummy045 A) ≠ (nb093AlphaDummy162 A) := by
  unfold nb093AlphaDummy162
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0168 A) 0)

theorem nb093_alphaDummy_047_ne_163 (r d : Var) :
    (nb093AlphaDummy047 r d) ≠ (nb093AlphaDummy163 r d) := by
  unfold nb093AlphaDummy163
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0169 r d) 0)

theorem nb093_alphaDummy_045_ne_160 (A : Class) :
    (nb093AlphaDummy045 A) ≠ (nb093AlphaDummy160 A) := by
  unfold nb093AlphaDummy160
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0166 A) 0)

theorem nb093_alphaDummy_047_ne_161 (r d : Var) :
    (nb093AlphaDummy047 r d) ≠ (nb093AlphaDummy161 r d) := by
  unfold nb093AlphaDummy161
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0167 r d) 0)

/-- Checked nominal proof certificate identified upstream as `nb093_split_alpha_0008`. -/
@[expose]
noncomputable def nb093SplitAlpha0008 (A : Class) (r : Var) (d : Var) :
    TAlphaWff
      [((nb093AlphaDummy045 A), (nb093AlphaDummy047 r d)),
        ((nb093AlphaDummy044 A), (nb093AlphaDummy046 r d)),
        ((nb093AlphaDummy158 A), (nb093AlphaDummy159 r d)),
        ((nb093AlphaDummy048 A), (nb093AlphaDummy049 r d)),
        ((nb093AlphaDummy000 A), d), ((nb093AlphaDummy001 A), r),
        ((nb093AlphaDummy006 A), (nb093AlphaDummy007 r d)),
        ((nb093AlphaDummy004 A), (nb093AlphaDummy005 A r d)),
        ((nb093AlphaDummy002 A), (nb093AlphaDummy003 A r d))]
      (Wff.imp (Wff.classMem (Class.cv (nb093AlphaDummy045 A))
          (Class.cv (nb093AlphaDummy000 A))) (Wff.neg
          (Wff.classEq (Class.cv (nb093AlphaDummy044 A))
            (synCun (synCphi (Class.cv (nb093AlphaDummy045 A))) (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb093AlphaDummy047 r d)) (Class.cv d)) (Wff.neg
          (Wff.classEq (Class.cv (nb093AlphaDummy046 r d))
            (synCun (synCphi (Class.cv (nb093AlphaDummy047 r d)))
              (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb093_alphaDummy_000_ne_045 A) (nb093_alphaDummy_d_ne_047 r d) <|
      TAlphaVar.there (nb093_alphaDummy_000_ne_044 A) (nb093_alphaDummy_d_ne_046 r d) <|
      TAlphaVar.there (nb093_alphaDummy_000_ne_158 A) (nb093_alphaDummy_d_ne_159 r d) <|
      TAlphaVar.there (nb093_alphaDummy_000_ne_048 A) (nb093_alphaDummy_d_ne_049 r d) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((synCdif (Class.cv (nb093AlphaDummy001 A)) (synCcnv (Class.cv
            (nb093AlphaDummy001 A))))).fv ∪ ((Class.cv (nb093AlphaDummy000 A))).fv) (by decide))
        (freshVar_injective (((synCdif (Class.cv r) (synCcnv (Class.cv r)))).fv ∪ ((Class.cv d)).fv)
            (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_045_ne_136 A) (nb093_alphaDummy_047_ne_138 r d) <|
          TAlphaVar.there (nb093_alphaDummy_045_ne_137 A) (nb093_alphaDummy_047_ne_139 r d) <|
          TAlphaVar.there (nb093_alphaDummy_045_ne_162 A) (nb093_alphaDummy_047_ne_163 r d) <|
          TAlphaVar.there (nb093_alphaDummy_045_ne_160 A) (nb093_alphaDummy_047_ne_161 r d) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb093AlphaDummy045 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb093AlphaDummy047 r d))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb093_alphaDummy_136_ne_143 A)
                    (nb093_alphaDummy_138_ne_146 r d) <| TAlphaVar.there
                    (nb093_alphaDummy_136_ne_142 A) (nb093_alphaDummy_138_ne_145 r d) <|
                  TAlphaVar.there (nb093_alphaDummy_136_ne_140 A)
                    (nb093_alphaDummy_138_ne_141 r d) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there (nb093_alphaDummy_143_ne_150 A)
                            (nb093_alphaDummy_146_ne_151 r d) <| TAlphaVar.there
                            (nb093_alphaDummy_143_ne_148 A) (nb093_alphaDummy_146_ne_149 r d) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb093AlphaDummy136 A))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb093AlphaDummy138 r d))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb093_alphaDummy_144_ne_150 A)
                        (nb093_alphaDummy_147_ne_151 r d) <| TAlphaVar.there
                        (nb093_alphaDummy_144_ne_148 A) (nb093_alphaDummy_147_ne_149 r d) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb093AlphaDummy136 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb093AlphaDummy138 r d))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb093AlphaDummy136 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb093AlphaDummy138 r d))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb093_alphaDummy_143_ne_154 A)
                    (nb093_alphaDummy_146_ne_155 r d) <| TAlphaVar.there
                    (nb093_alphaDummy_143_ne_152 A) (nb093_alphaDummy_146_ne_153 r d) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb093AlphaDummy136 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb093AlphaDummy138 r d))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb093_alphaDummy_144_ne_156 A) (nb093_alphaDummy_147_ne_157 r d) <|
              TAlphaVar.there (nb093_alphaDummy_144_ne_152 A) (nb093_alphaDummy_147_ne_153 r d) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there (nb093_alphaDummy_136_ne_140 A) (nb093_alphaDummy_138_ne_141 r d) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_136_ne_140 A) (nb093_alphaDummy_138_ne_141 r d) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_136_ne_140 A) (nb093_alphaDummy_138_ne_141 r d) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb093_wpp_notmem_0422 (A : Class) :
    (nb093AlphaDummy000 A) ∉ ((synCfound)).fv := by
  simpa only [nb093AlphaDummy000, fv_syn_cfound] using (nb093_compact_fv_empty_0020 A)

theorem nb093_wpp_notmem_0423 (d : Var) : d ∉ ((synCfound)).fv := by
  simpa only [fv_syn_cfound] using (nb093_compact_fv_empty_0021 d)

theorem nb093_wpp_notmem_0424 (A : Class) :
    (nb093AlphaDummy001 A) ∉ ((synCfound)).fv := by
  simpa only [nb093AlphaDummy001, fv_syn_cfound] using (nb093_compact_fv_empty_0022 A)

theorem nb093_wpp_notmem_0425 (r : Var) : r ∉ ((synCfound)).fv := by
  simpa only [fv_syn_cfound] using (nb093_compact_fv_empty_0023 r)

theorem nb093_wpp_notmem_0426 (A : Class) :
    (nb093AlphaDummy006 A) ∉ ((synCfound)).fv := by
  simpa only [nb093AlphaDummy006, fv_syn_cfound] using (nb093_compact_fv_empty_0024 A)

theorem nb093_wpp_notmem_0427 (r : Var) (d : Var) :
    (nb093AlphaDummy007 r d) ∉ ((synCfound)).fv := by
  simpa only [nb093AlphaDummy007, fv_syn_cfound] using
    (nb093_compact_fv_empty_0025 r d)

theorem nb093_wpp_notmem_0428 (A : Class) :
    (nb093AlphaDummy004 A) ∉ ((synCfound)).fv := by
  simpa only [nb093AlphaDummy004, fv_syn_cfound] using (nb093_compact_fv_empty_0026 A)

theorem nb093_wpp_notmem_0429 (A : Class) (r : Var) (d : Var) :
    (nb093AlphaDummy005 A r d) ∉ ((synCfound)).fv := by
  simpa only [nb093AlphaDummy005, fv_syn_cfound] using
    (nb093_compact_fv_empty_0027 A r d)

theorem nb093_wpp_notmem_0430 (A : Class) :
    (nb093AlphaDummy002 A) ∉ ((synCfound)).fv := by
  simpa only [nb093AlphaDummy002, fv_syn_cfound] using (nb093_compact_fv_empty_0028 A)

theorem nb093_wpp_notmem_0431 (A : Class) (r : Var) (d : Var) :
    (nb093AlphaDummy003 A r d) ∉ ((synCfound)).fv := by
  simpa only [nb093AlphaDummy003, fv_syn_cfound] using
    (nb093_compact_fv_empty_0029 A r d)

theorem nb093_compact_envfresh_0029 (A : Class) (r : Var) (d : Var) :
    TEnvFresh
      [((nb093AlphaDummy000 A), d), ((nb093AlphaDummy001 A), r),
        ((nb093AlphaDummy006 A), (nb093AlphaDummy007 r d)),
        ((nb093AlphaDummy004 A), (nb093AlphaDummy005 A r d)),
        ((nb093AlphaDummy002 A), (nb093AlphaDummy003 A r d))]
      ((synCfound)).fv :=
  by
  exact
    (TEnvFresh.consFresh (nb093AlphaDummy000 A) d (nb093_wpp_notmem_0422 A)
      (nb093_wpp_notmem_0423 d)
      (TEnvFresh.consFresh (nb093AlphaDummy001 A) r (nb093_wpp_notmem_0424 A)
        (nb093_wpp_notmem_0425 r)
        (TEnvFresh.consFresh (nb093AlphaDummy006 A) (nb093AlphaDummy007 r d)
          (nb093_wpp_notmem_0426 A) (nb093_wpp_notmem_0427 r d)
          (TEnvFresh.consFresh (nb093AlphaDummy004 A) (nb093AlphaDummy005 A r d)
            (nb093_wpp_notmem_0428 A) (nb093_wpp_notmem_0429 A r d)
            (TEnvFresh.consFresh (nb093AlphaDummy002 A) (nb093AlphaDummy003 A r d)
              (nb093_wpp_notmem_0430 A) (nb093_wpp_notmem_0431 A r d)
              (TEnvFresh.nil ((synCfound)).fv))))))


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
