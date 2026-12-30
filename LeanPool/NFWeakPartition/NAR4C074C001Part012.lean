/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C074C001Block003

/-! NF weak partition development: NAR4C074C001Part012. -/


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

theorem nb074_alphaDummy_124_ne_157 : nb074AlphaDummy124 ≠ nb074AlphaDummy157 := by
  unfold nb074AlphaDummy157
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0160 0)

theorem nb074_alphaDummy_126_ne_158 (x : Var) :
    (nb074AlphaDummy126 x) ≠ (nb074AlphaDummy158 x) := by
  unfold nb074AlphaDummy158
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0161 x) 0)

theorem nb074_alphaDummy_124_ne_155 : nb074AlphaDummy124 ≠ nb074AlphaDummy155 := by
  unfold nb074AlphaDummy155
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0158 0)

theorem nb074_alphaDummy_126_ne_156 (x : Var) :
    (nb074AlphaDummy126 x) ≠ (nb074AlphaDummy156 x) := by
  unfold nb074AlphaDummy156
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0159 x) 0)

/-- Checked nominal proof certificate identified upstream as `nb074_split_alpha_0008`. -/
@[expose]
noncomputable def nb074SplitAlpha0008 (x : Var) :
    TAlphaWff
      [((nb074AlphaDummy155), (nb074AlphaDummy156 x)),
        ((nb074AlphaDummy124), (nb074AlphaDummy126 x)),
        ((nb074AlphaDummy123), (nb074AlphaDummy125 x)),
        ((nb074AlphaDummy153), (nb074AlphaDummy154 x)),
        ((nb074AlphaDummy127), (nb074AlphaDummy128 x)),
        ((nb074AlphaDummy082), (nb074AlphaDummy084 x)),
        ((nb074AlphaDummy081), (nb074AlphaDummy083 x)),
        ((nb074AlphaDummy085), (nb074AlphaDummy086 x)),
        ((nb074AlphaDummy042), (nb074AlphaDummy044 x)),
        ((nb074AlphaDummy041), (nb074AlphaDummy043 x)),
        ((nb074AlphaDummy001), (nb074AlphaDummy002 x)),
        ((nb074AlphaDummy000), x),
        ((nb074AlphaDummy003), (nb074AlphaDummy004 x))]
      (Wff.imp (Wff.classMem (Class.cv (nb074AlphaDummy155))
          (synCcompl (synCphi (Class.cv (nb074AlphaDummy124))))) (Wff.neg
          (Wff.classMem (Class.cv (nb074AlphaDummy155)) (synCcompl (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb074AlphaDummy156 x))
          (synCcompl (synCphi (Class.cv (nb074AlphaDummy126 x))))) (Wff.neg
          (Wff.classMem (Class.cv (nb074AlphaDummy156 x))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb074_alphaDummy_124_ne_131 (nb074_alphaDummy_126_ne_133 x) <|
          TAlphaVar.there nb074_alphaDummy_124_ne_132 (nb074_alphaDummy_126_ne_134 x) <|
          TAlphaVar.there nb074_alphaDummy_124_ne_157 (nb074_alphaDummy_126_ne_158 x) <|
          TAlphaVar.there nb074_alphaDummy_124_ne_155 (nb074_alphaDummy_126_ne_156 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb074AlphaDummy124))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb074AlphaDummy126 x))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb074_alphaDummy_131_ne_138 (nb074_alphaDummy_133_ne_141 x) <|
                  TAlphaVar.there nb074_alphaDummy_131_ne_137 (nb074_alphaDummy_133_ne_140 x) <|
                  TAlphaVar.there nb074_alphaDummy_131_ne_135 (nb074_alphaDummy_133_ne_136 x) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb074_alphaDummy_138_ne_145
                            (nb074_alphaDummy_141_ne_146 x) <| TAlphaVar.there
                            nb074_alphaDummy_138_ne_143 (nb074_alphaDummy_141_ne_144 x) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb074AlphaDummy131))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb074AlphaDummy133 x))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb074_alphaDummy_139_ne_145 (nb074_alphaDummy_142_ne_146 x) <|
                      TAlphaVar.there nb074_alphaDummy_139_ne_143 (nb074_alphaDummy_142_ne_144 x) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb074AlphaDummy131))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb074AlphaDummy133 x))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb074AlphaDummy131))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb074AlphaDummy133 x))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb074_alphaDummy_138_ne_149 (nb074_alphaDummy_141_ne_150 x) <|
                  TAlphaVar.there nb074_alphaDummy_138_ne_147 (nb074_alphaDummy_141_ne_148 x) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb074AlphaDummy131))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb074AlphaDummy133 x))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb074_alphaDummy_139_ne_151 (nb074_alphaDummy_142_ne_152 x) <|
              TAlphaVar.there nb074_alphaDummy_139_ne_147 (nb074_alphaDummy_142_ne_148 x) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb074_alphaDummy_131_ne_135 (nb074_alphaDummy_133_ne_136 x) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb074_alphaDummy_131_ne_135 (nb074_alphaDummy_133_ne_136 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb074_alphaDummy_131_ne_135 (nb074_alphaDummy_133_ne_136 x) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb074_alphaDummy_082_ne_085 : nb074AlphaDummy082 ≠ nb074AlphaDummy085 := by
  unfold nb074AlphaDummy085
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0084 0)

theorem nb074_alphaDummy_084_ne_086 (x : Var) :
    (nb074AlphaDummy084 x) ≠ (nb074AlphaDummy086 x) := by
  unfold nb074AlphaDummy086
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0085 x) 0)

theorem nb074_alphaDummy_081_ne_085 : nb074AlphaDummy081 ≠ nb074AlphaDummy085 := by
  unfold nb074AlphaDummy085
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0082 0)

theorem nb074_alphaDummy_083_ne_086 (x : Var) :
    (nb074AlphaDummy083 x) ≠ (nb074AlphaDummy086 x) := by
  unfold nb074AlphaDummy086
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0083 x) 0)

theorem nb074_alphaDummy_082_ne_088 : nb074AlphaDummy082 ≠ nb074AlphaDummy088 := by
  unfold nb074AlphaDummy088
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0114 1)

theorem nb074_alphaDummy_084_ne_090 (x : Var) :
    (nb074AlphaDummy084 x) ≠ (nb074AlphaDummy090 x) := by
  unfold nb074AlphaDummy090
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0116 x) 1)

theorem nb074_alphaDummy_082_ne_087 : nb074AlphaDummy082 ≠ nb074AlphaDummy087 := by
  unfold nb074AlphaDummy087
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0114 0)

theorem nb074_alphaDummy_084_ne_089 (x : Var) :
    (nb074AlphaDummy084 x) ≠ (nb074AlphaDummy089 x) := by
  unfold nb074AlphaDummy089
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0116 x) 0)

theorem nb074_alphaDummy_082_ne_117 : nb074AlphaDummy082 ≠ nb074AlphaDummy117 := by
  unfold nb074AlphaDummy117
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0118 0)

theorem nb074_alphaDummy_084_ne_118 (x : Var) :
    (nb074AlphaDummy084 x) ≠ (nb074AlphaDummy118 x) := by
  unfold nb074AlphaDummy118
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0119 x) 0)

theorem nb074_alphaDummy_082_ne_091 : nb074AlphaDummy082 ≠ nb074AlphaDummy091 := by
  unfold nb074AlphaDummy091
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0115 0)

theorem nb074_alphaDummy_084_ne_092 (x : Var) :
    (nb074AlphaDummy084 x) ≠ (nb074AlphaDummy092 x) := by
  unfold nb074AlphaDummy092
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0117 x) 0)

theorem nb074_alphaDummy_081_ne_124 : nb074AlphaDummy081 ≠ nb074AlphaDummy124 := by
  unfold nb074AlphaDummy124
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0152 1)

theorem nb074_alphaDummy_083_ne_126 (x : Var) :
    (nb074AlphaDummy083 x) ≠ (nb074AlphaDummy126 x) := by
  unfold nb074AlphaDummy126
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0154 x) 1)

theorem nb074_alphaDummy_081_ne_123 : nb074AlphaDummy081 ≠ nb074AlphaDummy123 := by
  unfold nb074AlphaDummy123
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0152 0)

theorem nb074_alphaDummy_083_ne_125 (x : Var) :
    (nb074AlphaDummy083 x) ≠ (nb074AlphaDummy125 x) := by
  unfold nb074AlphaDummy125
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0154 x) 0)

theorem nb074_alphaDummy_081_ne_153 : nb074AlphaDummy081 ≠ nb074AlphaDummy153 := by
  unfold nb074AlphaDummy153
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0156 0)

theorem nb074_alphaDummy_083_ne_154 (x : Var) :
    (nb074AlphaDummy083 x) ≠ (nb074AlphaDummy154 x) := by
  unfold nb074AlphaDummy154
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0157 x) 0)

theorem nb074_alphaDummy_081_ne_127 : nb074AlphaDummy081 ≠ nb074AlphaDummy127 := by
  unfold nb074AlphaDummy127
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0153 0)

theorem nb074_alphaDummy_083_ne_128 (x : Var) :
    (nb074AlphaDummy083 x) ≠ (nb074AlphaDummy128 x) := by
  unfold nb074AlphaDummy128
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0155 x) 0)

theorem nb074_alphaDummy_000_ne_082 : nb074AlphaDummy000 ≠ nb074AlphaDummy082 := by
  unfold nb074AlphaDummy082
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0166 1)

theorem nb074_alphaDummy_x_ne_084 (x : Var) : x ≠ (nb074AlphaDummy084 x) := by
  unfold nb074AlphaDummy084
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0167 x) 1)

theorem nb074_alphaDummy_000_ne_081 : nb074AlphaDummy000 ≠ nb074AlphaDummy081 := by
  unfold nb074AlphaDummy081
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0166 0)

theorem nb074_alphaDummy_x_ne_083 (x : Var) : x ≠ (nb074AlphaDummy083 x) := by
  unfold nb074AlphaDummy083
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0167 x) 0)

theorem nb074_alphaDummy_000_ne_085 : nb074AlphaDummy000 ≠ nb074AlphaDummy085 := by
  unfold nb074AlphaDummy085
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0164 0)

theorem nb074_alphaDummy_x_ne_086 (x : Var) : x ≠ (nb074AlphaDummy086 x) := by
  unfold nb074AlphaDummy086
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0165 x) 0)

theorem nb074_alphaDummy_000_ne_042 : nb074AlphaDummy000 ≠ nb074AlphaDummy042 := by
  unfold nb074AlphaDummy042
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0162 1)

theorem nb074_alphaDummy_x_ne_044 (x : Var) : x ≠ (nb074AlphaDummy044 x) := by
  unfold nb074AlphaDummy044
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0163 x) 1)

theorem nb074_alphaDummy_000_ne_041 : nb074AlphaDummy000 ≠ nb074AlphaDummy041 := by
  unfold nb074AlphaDummy041
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0162 0)

theorem nb074_alphaDummy_x_ne_043 (x : Var) : x ≠ (nb074AlphaDummy043 x) := by
  unfold nb074AlphaDummy043
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0163 x) 0)

/-- Checked nominal proof certificate identified upstream as `nominal_df_domfn`. -/
@[expose]
noncomputable def nominalDfDomfn (x : Var) :
    Nominal.NPrf (.classEq (synCdomfn) (synCmpt x (synCvv) (synCdm (.cv x)))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <|
    TAlphaWff.conj (nb074SplitAlpha0002 x) <| TAlphaWff.conj
      (TAlphaWff.classMem
          (TAlphaClass.cv <|
            TAlphaVar.there nb074_alphaDummy_000_ne_001 (nb074_alphaDummy_x_ne_002 x) <|
            TAlphaVar.here _ _ _) <|
        TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <|
    TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.ex <|
    TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
        TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <|
    TAlphaWff.classMem (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb074SplitAlpha0004 x)))) <|
    TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
      (TAlphaWff.classEq
          (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb074_alphaDummy_082_ne_085)
              (Ne.symm (nb074_alphaDummy_084_ne_086 x)) <| TAlphaVar.there
              (Ne.symm nb074_alphaDummy_081_ne_085) (Ne.symm (nb074_alphaDummy_083_ne_086 x)) <|
            TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.neg (TAlphaWff.neg (nb074SplitAlpha0005 x))) <|
        TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.neg <| TAlphaWff.conjSelf <|
        TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.ex <| TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
            TAlphaVar.there nb074_alphaDummy_082_ne_088 (nb074_alphaDummy_084_ne_090 x) <|
            TAlphaVar.there nb074_alphaDummy_082_ne_087 (nb074_alphaDummy_084_ne_089 x) <|
            TAlphaVar.there nb074_alphaDummy_082_ne_117 (nb074_alphaDummy_084_ne_118 x) <|
            TAlphaVar.there nb074_alphaDummy_082_ne_091 (nb074_alphaDummy_084_ne_092 x) <|
            TAlphaVar.here _ _ _) <| TAlphaWff.classEq
          (TAlphaClass.cv <| TAlphaVar.there
              (freshVar_injective (((Class.cv (nb074AlphaDummy081))).fv ∪ ((Class.cv
                  (nb074AlphaDummy082))).fv) (by decide))
              (freshVar_injective (((Class.cv (nb074AlphaDummy083 x))).fv ∪ ((Class.cv
                  (nb074AlphaDummy084 x))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
        TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb074SplitAlpha0006 x)))) <|
    TAlphaWff.classMem
      (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.neg (TAlphaWff.neg (nb074SplitAlpha0007 x))) <|
        TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.neg <| TAlphaWff.conjSelf <|
        TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.ex <| TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
            TAlphaVar.there nb074_alphaDummy_081_ne_124 (nb074_alphaDummy_083_ne_126 x) <|
            TAlphaVar.there nb074_alphaDummy_081_ne_123 (nb074_alphaDummy_083_ne_125 x) <|
            TAlphaVar.there nb074_alphaDummy_081_ne_153 (nb074_alphaDummy_083_ne_154 x) <|
            TAlphaVar.there nb074_alphaDummy_081_ne_127 (nb074_alphaDummy_083_ne_128 x) <|
            TAlphaVar.there (freshVar_injective (((Class.cv (nb074AlphaDummy000))).fv) (by decide))
              (freshVar_injective (((Class.cv x)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
        TAlphaWff.classEq
          (TAlphaClass.cv <| TAlphaVar.there
              (freshVar_injective (((Class.cv (nb074AlphaDummy082))).fv ∪ ((Class.cv
                  (nb074AlphaDummy081))).fv) (by decide))
              (freshVar_injective (((Class.cv (nb074AlphaDummy084 x))).fv ∪ ((Class.cv
                  (nb074AlphaDummy083 x))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
        TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb074SplitAlpha0008 x)))) <|
    TAlphaClass.cv <| TAlphaVar.there nb074_alphaDummy_000_ne_082 (nb074_alphaDummy_x_ne_084 x) <|
    TAlphaVar.there nb074_alphaDummy_000_ne_081 (nb074_alphaDummy_x_ne_083 x) <|
    TAlphaVar.there nb074_alphaDummy_000_ne_085 (nb074_alphaDummy_x_ne_086 x) <|
    TAlphaVar.there nb074_alphaDummy_000_ne_042 (nb074_alphaDummy_x_ne_044 x) <|
    TAlphaVar.there nb074_alphaDummy_000_ne_041 (nb074_alphaDummy_x_ne_043 x) <|
    TAlphaVar.there nb074_alphaDummy_000_ne_001 (nb074_alphaDummy_x_ne_002 x) (TAlphaVar.here _ _ _)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
