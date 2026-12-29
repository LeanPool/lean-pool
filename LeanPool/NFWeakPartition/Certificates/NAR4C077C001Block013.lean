/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C077C001Block012

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C077C001Part037`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0023`. -/
@[expose]
noncomputable def nb077SplitAlpha0023 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
      [((nb077AlphaDummy137 F I), (nb077AlphaDummy138 x)),
        ((nb077AlphaDummy135 F I), (nb077AlphaDummy136 x)),
        ((nb077AlphaDummy104 F I), (nb077AlphaDummy106 x)),
        ((nb077AlphaDummy103 F I), (nb077AlphaDummy105 x)),
        ((nb077AlphaDummy133 F I), (nb077AlphaDummy134 x)),
        ((nb077AlphaDummy107 F I), (nb077AlphaDummy108 x)),
        ((nb077AlphaDummy061 F I), (nb077AlphaDummy064 x)),
        ((nb077AlphaDummy060 F I), (nb077AlphaDummy063 x)),
        ((nb077AlphaDummy059 F I), (nb077AlphaDummy062 x)),
        ((nb077AlphaDummy065 F I), (nb077AlphaDummy066 x)),
        ((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
        ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy137 F I))
          (synCphi (Class.cv (nb077AlphaDummy104 F I)))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy137 F I))
            (synCphi (Class.cv (nb077AlphaDummy104 F I))))))
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy138 x))
          (synCphi (Class.cv (nb077AlphaDummy106 x)))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy138 x))
            (synCphi (Class.cv (nb077AlphaDummy106 x)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_104_ne_111 F I) (nb077_alphaDummy_106_ne_113 x) <|
      TAlphaVar.there (nb077_alphaDummy_104_ne_112 F I) (nb077_alphaDummy_106_ne_114 x) <|
      TAlphaVar.there (nb077_alphaDummy_104_ne_137 F I) (nb077_alphaDummy_106_ne_138 x) <|
      TAlphaVar.there (nb077_alphaDummy_104_ne_135 F I) (nb077_alphaDummy_106_ne_136 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy104 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy106 x))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_111_ne_118 F I) (nb077_alphaDummy_113_ne_121 x) <|
              TAlphaVar.there (nb077_alphaDummy_111_ne_117 F I) (nb077_alphaDummy_113_ne_120 x) <|
              TAlphaVar.there (nb077_alphaDummy_111_ne_115 F I) (nb077_alphaDummy_113_ne_116 x) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb077_alphaDummy_118_ne_125 F I)
                        (nb077_alphaDummy_121_ne_126 x) <| TAlphaVar.there
                        (nb077_alphaDummy_118_ne_123 F I) (nb077_alphaDummy_121_ne_124 x) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb077AlphaDummy111 F I))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb077AlphaDummy113 x))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb077_alphaDummy_119_ne_125 F I)
                    (nb077_alphaDummy_122_ne_126 x) <| TAlphaVar.there
                    (nb077_alphaDummy_119_ne_123 F I) (nb077_alphaDummy_122_ne_124 x) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy111 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy113 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy111 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy113 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_118_ne_129 F I) (nb077_alphaDummy_121_ne_130 x) <|
              TAlphaVar.there (nb077_alphaDummy_118_ne_127 F I) (nb077_alphaDummy_121_ne_128 x) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy111 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy113 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_119_ne_131 F I) (nb077_alphaDummy_122_ne_132 x) <|
          TAlphaVar.there (nb077_alphaDummy_119_ne_127 F I) (nb077_alphaDummy_122_ne_128 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_111_ne_115 F I) (nb077_alphaDummy_113_ne_116 x) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_111_ne_115 F I) (nb077_alphaDummy_113_ne_116 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_111_ne_115 F I) (nb077_alphaDummy_113_ne_116 x) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C077C001Part038`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0024`. -/
@[expose]
noncomputable def nb077SplitAlpha0024 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
      [((nb077AlphaDummy153 F I), (nb077AlphaDummy154 x)),
        ((nb077AlphaDummy151 F I), (nb077AlphaDummy152 x)),
        ((nb077AlphaDummy140 F I), (nb077AlphaDummy143 x)),
        ((nb077AlphaDummy139 F I), (nb077AlphaDummy142 x)),
        ((nb077AlphaDummy145 F I), (nb077AlphaDummy146 x)),
        ((nb077AlphaDummy061 F I), (nb077AlphaDummy064 x)),
        ((nb077AlphaDummy060 F I), (nb077AlphaDummy063 x)),
        ((nb077AlphaDummy059 F I), (nb077AlphaDummy062 x)),
        ((nb077AlphaDummy065 F I), (nb077AlphaDummy066 x)),
        ((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
        ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy153 F I))
          (Class.cab (nb077AlphaDummy147 F I)
            (synWrex (nb077AlphaDummy148 F I) (Class.cv (nb077AlphaDummy139 F I))
              (Wff.classEq (Class.cv (nb077AlphaDummy147 F I))
                (synCphi (Class.cv (nb077AlphaDummy148 F I))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy153 F I))
            (Class.cab (nb077AlphaDummy147 F I)
              (synWrex (nb077AlphaDummy148 F I) (Class.cv (nb077AlphaDummy139 F I))
                (Wff.classEq (Class.cv (nb077AlphaDummy147 F I))
                  (synCphi (Class.cv (nb077AlphaDummy148 F I)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy154 x))
          (Class.cab (nb077AlphaDummy149 x)
            (synWrex (nb077AlphaDummy150 x) (Class.cv (nb077AlphaDummy142 x))
              (Wff.classEq (Class.cv (nb077AlphaDummy149 x))
                (synCphi (Class.cv (nb077AlphaDummy150 x))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy154 x))
            (Class.cab (nb077AlphaDummy149 x)
              (synWrex (nb077AlphaDummy150 x) (Class.cv (nb077AlphaDummy142 x))
                (Wff.classEq (Class.cv (nb077AlphaDummy149 x))
                  (synCphi (Class.cv (nb077AlphaDummy150 x))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_139_ne_148 F I) (nb077_alphaDummy_142_ne_150 x) <|
      TAlphaVar.there (nb077_alphaDummy_139_ne_147 F I) (nb077_alphaDummy_142_ne_149 x) <|
      TAlphaVar.there (nb077_alphaDummy_139_ne_153 F I) (nb077_alphaDummy_142_ne_154 x) <|
      TAlphaVar.there (nb077_alphaDummy_139_ne_151 F I) (nb077_alphaDummy_142_ne_152 x) <|
      TAlphaVar.there
        (freshVar_injective (((synCmpt (nb077AlphaDummy000 F I) (synCvv) (synCplc (Class.cv
            (nb077AlphaDummy000 F I)) (synC1c)))).fv ∪ ((synC1st)).fv) (by decide))
        (freshVar_injective (((synCmpt x (synCvv) (synCplc (Class.cv x) (synC1c)))).fv ∪
            ((synC1st)).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy139 F I))).fv ∪ ((Class.cv
            (nb077AlphaDummy140 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy142 x))).fv ∪ ((Class.cv (nb077AlphaDummy143
            x))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_148_ne_155 F I) (nb077_alphaDummy_150_ne_157 x) <|
      TAlphaVar.there (nb077_alphaDummy_148_ne_156 F I) (nb077_alphaDummy_150_ne_158 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy148 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy150 x))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_155_ne_162 F I) (nb077_alphaDummy_157_ne_165 x) <|
              TAlphaVar.there (nb077_alphaDummy_155_ne_161 F I) (nb077_alphaDummy_157_ne_164 x) <|
              TAlphaVar.there (nb077_alphaDummy_155_ne_159 F I) (nb077_alphaDummy_157_ne_160 x) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb077_alphaDummy_162_ne_169 F I)
                        (nb077_alphaDummy_165_ne_170 x) <| TAlphaVar.there
                        (nb077_alphaDummy_162_ne_167 F I) (nb077_alphaDummy_165_ne_168 x) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb077AlphaDummy155 F I))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb077AlphaDummy157 x))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb077_alphaDummy_163_ne_169 F I)
                    (nb077_alphaDummy_166_ne_170 x) <| TAlphaVar.there
                    (nb077_alphaDummy_163_ne_167 F I) (nb077_alphaDummy_166_ne_168 x) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy155 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy157 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy155 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy157 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_162_ne_173 F I) (nb077_alphaDummy_165_ne_174 x) <|
              TAlphaVar.there (nb077_alphaDummy_162_ne_171 F I) (nb077_alphaDummy_165_ne_172 x) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy155 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy157 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_163_ne_175 F I) (nb077_alphaDummy_166_ne_176 x) <|
          TAlphaVar.there (nb077_alphaDummy_163_ne_171 F I) (nb077_alphaDummy_166_ne_172 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_155_ne_159 F I) (nb077_alphaDummy_157_ne_160 x) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_155_ne_159 F I) (nb077_alphaDummy_157_ne_160 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_155_ne_159 F I) (nb077_alphaDummy_157_ne_160 x) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C077C001Part039`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0025`. -/
@[expose]
noncomputable def nb077SplitAlpha0025 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
      [((nb077AlphaDummy181 F I), (nb077AlphaDummy182 x)),
        ((nb077AlphaDummy179 F I), (nb077AlphaDummy180 x)),
        ((nb077AlphaDummy148 F I), (nb077AlphaDummy150 x)),
        ((nb077AlphaDummy147 F I), (nb077AlphaDummy149 x)),
        ((nb077AlphaDummy177 F I), (nb077AlphaDummy178 x)),
        ((nb077AlphaDummy151 F I), (nb077AlphaDummy152 x)),
        ((nb077AlphaDummy140 F I), (nb077AlphaDummy143 x)),
        ((nb077AlphaDummy139 F I), (nb077AlphaDummy142 x)),
        ((nb077AlphaDummy145 F I), (nb077AlphaDummy146 x)),
        ((nb077AlphaDummy061 F I), (nb077AlphaDummy064 x)),
        ((nb077AlphaDummy060 F I), (nb077AlphaDummy063 x)),
        ((nb077AlphaDummy059 F I), (nb077AlphaDummy062 x)),
        ((nb077AlphaDummy065 F I), (nb077AlphaDummy066 x)),
        ((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
        ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy181 F I))
          (synCphi (Class.cv (nb077AlphaDummy148 F I)))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy181 F I))
            (synCphi (Class.cv (nb077AlphaDummy148 F I))))))
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy182 x))
          (synCphi (Class.cv (nb077AlphaDummy150 x)))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy182 x))
            (synCphi (Class.cv (nb077AlphaDummy150 x)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_148_ne_155 F I) (nb077_alphaDummy_150_ne_157 x) <|
      TAlphaVar.there (nb077_alphaDummy_148_ne_156 F I) (nb077_alphaDummy_150_ne_158 x) <|
      TAlphaVar.there (nb077_alphaDummy_148_ne_181 F I) (nb077_alphaDummy_150_ne_182 x) <|
      TAlphaVar.there (nb077_alphaDummy_148_ne_179 F I) (nb077_alphaDummy_150_ne_180 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy148 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy150 x))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_155_ne_162 F I) (nb077_alphaDummy_157_ne_165 x) <|
              TAlphaVar.there (nb077_alphaDummy_155_ne_161 F I) (nb077_alphaDummy_157_ne_164 x) <|
              TAlphaVar.there (nb077_alphaDummy_155_ne_159 F I) (nb077_alphaDummy_157_ne_160 x) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb077_alphaDummy_162_ne_169 F I)
                        (nb077_alphaDummy_165_ne_170 x) <| TAlphaVar.there
                        (nb077_alphaDummy_162_ne_167 F I) (nb077_alphaDummy_165_ne_168 x) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb077AlphaDummy155 F I))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb077AlphaDummy157 x))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb077_alphaDummy_163_ne_169 F I)
                    (nb077_alphaDummy_166_ne_170 x) <| TAlphaVar.there
                    (nb077_alphaDummy_163_ne_167 F I) (nb077_alphaDummy_166_ne_168 x) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy155 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy157 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy155 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy157 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_162_ne_173 F I) (nb077_alphaDummy_165_ne_174 x) <|
              TAlphaVar.there (nb077_alphaDummy_162_ne_171 F I) (nb077_alphaDummy_165_ne_172 x) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy155 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy157 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_163_ne_175 F I) (nb077_alphaDummy_166_ne_176 x) <|
          TAlphaVar.there (nb077_alphaDummy_163_ne_171 F I) (nb077_alphaDummy_166_ne_172 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_155_ne_159 F I) (nb077_alphaDummy_157_ne_160 x) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_155_ne_159 F I) (nb077_alphaDummy_157_ne_160 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_155_ne_159 F I) (nb077_alphaDummy_157_ne_160 x) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
