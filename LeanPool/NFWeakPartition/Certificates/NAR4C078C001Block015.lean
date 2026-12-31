/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block014

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part048`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0017`. -/
@[expose]
noncomputable def nb078SplitAlpha0017 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy137), (nb078AlphaDummy138 f)),
        ((nb078AlphaDummy135), (nb078AlphaDummy136 f)),
        ((nb078AlphaDummy090), (nb078AlphaDummy092 f)),
        ((nb078AlphaDummy089), (nb078AlphaDummy091 f)),
        ((nb078AlphaDummy093), (nb078AlphaDummy094 f)),
        ((nb078AlphaDummy011), (nb078AlphaDummy014 f)),
        ((nb078AlphaDummy010), (nb078AlphaDummy013 f)),
        ((nb078AlphaDummy009), (nb078AlphaDummy012 f)),
        ((nb078AlphaDummy015), (nb078AlphaDummy016 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy137))
          (Class.cab (nb078AlphaDummy131)
            (synWrex (nb078AlphaDummy132) (Class.cv (nb078AlphaDummy090))
              (Wff.classEq (Class.cv (nb078AlphaDummy131))
                (synCphi (Class.cv (nb078AlphaDummy132))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy137)) (Class.cab (nb078AlphaDummy131)
              (synWrex (nb078AlphaDummy132) (Class.cv (nb078AlphaDummy090))
                (Wff.classEq (Class.cv (nb078AlphaDummy131))
                  (synCphi (Class.cv (nb078AlphaDummy132)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy138 f))
          (Class.cab (nb078AlphaDummy133 f)
            (synWrex (nb078AlphaDummy134 f) (Class.cv (nb078AlphaDummy092 f))
              (Wff.classEq (Class.cv (nb078AlphaDummy133 f))
                (synCphi (Class.cv (nb078AlphaDummy134 f))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy138 f))
            (Class.cab (nb078AlphaDummy133 f)
              (synWrex (nb078AlphaDummy134 f) (Class.cv (nb078AlphaDummy092 f))
                (Wff.classEq (Class.cv (nb078AlphaDummy133 f))
                  (synCphi (Class.cv (nb078AlphaDummy134 f))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_090_ne_132 (nb078_alphaDummy_092_ne_134 f) <|
      TAlphaVar.there nb078_alphaDummy_090_ne_131 (nb078_alphaDummy_092_ne_133 f) <|
      TAlphaVar.there nb078_alphaDummy_090_ne_137 (nb078_alphaDummy_092_ne_138 f) <|
      TAlphaVar.there nb078_alphaDummy_090_ne_135 (nb078_alphaDummy_092_ne_136 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy090))).fv ∪ ((Class.cv
            (nb078AlphaDummy089))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy092 f))).fv ∪ ((Class.cv (nb078AlphaDummy091
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_132_ne_139 (nb078_alphaDummy_134_ne_141 f) <|
      TAlphaVar.there nb078_alphaDummy_132_ne_140 (nb078_alphaDummy_134_ne_142 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy132))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy134 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_139_ne_146 (nb078_alphaDummy_141_ne_149 f) <|
              TAlphaVar.there nb078_alphaDummy_139_ne_145 (nb078_alphaDummy_141_ne_148 f) <|
              TAlphaVar.there nb078_alphaDummy_139_ne_143 (nb078_alphaDummy_141_ne_144 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_146_ne_153 (nb078_alphaDummy_149_ne_154 f) <|
                      TAlphaVar.there nb078_alphaDummy_146_ne_151 (nb078_alphaDummy_149_ne_152 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy139))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy141 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_147_ne_153 (nb078_alphaDummy_150_ne_154 f) <|
                  TAlphaVar.there nb078_alphaDummy_147_ne_151 (nb078_alphaDummy_150_ne_152 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy139))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy139))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_146_ne_157 (nb078_alphaDummy_149_ne_158 f) <|
              TAlphaVar.there nb078_alphaDummy_146_ne_155 (nb078_alphaDummy_149_ne_156 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy139))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_147_ne_159 (nb078_alphaDummy_150_ne_160 f) <|
          TAlphaVar.there nb078_alphaDummy_147_ne_155 (nb078_alphaDummy_150_ne_156 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_139_ne_143 (nb078_alphaDummy_141_ne_144 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_139_ne_143 (nb078_alphaDummy_141_ne_144 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_139_ne_143 (nb078_alphaDummy_141_ne_144 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part049`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0018`. -/
@[expose]
noncomputable def nb078SplitAlpha0018 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy165), (nb078AlphaDummy166 f)),
        ((nb078AlphaDummy163), (nb078AlphaDummy164 f)),
        ((nb078AlphaDummy132), (nb078AlphaDummy134 f)),
        ((nb078AlphaDummy131), (nb078AlphaDummy133 f)),
        ((nb078AlphaDummy161), (nb078AlphaDummy162 f)),
        ((nb078AlphaDummy135), (nb078AlphaDummy136 f)),
        ((nb078AlphaDummy090), (nb078AlphaDummy092 f)),
        ((nb078AlphaDummy089), (nb078AlphaDummy091 f)),
        ((nb078AlphaDummy093), (nb078AlphaDummy094 f)),
        ((nb078AlphaDummy011), (nb078AlphaDummy014 f)),
        ((nb078AlphaDummy010), (nb078AlphaDummy013 f)),
        ((nb078AlphaDummy009), (nb078AlphaDummy012 f)),
        ((nb078AlphaDummy015), (nb078AlphaDummy016 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy165))
          (synCphi (Class.cv (nb078AlphaDummy132)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy165))
            (synCphi (Class.cv (nb078AlphaDummy132))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy166 f))
          (synCphi (Class.cv (nb078AlphaDummy134 f)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy166 f))
            (synCphi (Class.cv (nb078AlphaDummy134 f)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_132_ne_139 (nb078_alphaDummy_134_ne_141 f) <|
      TAlphaVar.there nb078_alphaDummy_132_ne_140 (nb078_alphaDummy_134_ne_142 f) <|
      TAlphaVar.there nb078_alphaDummy_132_ne_165 (nb078_alphaDummy_134_ne_166 f) <|
      TAlphaVar.there nb078_alphaDummy_132_ne_163 (nb078_alphaDummy_134_ne_164 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy132))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy134 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_139_ne_146 (nb078_alphaDummy_141_ne_149 f) <|
              TAlphaVar.there nb078_alphaDummy_139_ne_145 (nb078_alphaDummy_141_ne_148 f) <|
              TAlphaVar.there nb078_alphaDummy_139_ne_143 (nb078_alphaDummy_141_ne_144 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_146_ne_153 (nb078_alphaDummy_149_ne_154 f) <|
                      TAlphaVar.there nb078_alphaDummy_146_ne_151 (nb078_alphaDummy_149_ne_152 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy139))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy141 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_147_ne_153 (nb078_alphaDummy_150_ne_154 f) <|
                  TAlphaVar.there nb078_alphaDummy_147_ne_151 (nb078_alphaDummy_150_ne_152 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy139))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy139))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_146_ne_157 (nb078_alphaDummy_149_ne_158 f) <|
              TAlphaVar.there nb078_alphaDummy_146_ne_155 (nb078_alphaDummy_149_ne_156 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy139))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_147_ne_159 (nb078_alphaDummy_150_ne_160 f) <|
          TAlphaVar.there nb078_alphaDummy_147_ne_155 (nb078_alphaDummy_150_ne_156 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_139_ne_143 (nb078_alphaDummy_141_ne_144 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_139_ne_143 (nb078_alphaDummy_141_ne_144 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_139_ne_143 (nb078_alphaDummy_141_ne_144 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part050`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0019`. -/
@[expose]
noncomputable def nb078SplitAlpha0019 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy173), (nb078AlphaDummy174 f)),
        ((nb078AlphaDummy171), (nb078AlphaDummy172 f)),
        ((nb078AlphaDummy011), (nb078AlphaDummy014 f)),
        ((nb078AlphaDummy010), (nb078AlphaDummy013 f)),
        ((nb078AlphaDummy009), (nb078AlphaDummy012 f)),
        ((nb078AlphaDummy015), (nb078AlphaDummy016 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy173))
          (Class.cab (nb078AlphaDummy167)
            (synWrex (nb078AlphaDummy168) (Class.cv (nb078AlphaDummy011))
              (Wff.classEq (Class.cv (nb078AlphaDummy167))
                (synCphi (Class.cv (nb078AlphaDummy168))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy173)) (Class.cab (nb078AlphaDummy167)
              (synWrex (nb078AlphaDummy168) (Class.cv (nb078AlphaDummy011))
                (Wff.classEq (Class.cv (nb078AlphaDummy167))
                  (synCphi (Class.cv (nb078AlphaDummy168)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy174 f))
          (Class.cab (nb078AlphaDummy169 f)
            (synWrex (nb078AlphaDummy170 f) (Class.cv (nb078AlphaDummy014 f))
              (Wff.classEq (Class.cv (nb078AlphaDummy169 f))
                (synCphi (Class.cv (nb078AlphaDummy170 f))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy174 f))
            (Class.cab (nb078AlphaDummy169 f)
              (synWrex (nb078AlphaDummy170 f) (Class.cv (nb078AlphaDummy014 f))
                (Wff.classEq (Class.cv (nb078AlphaDummy169 f))
                  (synCphi (Class.cv (nb078AlphaDummy170 f))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_011_ne_168 (nb078_alphaDummy_014_ne_170 f) <|
      TAlphaVar.there nb078_alphaDummy_011_ne_167 (nb078_alphaDummy_014_ne_169 f) <|
      TAlphaVar.there nb078_alphaDummy_011_ne_173 (nb078_alphaDummy_014_ne_174 f) <|
      TAlphaVar.there nb078_alphaDummy_011_ne_171 (nb078_alphaDummy_014_ne_172 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy011))).fv ∪ ((Class.cv
            (nb078AlphaDummy010))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy014 f))).fv ∪ ((Class.cv (nb078AlphaDummy013
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_168_ne_175 (nb078_alphaDummy_170_ne_177 f) <|
      TAlphaVar.there nb078_alphaDummy_168_ne_176 (nb078_alphaDummy_170_ne_178 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy168))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy170 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_175_ne_182 (nb078_alphaDummy_177_ne_185 f) <|
              TAlphaVar.there nb078_alphaDummy_175_ne_181 (nb078_alphaDummy_177_ne_184 f) <|
              TAlphaVar.there nb078_alphaDummy_175_ne_179 (nb078_alphaDummy_177_ne_180 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_182_ne_189 (nb078_alphaDummy_185_ne_190 f) <|
                      TAlphaVar.there nb078_alphaDummy_182_ne_187 (nb078_alphaDummy_185_ne_188 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy175))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy177 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_183_ne_189 (nb078_alphaDummy_186_ne_190 f) <|
                  TAlphaVar.there nb078_alphaDummy_183_ne_187 (nb078_alphaDummy_186_ne_188 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy175))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy175))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_182_ne_193 (nb078_alphaDummy_185_ne_194 f) <|
              TAlphaVar.there nb078_alphaDummy_182_ne_191 (nb078_alphaDummy_185_ne_192 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy175))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_183_ne_195 (nb078_alphaDummy_186_ne_196 f) <|
          TAlphaVar.there nb078_alphaDummy_183_ne_191 (nb078_alphaDummy_186_ne_192 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_175_ne_179 (nb078_alphaDummy_177_ne_180 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_175_ne_179 (nb078_alphaDummy_177_ne_180 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_175_ne_179 (nb078_alphaDummy_177_ne_180 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
