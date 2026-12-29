/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C068C001Block008

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C068C001Part032`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0068`. -/
@[expose]
noncomputable def nb068SplitAlpha0068 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy147), (nb068AlphaDummy150 f)),
        ((nb068AlphaDummy146), (nb068AlphaDummy149 f)),
        ((nb068AlphaDummy145), (nb068AlphaDummy148 f)),
        ((nb068AlphaDummy143), (nb068AlphaDummy144 f)),
        ((nb068AlphaDummy139), (nb068AlphaDummy141 f)),
        ((nb068AlphaDummy140), (nb068AlphaDummy142 f)),
        ((nb068AlphaDummy165), (nb068AlphaDummy166 f)),
        ((nb068AlphaDummy163), (nb068AlphaDummy164 f)),
        ((nb068AlphaDummy132), (nb068AlphaDummy134 f)),
        ((nb068AlphaDummy131), (nb068AlphaDummy133 f)),
        ((nb068AlphaDummy161), (nb068AlphaDummy162 f)),
        ((nb068AlphaDummy135), (nb068AlphaDummy136 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
        ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy146)) (Class.cv (nb068AlphaDummy147)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy145))
            (synCun (Class.cv (nb068AlphaDummy146)) (Class.cv (nb068AlphaDummy147))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy149 f))
            (Class.cv (nb068AlphaDummy150 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy148 f))
            (synCun (Class.cv (nb068AlphaDummy149 f))
              (Class.cv (nb068AlphaDummy150 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_146_ne_153 (nb068_alphaDummy_149_ne_154 f) <|
              TAlphaVar.there nb068_alphaDummy_146_ne_151 (nb068_alphaDummy_149_ne_152 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy139))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_147_ne_153 (nb068_alphaDummy_150_ne_154 f) <|
          TAlphaVar.there nb068_alphaDummy_147_ne_151 (nb068_alphaDummy_150_ne_152 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy139))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy139))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_146_ne_157 (nb068_alphaDummy_149_ne_158 f) <|
      TAlphaVar.there nb068_alphaDummy_146_ne_155 (nb068_alphaDummy_149_ne_156 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy139))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_147_ne_159 (nb068_alphaDummy_150_ne_160 f) <|
  TAlphaVar.there nb068_alphaDummy_147_ne_155 (nb068_alphaDummy_150_ne_156 f) (TAlphaVar.here _ _ _)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0069`. -/
@[expose]
noncomputable def nb068SplitAlpha0069 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy139), (nb068AlphaDummy141 f)),
        ((nb068AlphaDummy140), (nb068AlphaDummy142 f)),
        ((nb068AlphaDummy165), (nb068AlphaDummy166 f)),
        ((nb068AlphaDummy163), (nb068AlphaDummy164 f)),
        ((nb068AlphaDummy132), (nb068AlphaDummy134 f)),
        ((nb068AlphaDummy131), (nb068AlphaDummy133 f)),
        ((nb068AlphaDummy161), (nb068AlphaDummy162 f)),
        ((nb068AlphaDummy135), (nb068AlphaDummy136 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
        ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy139))
          (Class.cv (nb068AlphaDummy132))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy140))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy139)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy139)) (synC1c))
              (Class.cv (nb068AlphaDummy139))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy141 f))
          (Class.cv (nb068AlphaDummy134 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy142 f))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy141 f)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy141 f)) (synC1c))
              (Class.cv (nb068AlphaDummy141 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_132_ne_139 (nb068_alphaDummy_134_ne_141 f) <|
      TAlphaVar.there nb068_alphaDummy_132_ne_140 (nb068_alphaDummy_134_ne_142 f) <|
      TAlphaVar.there nb068_alphaDummy_132_ne_165 (nb068_alphaDummy_134_ne_166 f) <|
      TAlphaVar.there nb068_alphaDummy_132_ne_163 (nb068_alphaDummy_134_ne_164 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy132))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy134 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_139_ne_146 (nb068_alphaDummy_141_ne_149 f) <|
              TAlphaVar.there nb068_alphaDummy_139_ne_145 (nb068_alphaDummy_141_ne_148 f) <|
              TAlphaVar.there nb068_alphaDummy_139_ne_143 (nb068_alphaDummy_141_ne_144 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (nb068SplitAlpha0068 x y f)) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_139_ne_143 (nb068_alphaDummy_141_ne_144 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_139_ne_143 (nb068_alphaDummy_141_ne_144 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_139_ne_143 (nb068_alphaDummy_141_ne_144 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0070`. -/
@[expose]
noncomputable def nb068SplitAlpha0070 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy161), (nb068AlphaDummy162 f)),
        ((nb068AlphaDummy135), (nb068AlphaDummy136 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
        ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy161))
          (Class.cab (nb068AlphaDummy131)
            (synWrex (nb068AlphaDummy132) (Class.cv (nb068AlphaDummy126))
              (Wff.classEq (Class.cv (nb068AlphaDummy131))
                (synCun (synCphi (Class.cv (nb068AlphaDummy132))) (synCsn (synC0c)))))))
        (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy161))
            (Class.cab (nb068AlphaDummy131)
              (synWrex (nb068AlphaDummy132) (Class.cv (nb068AlphaDummy126))
                (Wff.classEq (Class.cv (nb068AlphaDummy131))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy132)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy162 f))
          (Class.cab (nb068AlphaDummy133 f)
            (synWrex (nb068AlphaDummy134 f) (Class.cv (nb068AlphaDummy128 f))
              (Wff.classEq (Class.cv (nb068AlphaDummy133 f))
                (synCun (synCphi (Class.cv (nb068AlphaDummy134 f)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy162 f))
            (Class.cab (nb068AlphaDummy133 f)
              (synWrex (nb068AlphaDummy134 f) (Class.cv (nb068AlphaDummy128 f))
                (Wff.classEq (Class.cv (nb068AlphaDummy133 f))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy134 f)))
                    (synCsn (synC0c))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_126_ne_132 (nb068_alphaDummy_128_ne_134 f) <|
      TAlphaVar.there nb068_alphaDummy_126_ne_131 (nb068_alphaDummy_128_ne_133 f) <|
      TAlphaVar.there nb068_alphaDummy_126_ne_161 (nb068_alphaDummy_128_ne_162 f) <|
      TAlphaVar.there nb068_alphaDummy_126_ne_135 (nb068_alphaDummy_128_ne_136 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy125))).fv ∪ ((Class.cv
            (nb068AlphaDummy126))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy127 f))).fv ∪ ((Class.cv (nb068AlphaDummy128
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (nb068SplitAlpha0069 x y f))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0071`. -/
@[expose]
noncomputable def nb068SplitAlpha0071 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy183), (nb068AlphaDummy186 f)),
        ((nb068AlphaDummy182), (nb068AlphaDummy185 f)),
        ((nb068AlphaDummy181), (nb068AlphaDummy184 f)),
        ((nb068AlphaDummy179), (nb068AlphaDummy180 f)),
        ((nb068AlphaDummy175), (nb068AlphaDummy177 f)),
        ((nb068AlphaDummy176), (nb068AlphaDummy178 f)),
        ((nb068AlphaDummy168), (nb068AlphaDummy170 f)),
        ((nb068AlphaDummy167), (nb068AlphaDummy169 f)),
        ((nb068AlphaDummy173), (nb068AlphaDummy174 f)),
        ((nb068AlphaDummy171), (nb068AlphaDummy172 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
        ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy182)) (Class.cv (nb068AlphaDummy183)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy181))
            (synCun (Class.cv (nb068AlphaDummy182)) (Class.cv (nb068AlphaDummy183))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy185 f))
            (Class.cv (nb068AlphaDummy186 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy184 f))
            (synCun (Class.cv (nb068AlphaDummy185 f))
              (Class.cv (nb068AlphaDummy186 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_182_ne_189 (nb068_alphaDummy_185_ne_190 f) <|
              TAlphaVar.there nb068_alphaDummy_182_ne_187 (nb068_alphaDummy_185_ne_188 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy175))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_183_ne_189 (nb068_alphaDummy_186_ne_190 f) <|
          TAlphaVar.there nb068_alphaDummy_183_ne_187 (nb068_alphaDummy_186_ne_188 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy175))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy175))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_182_ne_193 (nb068_alphaDummy_185_ne_194 f) <|
      TAlphaVar.there nb068_alphaDummy_182_ne_191 (nb068_alphaDummy_185_ne_192 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy175))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_183_ne_195 (nb068_alphaDummy_186_ne_196 f) <|
  TAlphaVar.there nb068_alphaDummy_183_ne_191 (nb068_alphaDummy_186_ne_192 f) (TAlphaVar.here _ _ _)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0072`. -/
@[expose]
noncomputable def nb068SplitAlpha0072 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy175), (nb068AlphaDummy177 f)),
        ((nb068AlphaDummy176), (nb068AlphaDummy178 f)),
        ((nb068AlphaDummy168), (nb068AlphaDummy170 f)),
        ((nb068AlphaDummy167), (nb068AlphaDummy169 f)),
        ((nb068AlphaDummy173), (nb068AlphaDummy174 f)),
        ((nb068AlphaDummy171), (nb068AlphaDummy172 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
        ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb068AlphaDummy175))
            (Class.cv (nb068AlphaDummy168))) (Wff.classEq (Class.cv (nb068AlphaDummy176))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy175)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy175)) (synC1c))
              (Class.cv (nb068AlphaDummy175))))))
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb068AlphaDummy177 f))
            (Class.cv (nb068AlphaDummy170 f)))
          (Wff.classEq (Class.cv (nb068AlphaDummy178 f))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy177 f)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy177 f)) (synC1c))
              (Class.cv (nb068AlphaDummy177 f)))))) :=
  (TAlphaWff.neg (TAlphaWff.conj (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
        (TAlphaClass.cv (TAlphaVar.there
            (show (nb068AlphaDummy168) ≠ (nb068AlphaDummy175) from (by
                unfold nb068AlphaDummy175;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0170) 0))))
            (show (nb068AlphaDummy170 f) ≠ (nb068AlphaDummy177 f) from (by
                unfold nb068AlphaDummy177;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0171 f) 0))))
            (TAlphaVar.there (show (nb068AlphaDummy168) ≠ (nb068AlphaDummy176) from (by
                  unfold nb068AlphaDummy176;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0170) 1))))
              (show (nb068AlphaDummy170 f) ≠ (nb068AlphaDummy178 f) from (by
                  unfold nb068AlphaDummy178;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0171 f) 1))))
              (TAlphaVar.here _ _ _))))) (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there
            (freshVar_injective (((Class.cv (nb068AlphaDummy168))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb068AlphaDummy170 f))).fv) (by decide))
            (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.imp (TAlphaWff.neg
              (TAlphaWff.conj (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                  (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                          (TAlphaClass.cv (TAlphaVar.there
                              (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy182) from (by
                                  unfold nb068AlphaDummy182;
                                  with_reducible
                                    exact
                                      (Nat.ne_of_lt
                                        (mem_lt_freshVar (nb068_support_mem_0174) 1))))
                              (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy185 f) from
                                (by
                                  unfold nb068AlphaDummy185;
                                  with_reducible
                                    exact
                                      (Nat.ne_of_lt
                                        (mem_lt_freshVar (nb068_support_mem_0175 f) 1))))
                              (TAlphaVar.there
                                (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy181) from (by
                                    unfold nb068AlphaDummy181;
                                    with_reducible
                                      exact
                                        (Nat.ne_of_lt
                                          (mem_lt_freshVar (nb068_support_mem_0174) 0)))) (show
                                  (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy184 f) from (by
                                    unfold nb068AlphaDummy184;
                                    with_reducible
                                      exact
                                        (Nat.ne_of_lt
                                          (mem_lt_freshVar (nb068_support_mem_0175 f)
                                            0)))) (TAlphaVar.there
                                  (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy179) from
                                    (by
                                      unfold nb068AlphaDummy179;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0172)
                                              0)))) (show
                                    (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from
                                    (by
                                      unfold nb068AlphaDummy180;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0173 f)
                                              0)))) (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex
                          (TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                              (TAlphaClass.reflOfClosed
                                [((nb068AlphaDummy183), (nb068AlphaDummy186 f)),
                                  ((nb068AlphaDummy182), (nb068AlphaDummy185 f)),
                                  ((nb068AlphaDummy181), (nb068AlphaDummy184 f)),
                                  ((nb068AlphaDummy179), (nb068AlphaDummy180 f)),
                                  ((nb068AlphaDummy175), (nb068AlphaDummy177 f)),
                                  ((nb068AlphaDummy176), (nb068AlphaDummy178 f)),
                                  ((nb068AlphaDummy168), (nb068AlphaDummy170 f)),
                                  ((nb068AlphaDummy167), (nb068AlphaDummy169 f)),
                                  ((nb068AlphaDummy173), (nb068AlphaDummy174 f)),
                                  ((nb068AlphaDummy171), (nb068AlphaDummy172 f)),
                                  ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
                                  ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
                                  ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
                                  ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
                                  ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
                                  ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                                  ((nb068AlphaDummy001), x), ((nb068AlphaDummy003),
                                    (nb068AlphaDummy004 x y f))]
                                (synC1c) (by simp only [fv_syn_c1c])))
                            (TAlphaWff.neg (nb068SplitAlpha0071 x y f))))))))
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.there
                      (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy179) from (by
                          unfold nb068AlphaDummy179;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0172) 0))))
                      (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from (by
                          unfold nb068AlphaDummy180;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0173 f) 0))))
                      (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                    [((nb068AlphaDummy179), (nb068AlphaDummy180 f)),
                      ((nb068AlphaDummy175), (nb068AlphaDummy177 f)),
                      ((nb068AlphaDummy176), (nb068AlphaDummy178 f)),
                      ((nb068AlphaDummy168), (nb068AlphaDummy170 f)),
                      ((nb068AlphaDummy167), (nb068AlphaDummy169 f)),
                      ((nb068AlphaDummy173), (nb068AlphaDummy174 f)),
                      ((nb068AlphaDummy171), (nb068AlphaDummy172 f)),
                      ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
                      ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
                      ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
                      ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
                      ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
                      ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                      ((nb068AlphaDummy001), x),
                      ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                    (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                  (TAlphaVar.there (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy179) from
                      (by
                        unfold nb068AlphaDummy179;
                        with_reducible
                          exact
                            (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0172) 0))))
                    (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from (by
                        unfold nb068AlphaDummy180;
                        with_reducible
                          exact
                            (Nat.ne_of_lt
                              (mem_lt_freshVar (nb068_support_mem_0173 f) 0))))
                    (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem (TAlphaClass.cv
                    (TAlphaVar.there
                      (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy179) from (by
                          unfold nb068AlphaDummy179;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0172) 0))))
                      (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from (by
                          unfold nb068AlphaDummy180;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0173 f) 0))))
                      (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                    [((nb068AlphaDummy179), (nb068AlphaDummy180 f)),
                      ((nb068AlphaDummy175), (nb068AlphaDummy177 f)),
                      ((nb068AlphaDummy176), (nb068AlphaDummy178 f)),
                      ((nb068AlphaDummy168), (nb068AlphaDummy170 f)),
                      ((nb068AlphaDummy167), (nb068AlphaDummy169 f)),
                      ((nb068AlphaDummy173), (nb068AlphaDummy174 f)),
                      ((nb068AlphaDummy171), (nb068AlphaDummy172 f)),
                      ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
                      ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
                      ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
                      ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
                      ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
                      ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                      ((nb068AlphaDummy001), x),
                      ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                    (synCnnc) (by simp only [fv_syn_cnnc]))))))))))

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C068C001Part033`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0073`. -/
@[expose]
noncomputable def nb068SplitAlpha0073 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy183), (nb068AlphaDummy186 f)),
        ((nb068AlphaDummy182), (nb068AlphaDummy185 f)),
        ((nb068AlphaDummy181), (nb068AlphaDummy184 f)),
        ((nb068AlphaDummy179), (nb068AlphaDummy180 f)),
        ((nb068AlphaDummy175), (nb068AlphaDummy177 f)),
        ((nb068AlphaDummy176), (nb068AlphaDummy178 f)),
        ((nb068AlphaDummy201), (nb068AlphaDummy202 f)),
        ((nb068AlphaDummy199), (nb068AlphaDummy200 f)),
        ((nb068AlphaDummy168), (nb068AlphaDummy170 f)),
        ((nb068AlphaDummy167), (nb068AlphaDummy169 f)),
        ((nb068AlphaDummy197), (nb068AlphaDummy198 f)),
        ((nb068AlphaDummy171), (nb068AlphaDummy172 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
        ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy182)) (Class.cv (nb068AlphaDummy183)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy181))
            (synCun (Class.cv (nb068AlphaDummy182)) (Class.cv (nb068AlphaDummy183))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy185 f))
            (Class.cv (nb068AlphaDummy186 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy184 f))
            (synCun (Class.cv (nb068AlphaDummy185 f))
              (Class.cv (nb068AlphaDummy186 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_182_ne_189 (nb068_alphaDummy_185_ne_190 f) <|
              TAlphaVar.there nb068_alphaDummy_182_ne_187 (nb068_alphaDummy_185_ne_188 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy175))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_183_ne_189 (nb068_alphaDummy_186_ne_190 f) <|
          TAlphaVar.there nb068_alphaDummy_183_ne_187 (nb068_alphaDummy_186_ne_188 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy175))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy175))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_182_ne_193 (nb068_alphaDummy_185_ne_194 f) <|
      TAlphaVar.there nb068_alphaDummy_182_ne_191 (nb068_alphaDummy_185_ne_192 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy175))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_183_ne_195 (nb068_alphaDummy_186_ne_196 f) <|
  TAlphaVar.there nb068_alphaDummy_183_ne_191 (nb068_alphaDummy_186_ne_192 f) (TAlphaVar.here _ _ _)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0074`. -/
@[expose]
noncomputable def nb068SplitAlpha0074 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy175), (nb068AlphaDummy177 f)),
        ((nb068AlphaDummy176), (nb068AlphaDummy178 f)),
        ((nb068AlphaDummy201), (nb068AlphaDummy202 f)),
        ((nb068AlphaDummy199), (nb068AlphaDummy200 f)),
        ((nb068AlphaDummy168), (nb068AlphaDummy170 f)),
        ((nb068AlphaDummy167), (nb068AlphaDummy169 f)),
        ((nb068AlphaDummy197), (nb068AlphaDummy198 f)),
        ((nb068AlphaDummy171), (nb068AlphaDummy172 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
        ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy175))
          (Class.cv (nb068AlphaDummy168))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy176))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy175)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy175)) (synC1c))
              (Class.cv (nb068AlphaDummy175))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy177 f))
          (Class.cv (nb068AlphaDummy170 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy178 f))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy177 f)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy177 f)) (synC1c))
              (Class.cv (nb068AlphaDummy177 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_168_ne_175 (nb068_alphaDummy_170_ne_177 f) <|
      TAlphaVar.there nb068_alphaDummy_168_ne_176 (nb068_alphaDummy_170_ne_178 f) <|
      TAlphaVar.there nb068_alphaDummy_168_ne_201 (nb068_alphaDummy_170_ne_202 f) <|
      TAlphaVar.there nb068_alphaDummy_168_ne_199 (nb068_alphaDummy_170_ne_200 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy168))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy170 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_175_ne_182 (nb068_alphaDummy_177_ne_185 f) <|
              TAlphaVar.there nb068_alphaDummy_175_ne_181 (nb068_alphaDummy_177_ne_184 f) <|
              TAlphaVar.there nb068_alphaDummy_175_ne_179 (nb068_alphaDummy_177_ne_180 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (nb068SplitAlpha0073 x y f)) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_175_ne_179 (nb068_alphaDummy_177_ne_180 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_175_ne_179 (nb068_alphaDummy_177_ne_180 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_175_ne_179 (nb068_alphaDummy_177_ne_180 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0075`. -/
@[expose]
noncomputable def nb068SplitAlpha0075 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy197), (nb068AlphaDummy198 f)),
        ((nb068AlphaDummy171), (nb068AlphaDummy172 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
        ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy197))
          (Class.cab (nb068AlphaDummy167)
            (synWrex (nb068AlphaDummy168) (Class.cv (nb068AlphaDummy125))
              (Wff.classEq (Class.cv (nb068AlphaDummy167))
                (synCun (synCphi (Class.cv (nb068AlphaDummy168))) (synCsn (synC0c)))))))
        (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy197))
            (Class.cab (nb068AlphaDummy167)
              (synWrex (nb068AlphaDummy168) (Class.cv (nb068AlphaDummy125))
                (Wff.classEq (Class.cv (nb068AlphaDummy167))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy168)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy198 f))
          (Class.cab (nb068AlphaDummy169 f)
            (synWrex (nb068AlphaDummy170 f) (Class.cv (nb068AlphaDummy127 f))
              (Wff.classEq (Class.cv (nb068AlphaDummy169 f))
                (synCun (synCphi (Class.cv (nb068AlphaDummy170 f)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy198 f))
            (Class.cab (nb068AlphaDummy169 f)
              (synWrex (nb068AlphaDummy170 f) (Class.cv (nb068AlphaDummy127 f))
                (Wff.classEq (Class.cv (nb068AlphaDummy169 f))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy170 f)))
                    (synCsn (synC0c))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_125_ne_168 (nb068_alphaDummy_127_ne_170 f) <|
      TAlphaVar.there nb068_alphaDummy_125_ne_167 (nb068_alphaDummy_127_ne_169 f) <|
      TAlphaVar.there nb068_alphaDummy_125_ne_197 (nb068_alphaDummy_127_ne_198 f) <|
      TAlphaVar.there nb068_alphaDummy_125_ne_171 (nb068_alphaDummy_127_ne_172 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy000))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy126))).fv ∪ ((Class.cv
            (nb068AlphaDummy125))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy128 f))).fv ∪ ((Class.cv (nb068AlphaDummy127
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (nb068SplitAlpha0074 x y f))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb068_alphaDummy_000_ne_240 : nb068AlphaDummy000 ≠ nb068AlphaDummy240 := by
  unfold nb068AlphaDummy240
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0290 1)

theorem nb068_alphaDummy_f_ne_242 (f : Var) : f ≠ (nb068AlphaDummy242 f) := by
  unfold nb068AlphaDummy242
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0291 f) 1)

theorem nb068_alphaDummy_000_ne_239 : nb068AlphaDummy000 ≠ nb068AlphaDummy239 := by
  unfold nb068AlphaDummy239
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0290 0)

theorem nb068_alphaDummy_f_ne_241 (f : Var) : f ≠ (nb068AlphaDummy241 f) := by
  unfold nb068AlphaDummy241
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0291 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0076`. -/
@[expose]
noncomputable def nb068SplitAlpha0076 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
        ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq (Class.cv (nb068AlphaDummy129))
          (synCop (Class.cv (nb068AlphaDummy125)) (Class.cv (nb068AlphaDummy126))))
        (Wff.neg (synWbr (Class.cv (nb068AlphaDummy126)) (Class.cv (nb068AlphaDummy000))
            (Class.cv (nb068AlphaDummy125)))))
      (Wff.imp (Wff.classEq (Class.cv (nb068AlphaDummy130 f))
          (synCop (Class.cv (nb068AlphaDummy127 f)) (Class.cv (nb068AlphaDummy128 f))))
        (Wff.neg (synWbr (Class.cv (nb068AlphaDummy128 f)) (Class.cv f)
            (Class.cv (nb068AlphaDummy127 f))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb068_alphaDummy_126_ne_129)
            (Ne.symm (nb068_alphaDummy_128_ne_130 f)) <| TAlphaVar.there
            (Ne.symm nb068_alphaDummy_125_ne_129) (Ne.symm (nb068_alphaDummy_127_ne_130 f)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_125_ne_132 (nb068_alphaDummy_127_ne_134 f) <|
              TAlphaVar.there nb068_alphaDummy_125_ne_131 (nb068_alphaDummy_127_ne_133 f) <|
              TAlphaVar.there nb068_alphaDummy_125_ne_137 (nb068_alphaDummy_127_ne_138 f) <|
              TAlphaVar.there nb068_alphaDummy_125_ne_135 (nb068_alphaDummy_127_ne_136 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy000))).fv) (by decide))
                (freshVar_injective (((Class.cv f)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy125))).fv ∪ ((Class.cv
                    (nb068AlphaDummy126))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy127 f))).fv ∪ ((Class.cv
                    (nb068AlphaDummy128 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.all (nb068SplitAlpha0067 x y f)))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (nb068SplitAlpha0070 x y f))) <| TAlphaWff.neg <|
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_126_ne_168 (nb068_alphaDummy_128_ne_170 f) <|
              TAlphaVar.there nb068_alphaDummy_126_ne_167 (nb068_alphaDummy_128_ne_169 f) <|
              TAlphaVar.there nb068_alphaDummy_126_ne_173 (nb068_alphaDummy_128_ne_174 f) <|
              TAlphaVar.there nb068_alphaDummy_126_ne_171 (nb068_alphaDummy_128_ne_172 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy126))).fv ∪ ((Class.cv
                    (nb068AlphaDummy125))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy128 f))).fv ∪ ((Class.cv
                    (nb068AlphaDummy127 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.all (nb068SplitAlpha0072 x y f)))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (nb068SplitAlpha0075 x y f))) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_000_ne_126 (nb068_alphaDummy_f_ne_128 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_125 (nb068_alphaDummy_f_ne_127 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_129 (nb068_alphaDummy_f_ne_130 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_240 (nb068_alphaDummy_f_ne_242 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_239 (nb068_alphaDummy_f_ne_241 f) (TAlphaVar.here _ _ _)

theorem nb068_alphaDummy_240_ne_244 : nb068AlphaDummy240 ≠ nb068AlphaDummy244 := by
  unfold nb068AlphaDummy244
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0252 1)

theorem nb068_alphaDummy_242_ne_246 (f : Var) :
    (nb068AlphaDummy242 f) ≠ (nb068AlphaDummy246 f) := by
  unfold nb068AlphaDummy246
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0254 f) 1)

theorem nb068_alphaDummy_240_ne_243 : nb068AlphaDummy240 ≠ nb068AlphaDummy243 := by
  unfold nb068AlphaDummy243
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0252 0)

theorem nb068_alphaDummy_242_ne_245 (f : Var) :
    (nb068AlphaDummy242 f) ≠ (nb068AlphaDummy245 f) := by
  unfold nb068AlphaDummy245
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0254 f) 0)

theorem nb068_alphaDummy_240_ne_249 : nb068AlphaDummy240 ≠ nb068AlphaDummy249 := by
  unfold nb068AlphaDummy249
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0256 0)

theorem nb068_alphaDummy_242_ne_250 (f : Var) :
    (nb068AlphaDummy242 f) ≠ (nb068AlphaDummy250 f) := by
  unfold nb068AlphaDummy250
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0257 f) 0)

theorem nb068_alphaDummy_240_ne_247 : nb068AlphaDummy240 ≠ nb068AlphaDummy247 := by
  unfold nb068AlphaDummy247
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0253 0)

theorem nb068_alphaDummy_242_ne_248 (f : Var) :
    (nb068AlphaDummy242 f) ≠ (nb068AlphaDummy248 f) := by
  unfold nb068AlphaDummy248
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0255 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0077`. -/
@[expose]
noncomputable def nb068SplitAlpha0077 (x : Var) (y : Var) (f : Var) (dv_f_x : f ≠ x)
    (dv_x_y : x ≠ y) :
    TAlphaWff
      [((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (synWfun (Class.cv (nb068AlphaDummy000))) (Wff.neg
          (Wff.classEq (synCdm (Class.cv (nb068AlphaDummy000)))
            (Class.cv (nb068AlphaDummy001)))))
      (Wff.imp (synWfun (Class.cv f))
        (Wff.neg (Wff.classEq (synCdm (Class.cv f)) (Class.cv x)))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb068SplitAlpha0033 x y f)))) <|
      TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb068_alphaDummy_046_ne_051)
                (Ne.symm (nb068_alphaDummy_049_ne_052 f)) <| TAlphaVar.there
                (Ne.symm nb068_alphaDummy_045_ne_051) (Ne.symm (nb068_alphaDummy_048_ne_052 f)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb068_alphaDummy_045_ne_054 (nb068_alphaDummy_048_ne_056 f) <|
                  TAlphaVar.there nb068_alphaDummy_045_ne_053 (nb068_alphaDummy_048_ne_055 f) <|
                  TAlphaVar.there nb068_alphaDummy_045_ne_059 (nb068_alphaDummy_048_ne_060 f) <|
                  TAlphaVar.there nb068_alphaDummy_045_ne_057 (nb068_alphaDummy_048_ne_058 f) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb068AlphaDummy000))).fv ∪ ((synCcnv (Class.cv
                        (nb068AlphaDummy000)))).fv) (by decide))
                    (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by
                        decide)) <| TAlphaVar.here _ _ _)
                (nb068SplitAlpha0035 x y f)) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb068SplitAlpha0038 x y f))) <| TAlphaWff.ex <|
      TAlphaWff.neg (nb068SplitAlpha0060 x y f)) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb068_alphaDummy_240_ne_244 (nb068_alphaDummy_242_ne_246 f) <|
                  TAlphaVar.there nb068_alphaDummy_240_ne_243 (nb068_alphaDummy_242_ne_245 f) <|
                  TAlphaVar.there nb068_alphaDummy_240_ne_249 (nb068_alphaDummy_242_ne_250 f) <|
                  TAlphaVar.there nb068_alphaDummy_240_ne_247 (nb068_alphaDummy_242_ne_248 f) <|
                  TAlphaVar.here _ _ _)
                (nb068SplitAlpha0062 x y f)) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb068SplitAlpha0065 x y f))) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.ex (TAlphaWff.neg (nb068SplitAlpha0076 x y f)))) <| TAlphaClass.cv <|
  TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) (Ne.symm dv_f_x) <|
  TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_x_y (TAlphaVar.here _ _ _)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C068C001Part034`. -/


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

theorem nb068_alphaDummy_302_ne_309 : nb068AlphaDummy302 ≠ nb068AlphaDummy309 := by
  unfold nb068AlphaDummy309
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0306 0)

theorem nb068_alphaDummy_305_ne_310 (f : Var) :
    (nb068AlphaDummy305 f) ≠ (nb068AlphaDummy310 f) := by
  unfold nb068AlphaDummy310
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0307 f) 0)

theorem nb068_alphaDummy_302_ne_307 : nb068AlphaDummy302 ≠ nb068AlphaDummy307 := by
  unfold nb068AlphaDummy307
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0304 0)

theorem nb068_alphaDummy_305_ne_308 (f : Var) :
    (nb068AlphaDummy305 f) ≠ (nb068AlphaDummy308 f) := by
  unfold nb068AlphaDummy308
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0305 f) 0)

theorem nb068_alphaDummy_303_ne_309 : nb068AlphaDummy303 ≠ nb068AlphaDummy309 := by
  unfold nb068AlphaDummy309
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0310 0)

theorem nb068_alphaDummy_306_ne_310 (f : Var) :
    (nb068AlphaDummy306 f) ≠ (nb068AlphaDummy310 f) := by
  unfold nb068AlphaDummy310
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0311 f) 0)

theorem nb068_alphaDummy_303_ne_307 : nb068AlphaDummy303 ≠ nb068AlphaDummy307 := by
  unfold nb068AlphaDummy307
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0308 0)

theorem nb068_alphaDummy_306_ne_308 (f : Var) :
    (nb068AlphaDummy306 f) ≠ (nb068AlphaDummy308 f) := by
  unfold nb068AlphaDummy308
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0309 f) 0)

theorem nb068_alphaDummy_302_ne_313 : nb068AlphaDummy302 ≠ nb068AlphaDummy313 := by
  unfold nb068AlphaDummy313
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0314 0)

theorem nb068_alphaDummy_305_ne_314 (f : Var) :
    (nb068AlphaDummy305 f) ≠ (nb068AlphaDummy314 f) := by
  unfold nb068AlphaDummy314
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0315 f) 0)

theorem nb068_alphaDummy_302_ne_311 : nb068AlphaDummy302 ≠ nb068AlphaDummy311 := by
  unfold nb068AlphaDummy311
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0312 0)

theorem nb068_alphaDummy_305_ne_312 (f : Var) :
    (nb068AlphaDummy305 f) ≠ (nb068AlphaDummy312 f) := by
  unfold nb068AlphaDummy312
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0313 f) 0)

theorem nb068_alphaDummy_303_ne_315 : nb068AlphaDummy303 ≠ nb068AlphaDummy315 := by
  unfold nb068AlphaDummy315
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0318 0)

theorem nb068_alphaDummy_306_ne_316 (f : Var) :
    (nb068AlphaDummy306 f) ≠ (nb068AlphaDummy316 f) := by
  unfold nb068AlphaDummy316
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0319 f) 0)

theorem nb068_alphaDummy_303_ne_311 : nb068AlphaDummy303 ≠ nb068AlphaDummy311 := by
  unfold nb068AlphaDummy311
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0316 0)

theorem nb068_alphaDummy_306_ne_312 (f : Var) :
    (nb068AlphaDummy306 f) ≠ (nb068AlphaDummy312 f) := by
  unfold nb068AlphaDummy312
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0317 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0078`. -/
@[expose]
noncomputable def nb068SplitAlpha0078 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy303), (nb068AlphaDummy306 f)),
        ((nb068AlphaDummy302), (nb068AlphaDummy305 f)),
        ((nb068AlphaDummy301), (nb068AlphaDummy304 f)),
        ((nb068AlphaDummy299), (nb068AlphaDummy300 f)),
        ((nb068AlphaDummy295), (nb068AlphaDummy297 f)),
        ((nb068AlphaDummy296), (nb068AlphaDummy298 f)),
        ((nb068AlphaDummy288), (nb068AlphaDummy290 f)),
        ((nb068AlphaDummy287), (nb068AlphaDummy289 f)),
        ((nb068AlphaDummy293), (nb068AlphaDummy294 f)),
        ((nb068AlphaDummy291), (nb068AlphaDummy292 f)),
        ((nb068AlphaDummy284), (nb068AlphaDummy286 f)),
        ((nb068AlphaDummy283), (nb068AlphaDummy285 f)),
        ((nb068AlphaDummy281), (nb068AlphaDummy282 y f)),
        ((nb068AlphaDummy279), (nb068AlphaDummy280 y f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy302)) (Class.cv (nb068AlphaDummy303)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy301))
            (synCun (Class.cv (nb068AlphaDummy302)) (Class.cv (nb068AlphaDummy303))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy305 f))
            (Class.cv (nb068AlphaDummy306 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy304 f))
            (synCun (Class.cv (nb068AlphaDummy305 f))
              (Class.cv (nb068AlphaDummy306 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_302_ne_309 (nb068_alphaDummy_305_ne_310 f) <|
              TAlphaVar.there nb068_alphaDummy_302_ne_307 (nb068_alphaDummy_305_ne_308 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy295))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy297 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_303_ne_309 (nb068_alphaDummy_306_ne_310 f) <|
          TAlphaVar.there nb068_alphaDummy_303_ne_307 (nb068_alphaDummy_306_ne_308 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy295))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy297 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy295))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy297 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_302_ne_313 (nb068_alphaDummy_305_ne_314 f) <|
      TAlphaVar.there nb068_alphaDummy_302_ne_311 (nb068_alphaDummy_305_ne_312 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy295))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy297 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_303_ne_315 (nb068_alphaDummy_306_ne_316 f) <|
  TAlphaVar.there nb068_alphaDummy_303_ne_311 (nb068_alphaDummy_306_ne_312 f) (TAlphaVar.here _ _ _)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0079`. -/
@[expose]
noncomputable def nb068SplitAlpha0079 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy288), (nb068AlphaDummy290 f)),
        ((nb068AlphaDummy287), (nb068AlphaDummy289 f)),
        ((nb068AlphaDummy293), (nb068AlphaDummy294 f)),
        ((nb068AlphaDummy291), (nb068AlphaDummy292 f)),
        ((nb068AlphaDummy284), (nb068AlphaDummy286 f)),
        ((nb068AlphaDummy283), (nb068AlphaDummy285 f)),
        ((nb068AlphaDummy281), (nb068AlphaDummy282 y f)),
        ((nb068AlphaDummy279), (nb068AlphaDummy280 y f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.classEq (Class.cv (nb068AlphaDummy287))
        (synCphi (Class.cv (nb068AlphaDummy288))))
      (Wff.classEq (Class.cv (nb068AlphaDummy289 f))
        (synCphi (Class.cv (nb068AlphaDummy290 f)))) :=
  (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there (freshVar_injective
          (((Class.cv (nb068AlphaDummy284))).fv ∪ ((Class.cv (nb068AlphaDummy283))).fv)
          (by decide)) (freshVar_injective (((Class.cv (nb068AlphaDummy286 f))).fv ∪
            ((Class.cv (nb068AlphaDummy285 f))).fv) (by decide)) (TAlphaVar.here _ _ _)))
    (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
              (TAlphaVar.there (show (nb068AlphaDummy288) ≠ (nb068AlphaDummy295) from (by
                    unfold nb068AlphaDummy295;
                    with_reducible
                      exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0298) 0))))
                (show (nb068AlphaDummy290 f) ≠ (nb068AlphaDummy297 f) from (by
                    unfold nb068AlphaDummy297;
                    with_reducible
                      exact
                        (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0299 f) 0))))
                (TAlphaVar.there (show (nb068AlphaDummy288) ≠ (nb068AlphaDummy296) from
                    (by
                      unfold nb068AlphaDummy296;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0298) 1))))
                  (show (nb068AlphaDummy290 f) ≠ (nb068AlphaDummy298 f) from (by
                      unfold nb068AlphaDummy298;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0299 f) 1))))
                  (TAlphaVar.here _ _ _))))) (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy288))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy290 f))).fv) (by decide))
                (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.imp (TAlphaWff.neg
                  (TAlphaWff.conj (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                      (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                              (TAlphaClass.cv (TAlphaVar.there
                                  (show (nb068AlphaDummy295) ≠ (nb068AlphaDummy302) from
                                    (by
                                      unfold nb068AlphaDummy302;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0302)
                                              1)))) (show
                                    (nb068AlphaDummy297 f) ≠ (nb068AlphaDummy305 f) from
                                    (by
                                      unfold nb068AlphaDummy305;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0303 f)
                                              1)))) (TAlphaVar.there (show
                                      (nb068AlphaDummy295) ≠ (nb068AlphaDummy301) from (by
                                        unfold nb068AlphaDummy301;
                                        with_reducible
                                          exact
                                            (Nat.ne_of_lt
                                              (mem_lt_freshVar (nb068_support_mem_0302)
                                                0)))) (show (nb068AlphaDummy297 f) ≠
                                        (nb068AlphaDummy304 f) from (by
                                        unfold nb068AlphaDummy304;
                                        with_reducible
                                          exact
                                            (Nat.ne_of_lt
                                              (mem_lt_freshVar (nb068_support_mem_0303 f)
                                                0)))) (TAlphaVar.there (show
                                        (nb068AlphaDummy295) ≠ (nb068AlphaDummy299) from
                                        (by
                                          unfold nb068AlphaDummy299;
                                          with_reducible
                                            exact
                                              (Nat.ne_of_lt
                                                (mem_lt_freshVar (nb068_support_mem_0300)
                                                  0)))) (show (nb068AlphaDummy297 f) ≠
        (nb068AlphaDummy300 f) from (by
                                          unfold nb068AlphaDummy300;
                                          with_reducible
                                            exact
                                              (Nat.ne_of_lt
                                                (mem_lt_freshVar
                                                  (nb068_support_mem_0301 f) 0))))
                                      (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex (TAlphaWff.conj
                                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                                  (TAlphaClass.reflOfClosed
                                    [((nb068AlphaDummy303), (nb068AlphaDummy306 f)),
                                      ((nb068AlphaDummy302), (nb068AlphaDummy305 f)),
                                      ((nb068AlphaDummy301), (nb068AlphaDummy304 f)),
                                      ((nb068AlphaDummy299), (nb068AlphaDummy300 f)),
                                      ((nb068AlphaDummy295), (nb068AlphaDummy297 f)),
                                      ((nb068AlphaDummy296), (nb068AlphaDummy298 f)),
                                      ((nb068AlphaDummy288), (nb068AlphaDummy290 f)),
                                      ((nb068AlphaDummy287), (nb068AlphaDummy289 f)),
                                      ((nb068AlphaDummy293), (nb068AlphaDummy294 f)),
                                      ((nb068AlphaDummy291), (nb068AlphaDummy292 f)),
                                      ((nb068AlphaDummy284), (nb068AlphaDummy286 f)),
                                      ((nb068AlphaDummy283), (nb068AlphaDummy285 f)),
                                      ((nb068AlphaDummy281), (nb068AlphaDummy282 y f)),
                                      ((nb068AlphaDummy279), (nb068AlphaDummy280 y f)),
                                      ((nb068AlphaDummy000), f),
                                      ((nb068AlphaDummy002), y),
                                      ((nb068AlphaDummy001), x), ((nb068AlphaDummy003),
                                        (nb068AlphaDummy004 x y f))]
                                    (synC1c) (by simp only [fv_syn_c1c])))
                                (TAlphaWff.neg (nb068SplitAlpha0078 x y f))))))))
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.there
                          (show (nb068AlphaDummy295) ≠ (nb068AlphaDummy299) from (by
                              unfold nb068AlphaDummy299;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0300) 0))))
                          (show (nb068AlphaDummy297 f) ≠ (nb068AlphaDummy300 f) from (by
                              unfold nb068AlphaDummy300;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0301 f) 0))))
                          (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                        [((nb068AlphaDummy299), (nb068AlphaDummy300 f)),
                          ((nb068AlphaDummy295), (nb068AlphaDummy297 f)),
                          ((nb068AlphaDummy296), (nb068AlphaDummy298 f)),
                          ((nb068AlphaDummy288), (nb068AlphaDummy290 f)),
                          ((nb068AlphaDummy287), (nb068AlphaDummy289 f)),
                          ((nb068AlphaDummy293), (nb068AlphaDummy294 f)),
                          ((nb068AlphaDummy291), (nb068AlphaDummy292 f)),
                          ((nb068AlphaDummy284), (nb068AlphaDummy286 f)),
                          ((nb068AlphaDummy283), (nb068AlphaDummy285 f)),
                          ((nb068AlphaDummy281), (nb068AlphaDummy282 y f)),
                          ((nb068AlphaDummy279), (nb068AlphaDummy280 y f)),
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
                  (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                      (TAlphaVar.there
                        (show (nb068AlphaDummy295) ≠ (nb068AlphaDummy299) from (by
                            unfold nb068AlphaDummy299;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0300) 0))))
                        (show (nb068AlphaDummy297 f) ≠ (nb068AlphaDummy300 f) from (by
                            unfold nb068AlphaDummy300;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0301 f) 0))))
                        (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem
                      (TAlphaClass.cv (TAlphaVar.there
                          (show (nb068AlphaDummy295) ≠ (nb068AlphaDummy299) from (by
                              unfold nb068AlphaDummy299;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0300) 0))))
                          (show (nb068AlphaDummy297 f) ≠ (nb068AlphaDummy300 f) from (by
                              unfold nb068AlphaDummy300;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0301 f) 0))))
                          (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                        [((nb068AlphaDummy299), (nb068AlphaDummy300 f)),
                          ((nb068AlphaDummy295), (nb068AlphaDummy297 f)),
                          ((nb068AlphaDummy296), (nb068AlphaDummy298 f)),
                          ((nb068AlphaDummy288), (nb068AlphaDummy290 f)),
                          ((nb068AlphaDummy287), (nb068AlphaDummy289 f)),
                          ((nb068AlphaDummy293), (nb068AlphaDummy294 f)),
                          ((nb068AlphaDummy291), (nb068AlphaDummy292 f)),
                          ((nb068AlphaDummy284), (nb068AlphaDummy286 f)),
                          ((nb068AlphaDummy283), (nb068AlphaDummy285 f)),
                          ((nb068AlphaDummy281), (nb068AlphaDummy282 y f)),
                          ((nb068AlphaDummy279), (nb068AlphaDummy280 y f)),
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synCnnc) (by simp only [fv_syn_cnnc]))))))))))))


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C068C001Part035`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0080`. -/
@[expose]
noncomputable def nb068SplitAlpha0080 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy303), (nb068AlphaDummy306 f)),
        ((nb068AlphaDummy302), (nb068AlphaDummy305 f)),
        ((nb068AlphaDummy301), (nb068AlphaDummy304 f)),
        ((nb068AlphaDummy299), (nb068AlphaDummy300 f)),
        ((nb068AlphaDummy295), (nb068AlphaDummy297 f)),
        ((nb068AlphaDummy296), (nb068AlphaDummy298 f)),
        ((nb068AlphaDummy321), (nb068AlphaDummy322 f)),
        ((nb068AlphaDummy319), (nb068AlphaDummy320 f)),
        ((nb068AlphaDummy288), (nb068AlphaDummy290 f)),
        ((nb068AlphaDummy287), (nb068AlphaDummy289 f)),
        ((nb068AlphaDummy317), (nb068AlphaDummy318 f)),
        ((nb068AlphaDummy291), (nb068AlphaDummy292 f)),
        ((nb068AlphaDummy284), (nb068AlphaDummy286 f)),
        ((nb068AlphaDummy283), (nb068AlphaDummy285 f)),
        ((nb068AlphaDummy281), (nb068AlphaDummy282 y f)),
        ((nb068AlphaDummy279), (nb068AlphaDummy280 y f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy302)) (Class.cv (nb068AlphaDummy303)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy301))
            (synCun (Class.cv (nb068AlphaDummy302)) (Class.cv (nb068AlphaDummy303))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy305 f))
            (Class.cv (nb068AlphaDummy306 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy304 f))
            (synCun (Class.cv (nb068AlphaDummy305 f))
              (Class.cv (nb068AlphaDummy306 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_302_ne_309 (nb068_alphaDummy_305_ne_310 f) <|
              TAlphaVar.there nb068_alphaDummy_302_ne_307 (nb068_alphaDummy_305_ne_308 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy295))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy297 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_303_ne_309 (nb068_alphaDummy_306_ne_310 f) <|
          TAlphaVar.there nb068_alphaDummy_303_ne_307 (nb068_alphaDummy_306_ne_308 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy295))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy297 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy295))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy297 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_302_ne_313 (nb068_alphaDummy_305_ne_314 f) <|
      TAlphaVar.there nb068_alphaDummy_302_ne_311 (nb068_alphaDummy_305_ne_312 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy295))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy297 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_303_ne_315 (nb068_alphaDummy_306_ne_316 f) <|
  TAlphaVar.there nb068_alphaDummy_303_ne_311 (nb068_alphaDummy_306_ne_312 f) (TAlphaVar.here _ _ _)

theorem nb068_alphaDummy_288_ne_295 : nb068AlphaDummy288 ≠ nb068AlphaDummy295 := by
  unfold nb068AlphaDummy295
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0298 0)

theorem nb068_alphaDummy_290_ne_297 (f : Var) :
    (nb068AlphaDummy290 f) ≠ (nb068AlphaDummy297 f) := by
  unfold nb068AlphaDummy297
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0299 f) 0)

theorem nb068_alphaDummy_288_ne_296 : nb068AlphaDummy288 ≠ nb068AlphaDummy296 := by
  unfold nb068AlphaDummy296
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0298 1)

theorem nb068_alphaDummy_290_ne_298 (f : Var) :
    (nb068AlphaDummy290 f) ≠ (nb068AlphaDummy298 f) := by
  unfold nb068AlphaDummy298
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0299 f) 1)

theorem nb068_alphaDummy_288_ne_321 : nb068AlphaDummy288 ≠ nb068AlphaDummy321 := by
  unfold nb068AlphaDummy321
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0328 0)

theorem nb068_alphaDummy_290_ne_322 (f : Var) :
    (nb068AlphaDummy290 f) ≠ (nb068AlphaDummy322 f) := by
  unfold nb068AlphaDummy322
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0329 f) 0)

theorem nb068_alphaDummy_288_ne_319 : nb068AlphaDummy288 ≠ nb068AlphaDummy319 := by
  unfold nb068AlphaDummy319
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0326 0)

theorem nb068_alphaDummy_290_ne_320 (f : Var) :
    (nb068AlphaDummy290 f) ≠ (nb068AlphaDummy320 f) := by
  unfold nb068AlphaDummy320
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0327 f) 0)

theorem nb068_alphaDummy_295_ne_302 : nb068AlphaDummy295 ≠ nb068AlphaDummy302 := by
  unfold nb068AlphaDummy302
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0302 1)

theorem nb068_alphaDummy_297_ne_305 (f : Var) :
    (nb068AlphaDummy297 f) ≠ (nb068AlphaDummy305 f) := by
  unfold nb068AlphaDummy305
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0303 f) 1)

theorem nb068_alphaDummy_295_ne_301 : nb068AlphaDummy295 ≠ nb068AlphaDummy301 := by
  unfold nb068AlphaDummy301
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0302 0)

theorem nb068_alphaDummy_297_ne_304 (f : Var) :
    (nb068AlphaDummy297 f) ≠ (nb068AlphaDummy304 f) := by
  unfold nb068AlphaDummy304
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0303 f) 0)

theorem nb068_alphaDummy_295_ne_299 : nb068AlphaDummy295 ≠ nb068AlphaDummy299 := by
  unfold nb068AlphaDummy299
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0300 0)

theorem nb068_alphaDummy_297_ne_300 (f : Var) :
    (nb068AlphaDummy297 f) ≠ (nb068AlphaDummy300 f) := by
  unfold nb068AlphaDummy300
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0301 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0081`. -/
@[expose]
noncomputable def nb068SplitAlpha0081 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy295), (nb068AlphaDummy297 f)),
        ((nb068AlphaDummy296), (nb068AlphaDummy298 f)),
        ((nb068AlphaDummy321), (nb068AlphaDummy322 f)),
        ((nb068AlphaDummy319), (nb068AlphaDummy320 f)),
        ((nb068AlphaDummy288), (nb068AlphaDummy290 f)),
        ((nb068AlphaDummy287), (nb068AlphaDummy289 f)),
        ((nb068AlphaDummy317), (nb068AlphaDummy318 f)),
        ((nb068AlphaDummy291), (nb068AlphaDummy292 f)),
        ((nb068AlphaDummy284), (nb068AlphaDummy286 f)),
        ((nb068AlphaDummy283), (nb068AlphaDummy285 f)),
        ((nb068AlphaDummy281), (nb068AlphaDummy282 y f)),
        ((nb068AlphaDummy279), (nb068AlphaDummy280 y f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy295))
          (Class.cv (nb068AlphaDummy288))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy296))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy295)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy295)) (synC1c))
              (Class.cv (nb068AlphaDummy295))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy297 f))
          (Class.cv (nb068AlphaDummy290 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy298 f))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy297 f)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy297 f)) (synC1c))
              (Class.cv (nb068AlphaDummy297 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_288_ne_295 (nb068_alphaDummy_290_ne_297 f) <|
      TAlphaVar.there nb068_alphaDummy_288_ne_296 (nb068_alphaDummy_290_ne_298 f) <|
      TAlphaVar.there nb068_alphaDummy_288_ne_321 (nb068_alphaDummy_290_ne_322 f) <|
      TAlphaVar.there nb068_alphaDummy_288_ne_319 (nb068_alphaDummy_290_ne_320 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy288))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy290 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_295_ne_302 (nb068_alphaDummy_297_ne_305 f) <|
              TAlphaVar.there nb068_alphaDummy_295_ne_301 (nb068_alphaDummy_297_ne_304 f) <|
              TAlphaVar.there nb068_alphaDummy_295_ne_299 (nb068_alphaDummy_297_ne_300 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (nb068SplitAlpha0080 x y f)) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_295_ne_299 (nb068_alphaDummy_297_ne_300 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_295_ne_299 (nb068_alphaDummy_297_ne_300 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_295_ne_299 (nb068_alphaDummy_297_ne_300 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb068_alphaDummy_283_ne_288 : nb068AlphaDummy283 ≠ nb068AlphaDummy288 := by
  unfold nb068AlphaDummy288
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0320 1)

theorem nb068_alphaDummy_285_ne_290 (f : Var) :
    (nb068AlphaDummy285 f) ≠ (nb068AlphaDummy290 f) := by
  unfold nb068AlphaDummy290
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0322 f) 1)

theorem nb068_alphaDummy_283_ne_287 : nb068AlphaDummy283 ≠ nb068AlphaDummy287 := by
  unfold nb068AlphaDummy287
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0320 0)

theorem nb068_alphaDummy_285_ne_289 (f : Var) :
    (nb068AlphaDummy285 f) ≠ (nb068AlphaDummy289 f) := by
  unfold nb068AlphaDummy289
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0322 f) 0)

theorem nb068_alphaDummy_283_ne_317 : nb068AlphaDummy283 ≠ nb068AlphaDummy317 := by
  unfold nb068AlphaDummy317
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0324 0)

theorem nb068_alphaDummy_285_ne_318 (f : Var) :
    (nb068AlphaDummy285 f) ≠ (nb068AlphaDummy318 f) := by
  unfold nb068AlphaDummy318
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0325 f) 0)

theorem nb068_alphaDummy_283_ne_291 : nb068AlphaDummy283 ≠ nb068AlphaDummy291 := by
  unfold nb068AlphaDummy291
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0321 0)

theorem nb068_alphaDummy_285_ne_292 (f : Var) :
    (nb068AlphaDummy285 f) ≠ (nb068AlphaDummy292 f) := by
  unfold nb068AlphaDummy292
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0323 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0082`. -/
@[expose]
noncomputable def nb068SplitAlpha0082 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy317), (nb068AlphaDummy318 f)),
        ((nb068AlphaDummy291), (nb068AlphaDummy292 f)),
        ((nb068AlphaDummy284), (nb068AlphaDummy286 f)),
        ((nb068AlphaDummy283), (nb068AlphaDummy285 f)),
        ((nb068AlphaDummy281), (nb068AlphaDummy282 y f)),
        ((nb068AlphaDummy279), (nb068AlphaDummy280 y f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy317))
          (Class.cab (nb068AlphaDummy287)
            (synWrex (nb068AlphaDummy288) (Class.cv (nb068AlphaDummy283))
              (Wff.classEq (Class.cv (nb068AlphaDummy287))
                (synCun (synCphi (Class.cv (nb068AlphaDummy288))) (synCsn (synC0c)))))))
        (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy317))
            (Class.cab (nb068AlphaDummy287)
              (synWrex (nb068AlphaDummy288) (Class.cv (nb068AlphaDummy283))
                (Wff.classEq (Class.cv (nb068AlphaDummy287))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy288)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy318 f))
          (Class.cab (nb068AlphaDummy289 f)
            (synWrex (nb068AlphaDummy290 f) (Class.cv (nb068AlphaDummy285 f))
              (Wff.classEq (Class.cv (nb068AlphaDummy289 f))
                (synCun (synCphi (Class.cv (nb068AlphaDummy290 f)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy318 f))
            (Class.cab (nb068AlphaDummy289 f)
              (synWrex (nb068AlphaDummy290 f) (Class.cv (nb068AlphaDummy285 f))
                (Wff.classEq (Class.cv (nb068AlphaDummy289 f))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy290 f)))
                    (synCsn (synC0c))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_283_ne_288 (nb068_alphaDummy_285_ne_290 f) <|
      TAlphaVar.there nb068_alphaDummy_283_ne_287 (nb068_alphaDummy_285_ne_289 f) <|
      TAlphaVar.there nb068_alphaDummy_283_ne_317 (nb068_alphaDummy_285_ne_318 f) <|
      TAlphaVar.there nb068_alphaDummy_283_ne_291 (nb068_alphaDummy_285_ne_292 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy000))).fv ∪ ((synCvv)).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv ∪ ((synCvv)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy284))).fv ∪ ((Class.cv
            (nb068AlphaDummy283))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy286 f))).fv ∪ ((Class.cv (nb068AlphaDummy285
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (nb068SplitAlpha0081 x y f))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb068_alphaDummy_284_ne_288 : nb068AlphaDummy284 ≠ nb068AlphaDummy288 := by
  unfold nb068AlphaDummy288
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0292 1)

theorem nb068_alphaDummy_286_ne_290 (f : Var) :
    (nb068AlphaDummy286 f) ≠ (nb068AlphaDummy290 f) := by
  unfold nb068AlphaDummy290
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0294 f) 1)

theorem nb068_alphaDummy_284_ne_287 : nb068AlphaDummy284 ≠ nb068AlphaDummy287 := by
  unfold nb068AlphaDummy287
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0292 0)

theorem nb068_alphaDummy_286_ne_289 (f : Var) :
    (nb068AlphaDummy286 f) ≠ (nb068AlphaDummy289 f) := by
  unfold nb068AlphaDummy289
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0294 f) 0)

theorem nb068_alphaDummy_284_ne_293 : nb068AlphaDummy284 ≠ nb068AlphaDummy293 := by
  unfold nb068AlphaDummy293
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0296 0)

theorem nb068_alphaDummy_286_ne_294 (f : Var) :
    (nb068AlphaDummy286 f) ≠ (nb068AlphaDummy294 f) := by
  unfold nb068AlphaDummy294
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0297 f) 0)

theorem nb068_alphaDummy_284_ne_291 : nb068AlphaDummy284 ≠ nb068AlphaDummy291 := by
  unfold nb068AlphaDummy291
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0293 0)

theorem nb068_alphaDummy_286_ne_292 (f : Var) :
    (nb068AlphaDummy286 f) ≠ (nb068AlphaDummy292 f) := by
  unfold nb068AlphaDummy292
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0295 f) 0)

theorem nb068_alphaDummy_000_ne_284 : nb068AlphaDummy000 ≠ nb068AlphaDummy284 := by
  unfold nb068AlphaDummy284
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0334 1)

theorem nb068_alphaDummy_f_ne_286 (f : Var) : f ≠ (nb068AlphaDummy286 f) := by
  unfold nb068AlphaDummy286
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0335 f) 1)

theorem nb068_alphaDummy_000_ne_283 : nb068AlphaDummy000 ≠ nb068AlphaDummy283 := by
  unfold nb068AlphaDummy283
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0334 0)

theorem nb068_alphaDummy_f_ne_285 (f : Var) : f ≠ (nb068AlphaDummy285 f) := by
  unfold nb068AlphaDummy285
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0335 f) 0)

theorem nb068_alphaDummy_000_ne_281 : nb068AlphaDummy000 ≠ nb068AlphaDummy281 := by
  unfold nb068AlphaDummy281
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0332 0)

theorem nb068_alphaDummy_f_ne_282 (y f : Var) : f ≠ (nb068AlphaDummy282 y f) := by
  unfold nb068AlphaDummy282
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0333 y f) 0)

theorem nb068_alphaDummy_000_ne_279 : nb068AlphaDummy000 ≠ nb068AlphaDummy279 := by
  unfold nb068AlphaDummy279
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0330 0)

theorem nb068_alphaDummy_f_ne_280 (y f : Var) : f ≠ (nb068AlphaDummy280 y f) := by
  unfold nb068AlphaDummy280
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0331 y f) 0)

theorem nb068_alphaDummy_002_ne_281 : nb068AlphaDummy002 ≠ nb068AlphaDummy281 := by
  unfold nb068AlphaDummy281
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0338 0)

theorem nb068_alphaDummy_y_ne_282 (y f : Var) : y ≠ (nb068AlphaDummy282 y f) := by
  unfold nb068AlphaDummy282
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0339 y f) 0)

theorem nb068_alphaDummy_002_ne_279 : nb068AlphaDummy002 ≠ nb068AlphaDummy279 := by
  unfold nb068AlphaDummy279
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0336 0)

theorem nb068_alphaDummy_y_ne_280 (y f : Var) : y ≠ (nb068AlphaDummy280 y f) := by
  unfold nb068AlphaDummy280
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0337 y f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0083`. -/
@[expose]
noncomputable def nb068SplitAlpha0083 (x : Var) (y : Var) (f : Var) (dv_f_y : f ≠ y) :
    TAlphaWff
      [((nb068AlphaDummy279), (nb068AlphaDummy280 y f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy279))
          (synCnin (synCrn (Class.cv (nb068AlphaDummy000)))
            (Class.cv (nb068AlphaDummy002)))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy279))
            (synCnin (synCrn (Class.cv (nb068AlphaDummy000)))
              (Class.cv (nb068AlphaDummy002))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy280 y f))
          (synCnin (synCrn (Class.cv f)) (Class.cv y))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy280 y f))
            (synCnin (synCrn (Class.cv f)) (Class.cv y))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb068_alphaDummy_284_ne_288 (nb068_alphaDummy_286_ne_290 f) <|
                  TAlphaVar.there nb068_alphaDummy_284_ne_287 (nb068_alphaDummy_286_ne_289 f) <|
                  TAlphaVar.there nb068_alphaDummy_284_ne_293 (nb068_alphaDummy_286_ne_294 f) <|
                  TAlphaVar.there nb068_alphaDummy_284_ne_291 (nb068_alphaDummy_286_ne_292 f) <|
                  TAlphaVar.here _ _ _)
                (nb068SplitAlpha0079 x y f)) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb068SplitAlpha0082 x y f))) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_000_ne_284 (nb068_alphaDummy_f_ne_286 f) <|
      TAlphaVar.there nb068_alphaDummy_000_ne_283 (nb068_alphaDummy_f_ne_285 f) <|
      TAlphaVar.there nb068_alphaDummy_000_ne_281 (nb068_alphaDummy_f_ne_282 y f) <|
      TAlphaVar.there nb068_alphaDummy_000_ne_279 (nb068_alphaDummy_f_ne_280 y f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cv <| TAlphaVar.there nb068_alphaDummy_002_ne_281 (nb068_alphaDummy_y_ne_282 y f) <|
  TAlphaVar.there nb068_alphaDummy_002_ne_279 (nb068_alphaDummy_y_ne_280 y f) <|
  TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) (Ne.symm dv_f_y) <|
  TAlphaVar.here _ _ _

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0084`. -/
@[expose]
noncomputable def nb068SplitAlpha0084 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy303), (nb068AlphaDummy306 f)),
        ((nb068AlphaDummy302), (nb068AlphaDummy305 f)),
        ((nb068AlphaDummy301), (nb068AlphaDummy304 f)),
        ((nb068AlphaDummy299), (nb068AlphaDummy300 f)),
        ((nb068AlphaDummy295), (nb068AlphaDummy297 f)),
        ((nb068AlphaDummy296), (nb068AlphaDummy298 f)),
        ((nb068AlphaDummy288), (nb068AlphaDummy290 f)),
        ((nb068AlphaDummy287), (nb068AlphaDummy289 f)),
        ((nb068AlphaDummy293), (nb068AlphaDummy294 f)),
        ((nb068AlphaDummy291), (nb068AlphaDummy292 f)),
        ((nb068AlphaDummy284), (nb068AlphaDummy286 f)),
        ((nb068AlphaDummy283), (nb068AlphaDummy285 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy302)) (Class.cv (nb068AlphaDummy303)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy301))
            (synCun (Class.cv (nb068AlphaDummy302)) (Class.cv (nb068AlphaDummy303))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy305 f))
            (Class.cv (nb068AlphaDummy306 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy304 f))
            (synCun (Class.cv (nb068AlphaDummy305 f))
              (Class.cv (nb068AlphaDummy306 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_302_ne_309 (nb068_alphaDummy_305_ne_310 f) <|
              TAlphaVar.there nb068_alphaDummy_302_ne_307 (nb068_alphaDummy_305_ne_308 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy295))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy297 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_303_ne_309 (nb068_alphaDummy_306_ne_310 f) <|
          TAlphaVar.there nb068_alphaDummy_303_ne_307 (nb068_alphaDummy_306_ne_308 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy295))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy297 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy295))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy297 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_302_ne_313 (nb068_alphaDummy_305_ne_314 f) <|
      TAlphaVar.there nb068_alphaDummy_302_ne_311 (nb068_alphaDummy_305_ne_312 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy295))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy297 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_303_ne_315 (nb068_alphaDummy_306_ne_316 f) <|
  TAlphaVar.there nb068_alphaDummy_303_ne_311 (nb068_alphaDummy_306_ne_312 f) (TAlphaVar.here _ _ _)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
