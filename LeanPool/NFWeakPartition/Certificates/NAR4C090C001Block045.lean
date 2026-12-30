/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C090C001Block044

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C090C001Part121`. -/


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

/-- Left side of the implication certified by `nb090SplitAlpha0098`. -/
@[expose]
noncomputable def nb090SplitAlpha0098Left (v u : Var) (A : Class) (h : Var) (dv_h_u : h ≠ u)
    (dv_h_v : h ≠ v) (dv_u_v : u ≠ v) :
    TAlphaWff [((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v), ((nb090AlphaDummy001 A),
      u), ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (synWf1o (Class.cv (nb090AlphaDummy000 A)) (synCfv (synC2nd)
      (Class.cv (nb090AlphaDummy001 A))) (synCfv (synC2nd) (Class.cv (nb090AlphaDummy002 A))))
      (synWf1o (Class.cv h) (synCfv (synC2nd) (Class.cv u)) (synCfv (synC2nd) (Class.cv v))) :=
  TAlphaWff.conj (TAlphaWff.neg (nb090SplitAlpha0077 v u A h dv_h_u dv_h_v dv_u_v)) <|
  TAlphaWff.conj
    (TAlphaWff.conj (nb090SplitAlpha0022 v u A h) <| TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb090SplitAlpha0023 v u A h) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex (TAlphaWff.neg (nb090SplitAlpha0024 v u A h))) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb090_alphaDummy_130_ne_133 A))
                    (Ne.symm (nb090_alphaDummy_132_ne_134 h)) <| TAlphaVar.there
                    (Ne.symm (nb090_alphaDummy_129_ne_133 A))
                    (Ne.symm (nb090_alphaDummy_131_ne_134 h)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0025 v u A h))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_130_ne_136 A) (nb090_alphaDummy_132_ne_138 h) <|
                  TAlphaVar.there (nb090_alphaDummy_130_ne_135 A) (nb090_alphaDummy_132_ne_137 h) <|
                  TAlphaVar.there (nb090_alphaDummy_130_ne_165 A) (nb090_alphaDummy_132_ne_166 h) <|
                  TAlphaVar.there (nb090_alphaDummy_130_ne_139 A) (nb090_alphaDummy_132_ne_140 h) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb090SplitAlpha0026 v u A h) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
                (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0027 v u A h))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_129_ne_172 A) (nb090_alphaDummy_131_ne_174 h) <|
                  TAlphaVar.there (nb090_alphaDummy_129_ne_171 A) (nb090_alphaDummy_131_ne_173 h) <|
                  TAlphaVar.there (nb090_alphaDummy_129_ne_201 A) (nb090_alphaDummy_131_ne_202 h) <|
                  TAlphaVar.there (nb090_alphaDummy_129_ne_175 A) (nb090_alphaDummy_131_ne_176 h) <|
                  TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb090SplitAlpha0028 v u A h) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
                (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_000_ne_130 A) (nb090_alphaDummy_h_ne_132 h) <|
          TAlphaVar.there (nb090_alphaDummy_000_ne_129 A) (nb090_alphaDummy_h_ne_131 h) <|
          TAlphaVar.there (nb090_alphaDummy_000_ne_133 A) (nb090_alphaDummy_h_ne_134 h) <|
          TAlphaVar.there (nb090_alphaDummy_000_ne_244 A) (nb090_alphaDummy_h_ne_246 h) <|
          TAlphaVar.there (nb090_alphaDummy_000_ne_243 A) (nb090_alphaDummy_h_ne_245 h) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.objMem
            (TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cab <| TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0029 v u A h dv_h_u dv_u_v))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_283_ne_292 A) (nb090_alphaDummy_284_ne_294 u) <|
                  TAlphaVar.there (nb090_alphaDummy_283_ne_291 A) (nb090_alphaDummy_284_ne_293 u) <|
                  TAlphaVar.there (nb090_alphaDummy_283_ne_321 A) (nb090_alphaDummy_284_ne_322 u) <|
                  TAlphaVar.there (nb090_alphaDummy_283_ne_295 A) (nb090_alphaDummy_284_ne_296 u) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0030 v u A h)))) <|
          TAlphaClass.reflOfReflOn _ (synC2nd) (nb090WppRefl0108 v u A h)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_285_ne_327 A) (nb090_alphaDummy_286_ne_328 u) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb090SplitAlpha0035 v u A h) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex (TAlphaWff.neg (nb090SplitAlpha0036 v u A h))) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_000_ne_334 A) (nb090_alphaDummy_h_ne_336 h) <|
      TAlphaVar.there (nb090_alphaDummy_000_ne_333 A) (nb090_alphaDummy_h_ne_335 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.objMem
        (TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.classEq
    (TAlphaClass.cab <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0078 v u A h dv_h_v))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_373_ne_382 A) (nb090_alphaDummy_374_ne_384 v) <|
              TAlphaVar.there (nb090_alphaDummy_373_ne_381 A) (nb090_alphaDummy_374_ne_383 v) <|
              TAlphaVar.there (nb090_alphaDummy_373_ne_411 A) (nb090_alphaDummy_374_ne_412 v) <|
              TAlphaVar.there (nb090_alphaDummy_373_ne_385 A) (nb090_alphaDummy_374_ne_386 v) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0079 v u A h))) <|
      TAlphaClass.reflOfReflOn _ (synC2nd) (nb090WppRefl0267 v u A h)) <| TAlphaClass.cab <|
  TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there (nb090_alphaDummy_375_ne_417 A) (nb090_alphaDummy_376_ne_418 v) <|
  TAlphaVar.here _ _ _

/-- Right side of the implication certified by `nb090SplitAlpha0098`. -/
@[expose]
noncomputable def nb090SplitAlpha0098Right (v u : Var) (A : Class) (h : Var) (dv_h_u : h ≠ u)
    (dv_h_v : h ≠ v) (dv_u_v : u ≠ v) :
    TAlphaWff [((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v), ((nb090AlphaDummy001 A),
      u), ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.neg (synWral (nb090AlphaDummy041 A) (synCfv (synC2nd) (Class.cv (nb090AlphaDummy001 A)))
      (synWral (nb090AlphaDummy042 A) (synCfv (synC2nd) (Class.cv (nb090AlphaDummy001 A)))
      (synWb (synWbr (Class.cv (nb090AlphaDummy041 A)) (synCfv (synC1st)
      (Class.cv (nb090AlphaDummy001 A))) (Class.cv (nb090AlphaDummy042 A)))
      (synWbr (synCfv (Class.cv (nb090AlphaDummy000 A)) (Class.cv (nb090AlphaDummy041 A)))
      (synCfv (synC1st) (Class.cv (nb090AlphaDummy002 A))) (synCfv (Class.cv (nb090AlphaDummy000 A))
      (Class.cv (nb090AlphaDummy042 A)))))))) (Wff.neg (synWral (nb090AlphaDummy043 v u h)
      (synCfv (synC2nd) (Class.cv u)) (synWral (nb090AlphaDummy044 v u h) (synCfv (synC2nd)
      (Class.cv u)) (synWb (synWbr (Class.cv (nb090AlphaDummy043 v u h)) (synCfv (synC1st)
      (Class.cv u)) (Class.cv (nb090AlphaDummy044 v u h))) (synWbr (synCfv (Class.cv h)
      (Class.cv (nb090AlphaDummy043 v u h))) (synCfv (synC1st) (Class.cv v)) (synCfv (Class.cv h)
      (Class.cv (nb090AlphaDummy044 v u h)))))))) :=
  TAlphaWff.neg <| TAlphaWff.all <| TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.objMem
            (TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cab <| TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0080 v u A h dv_h_u dv_u_v))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_283_ne_292 A) (nb090_alphaDummy_284_ne_294 u) <|
                  TAlphaVar.there (nb090_alphaDummy_283_ne_291 A) (nb090_alphaDummy_284_ne_293 u) <|
                  TAlphaVar.there (nb090_alphaDummy_283_ne_321 A) (nb090_alphaDummy_284_ne_322 u) <|
                  TAlphaVar.there (nb090_alphaDummy_283_ne_295 A) (nb090_alphaDummy_284_ne_296 u) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb090SplitAlpha0081 v u A h) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
                (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <|
          TAlphaClass.reflOfReflOn _ (synC2nd) (nb090WppRefl0275 v u A h)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_285_ne_327 A) (nb090_alphaDummy_286_ne_328 u) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.all <| TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.objMem
            (TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cab <| TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0082 v u A h dv_h_u dv_u_v))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_283_ne_292 A) (nb090_alphaDummy_284_ne_294 u) <|
                  TAlphaVar.there (nb090_alphaDummy_283_ne_291 A) (nb090_alphaDummy_284_ne_293 u) <|
                  TAlphaVar.there (nb090_alphaDummy_283_ne_321 A) (nb090_alphaDummy_284_ne_322 u) <|
                  TAlphaVar.there (nb090_alphaDummy_283_ne_295 A) (nb090_alphaDummy_284_ne_296 u) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0083 v u A h))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
                (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <|
          TAlphaClass.reflOfReflOn _ (synC2nd) (nb090WppRefl0283 v u A h)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_285_ne_327 A) (nb090_alphaDummy_286_ne_328 u) <|
      TAlphaVar.here _ _ _) <|
  TAlphaWff.conj (nb090SplitAlpha0096 v u A h dv_h_u dv_h_v dv_u_v)
    (nb090SplitAlpha0097 v u A h dv_h_u dv_h_v dv_u_v)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0098`. -/
@[expose]
noncomputable def nb090SplitAlpha0098 (v : Var) (u : Var) (A : Class) (h : Var)
    (dv_h_u : h ≠ u) (dv_h_v : h ≠ v) (dv_u_v : u ≠ v) :
    TAlphaWff
      [((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (synWf1o (Class.cv (nb090AlphaDummy000 A))
          (synCfv (synC2nd) (Class.cv (nb090AlphaDummy001 A)))
          (synCfv (synC2nd) (Class.cv (nb090AlphaDummy002 A)))) (Wff.neg
          (synWral (nb090AlphaDummy041 A)
            (synCfv (synC2nd) (Class.cv (nb090AlphaDummy001 A)))
            (synWral (nb090AlphaDummy042 A)
              (synCfv (synC2nd) (Class.cv (nb090AlphaDummy001 A))) (synWb
                (synWbr (Class.cv (nb090AlphaDummy041 A))
                  (synCfv (synC1st) (Class.cv (nb090AlphaDummy001 A)))
                  (Class.cv (nb090AlphaDummy042 A))) (synWbr
                  (synCfv (Class.cv (nb090AlphaDummy000 A))
                    (Class.cv (nb090AlphaDummy041 A)))
                  (synCfv (synC1st) (Class.cv (nb090AlphaDummy002 A)))
                  (synCfv (Class.cv (nb090AlphaDummy000 A))
                    (Class.cv (nb090AlphaDummy042 A)))))))))
      (Wff.imp (synWf1o (Class.cv h) (synCfv (synC2nd) (Class.cv u))
          (synCfv (synC2nd) (Class.cv v))) (Wff.neg
          (synWral (nb090AlphaDummy043 v u h) (synCfv (synC2nd) (Class.cv u))
            (synWral (nb090AlphaDummy044 v u h) (synCfv (synC2nd) (Class.cv u)) (synWb
                (synWbr (Class.cv (nb090AlphaDummy043 v u h))
                  (synCfv (synC1st) (Class.cv u)) (Class.cv (nb090AlphaDummy044 v u h)))
                (synWbr (synCfv (Class.cv h) (Class.cv (nb090AlphaDummy043 v u h)))
                  (synCfv (synC1st) (Class.cv v))
                  (synCfv (Class.cv h) (Class.cv (nb090AlphaDummy044 v u h))))))))) :=
  TAlphaWff.imp
    (nb090SplitAlpha0098Left v u A h dv_h_u dv_h_v dv_u_v)
    (nb090SplitAlpha0098Right v u A h dv_h_u dv_h_v dv_u_v)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part122`. -/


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

theorem nb090_alphaDummy_002_ne_003 (A : Class) :
    (nb090AlphaDummy002 A) ≠ (nb090AlphaDummy003 A) := by
  unfold nb090AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0002 A) 0)

theorem nb090_alphaDummy_v_ne_004 (v u : Var) (A : Class) (h : Var) :
    v ≠ (nb090AlphaDummy004 v u A h) := by
  unfold nb090AlphaDummy004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0003 v u A h) 0)

theorem nb090_alphaDummy_001_ne_003 (A : Class) :
    (nb090AlphaDummy001 A) ≠ (nb090AlphaDummy003 A) := by
  unfold nb090AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0000 A) 0)

theorem nb090_alphaDummy_u_ne_004 (v u : Var) (A : Class) (h : Var) :
    u ≠ (nb090AlphaDummy004 v u A h) := by
  unfold nb090AlphaDummy004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0001 v u A h) 0)

theorem nb090_alphaDummy_001_ne_006 (A : Class) :
    (nb090AlphaDummy001 A) ≠ (nb090AlphaDummy006 A) := by
  unfold nb090AlphaDummy006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0004 A) 1)

theorem nb090_alphaDummy_u_ne_008 (v u : Var) : u ≠ (nb090AlphaDummy008 v u) := by
  unfold nb090AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0006 v u) 1)

theorem nb090_alphaDummy_001_ne_005 (A : Class) :
    (nb090AlphaDummy001 A) ≠ (nb090AlphaDummy005 A) := by
  unfold nb090AlphaDummy005
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0004 A) 0)

theorem nb090_alphaDummy_u_ne_007 (v u : Var) : u ≠ (nb090AlphaDummy007 v u) := by
  unfold nb090AlphaDummy007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0006 v u) 0)

theorem nb090_alphaDummy_001_ne_011 (A : Class) :
    (nb090AlphaDummy001 A) ≠ (nb090AlphaDummy011 A) := by
  unfold nb090AlphaDummy011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0008 A) 0)

theorem nb090_alphaDummy_u_ne_012 (v u : Var) : u ≠ (nb090AlphaDummy012 v u) := by
  unfold nb090AlphaDummy012
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0009 v u) 0)

theorem nb090_alphaDummy_001_ne_009 (A : Class) :
    (nb090AlphaDummy001 A) ≠ (nb090AlphaDummy009 A) := by
  unfold nb090AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0005 A) 0)

theorem nb090_alphaDummy_u_ne_010 (v u : Var) : u ≠ (nb090AlphaDummy010 v u) := by
  unfold nb090AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0007 v u) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0099`. -/
@[expose]
noncomputable def nb090SplitAlpha0099 (v : Var) (u : Var) (A : Class) (h : Var)
    (dv_A_u : u ∉ A.fv) (dv_A_v : v ∉ A.fv) (dv_h_u : h ≠ u) (dv_h_v : h ≠ v)
    (dv_u_v : u ≠ v) :
    TAlphaWff
      [((nb090AlphaDummy002 A), v), ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classEq (Class.cv (nb090AlphaDummy003 A))
          (synCop (Class.cv (nb090AlphaDummy001 A)) (Class.cv (nb090AlphaDummy002 A))))
        (Wff.neg (synWa
            (synWa (Wff.classMem (Class.cv (nb090AlphaDummy001 A)) (synChwcodes A))
              (Wff.classMem (Class.cv (nb090AlphaDummy002 A)) (synChwcodes A)))
            (synWex (nb090AlphaDummy000 A) (synWiso (Class.cv (nb090AlphaDummy000 A))
                (synCfv (synC1st) (Class.cv (nb090AlphaDummy001 A)))
                (synCfv (synC1st) (Class.cv (nb090AlphaDummy002 A)))
                (synCfv (synC2nd) (Class.cv (nb090AlphaDummy001 A)))
                (synCfv (synC2nd) (Class.cv (nb090AlphaDummy002 A))))))))
      (Wff.imp (Wff.classEq (Class.cv (nb090AlphaDummy004 v u A h))
          (synCop (Class.cv u) (Class.cv v))) (Wff.neg (synWa
            (synWa (Wff.classMem (Class.cv u) (synChwcodes A))
              (Wff.classMem (Class.cv v) (synChwcodes A))) (synWex h
              (synWiso (Class.cv h) (synCfv (synC1st) (Class.cv u))
                (synCfv (synC1st) (Class.cv v)) (synCfv (synC2nd) (Class.cv u))
                (synCfv (synC2nd) (Class.cv v))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb090_alphaDummy_002_ne_003 A))
            (Ne.symm (nb090_alphaDummy_v_ne_004 v u A h)) <| TAlphaVar.there
            (Ne.symm (nb090_alphaDummy_001_ne_003 A))
            (Ne.symm (nb090_alphaDummy_u_ne_004 v u A h)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_001_ne_006 A) (nb090_alphaDummy_u_ne_008 v u) <|
              TAlphaVar.there (nb090_alphaDummy_001_ne_005 A) (nb090_alphaDummy_u_ne_007 v u) <|
              TAlphaVar.there (nb090_alphaDummy_001_ne_011 A) (nb090_alphaDummy_u_ne_012 v u) <|
              TAlphaVar.there (nb090_alphaDummy_001_ne_009 A) (nb090_alphaDummy_u_ne_010 v u) <|
              TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_u_v <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy001 A))).fv ∪ ((Class.cv
                    (nb090AlphaDummy002 A))).fv) (by decide))
                (freshVar_injective (((Class.cv u)).fv ∪ ((Class.cv v)).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_006_ne_013 A) (nb090_alphaDummy_008_ne_015 v u) <|
              TAlphaVar.there (nb090_alphaDummy_006_ne_014 A) (nb090_alphaDummy_008_ne_016 v u) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy006 A))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy008 v u))).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
            (TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.ex <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_013_ne_020 A)
                        (nb090_alphaDummy_015_ne_023 v u) <| TAlphaVar.there
                        (nb090_alphaDummy_013_ne_019 A) (nb090_alphaDummy_015_ne_022 v u) <|
                      TAlphaVar.there (nb090_alphaDummy_013_ne_017 A)
                        (nb090_alphaDummy_015_ne_018 v u) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.ex <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
                  TAlphaWff.conj
                    (TAlphaWff.classEq
                        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                              TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_020_ne_027 A)
                                (nb090_alphaDummy_023_ne_028 v u) <| TAlphaVar.there
                                (nb090_alphaDummy_020_ne_025 A) (nb090_alphaDummy_023_ne_026 v u) <|
                              TAlphaVar.there
                                (freshVar_injective (((Class.cv (nb090AlphaDummy013 A))).fv ∪
                                    ((synC1c)).fv) (by decide))
                                (freshVar_injective (((Class.cv (nb090AlphaDummy015 v u))).fv ∪
                                    ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_021_ne_027 A)
                            (nb090_alphaDummy_024_ne_028 v u) <| TAlphaVar.there
                            (nb090_alphaDummy_021_ne_025 A) (nb090_alphaDummy_024_ne_026 v u) <|
                          TAlphaVar.here _ _ _) <|
                      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
                  TAlphaWff.classEq
                    (TAlphaClass.cv <| TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy013 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy015 v u))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy013 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy015 v u))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_020_ne_031 A)
                        (nb090_alphaDummy_023_ne_032 v u) <| TAlphaVar.there
                        (nb090_alphaDummy_020_ne_029 A) (nb090_alphaDummy_023_ne_030 v u) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy013 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy015 v u))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_021_ne_033 A)
                    (nb090_alphaDummy_024_ne_034 v u) <| TAlphaVar.there
                    (nb090_alphaDummy_021_ne_029 A) (nb090_alphaDummy_024_ne_030 v u) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.classMem
                (TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_013_ne_017 A)
                    (nb090_alphaDummy_015_ne_018 v u) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_013_ne_017 A) (nb090_alphaDummy_015_ne_018 v u) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_013_ne_017 A) (nb090_alphaDummy_015_ne_018 v u) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0000 v u A h))) <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.conj
        (TAlphaWff.classMem
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_u_v <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfReflOn
            ([((nb090AlphaDummy002 A), v), ((nb090AlphaDummy001 A), u), ((nb090AlphaDummy003 A),
                (nb090AlphaDummy004 v u A h))])
            (synChwcodes A) (nb090WppRefl0007 v u A h dv_A_u dv_A_v)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfReflOn
        ([((nb090AlphaDummy002 A), v), ((nb090AlphaDummy001 A), u), ((nb090AlphaDummy003 A),
            (nb090AlphaDummy004 v u A h))])
        (synChwcodes A) (nb090WppRefl0007 v u A h dv_A_u dv_A_v)) <| TAlphaWff.ex <|
  TAlphaWff.neg (nb090SplitAlpha0098 v u A h dv_h_u dv_h_v dv_u_v)

/-- Checked nominal proof certificate identified upstream as `nominal_df_hwiso`. -/
@[expose]
noncomputable def nominalDfHwiso (v : Var) (u : Var) (A : Class) (h : Var)
    (_dv_A_h : h ∉ A.fv) (dv_A_u : u ∉ A.fv) (dv_A_v : v ∉ A.fv) (dv_h_u : h ≠ u)
    (dv_h_v : h ≠ v) (dv_u_v : u ≠ v) :
    Nominal.NPrf
      (.classEq (synChwiso A) (synCopab u v (synWa
            (synWa (.classMem (.cv u) (synChwcodes A)) (.classMem (.cv v) (synChwcodes A)))
            (synWex h
              (synWiso (.cv h) (synCfv (synC1st) (.cv u)) (synCfv (synC1st) (.cv v))
                (synCfv (synC2nd) (.cv u)) (synCfv (synC2nd) (.cv v))))))) :=
  by
  exact
    Nominal.alphaClassEq
      (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.ex (TAlphaWff.neg
              (nb090SplitAlpha0099 v u A h dv_A_u dv_A_v dv_h_u dv_h_v dv_u_v)))))

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
